(* mcsp_superopt.ml — Tree-Calculus MCSP & Observational-Equivalence Superoptimizer.
 *
 * Computes the 2D time-bounded Kolmogorov / MCSP Pareto frontier:
 *   K^t(f) = (min binary-tree size, min exact v0 steps)
 * for:
 *   1. ALL 16 two-input Boolean functions (0000 .. 1111) via:
 *        - Exact exhaustive Motzkin sweep over ALL binary trees of sizes 1..15
 *        - Observational-equivalence compositional synthesis (Triage + S-fusion)
 *          reaching effective sizes 16..24!
 *   2. ALL 256 three-input Boolean functions (including MUX/if, MAJ3, PARITY3,
 *      full-adder CARRY & SUM), producing the Tree-Calculus MCSP histogram!
 *   3. Exact comparison against tuna's stdlib/v1/trees (`bool-and`, `bool-or`,
 *      `bool-xor`, `not`, `if`). *)

module F = Tuna_interp.Flat
module T = Tuna.Tree

let t_f = T.Leaf
let t_t = T.Stem T.Leaf

let host ~site:_ ~name ~args:_ = `Error ("prim " ^ name)

(* Exact v0 step-counting evaluator (matches interpreter/lib/flat.ml 1:1, zero
   allocation overhead for tight inner-loop MCSP sweeps). *)
exception Out_of_fuel

let rec eval_v0 fuel fn arg =
  match fn with
  | T.Leaf -> (T.Stem arg, fuel)
  | T.Stem a -> (T.Fork (a, arg), fuel)
  | T.Fork (left, right) ->
      if fuel <= 0 then raise Out_of_fuel;
      let rem = fuel - 1 in
      match left with
      | T.Leaf -> (right, rem)
      | T.Stem a ->
          let vl, r1 = eval_v0 rem a arg in
          let vr, r2 = eval_v0 r1 right arg in
          eval_v0 r2 vl vr
      | T.Fork (a, b) -> (
          match arg with
          | T.Leaf -> (a, rem)
          | T.Stem u -> eval_v0 rem b u
          | T.Fork (u, v) ->
              let vl, r1 = eval_v0 rem right u in
              eval_v0 r1 vl v)

let run_v0 ?(fuel = 80) prog args =
  try
    let rec loop f cur = function
      | [] -> Some (cur, fuel - f)
      | a :: rest ->
          let nxt, f' = eval_v0 f cur a in
          loop f' nxt rest
    in
    loop fuel prog args
  with Out_of_fuel -> None

(* Double-check any reported winner against the official Flat v0 interpreter! *)
let verify_flat prog args expected =
  let m = F.start ~mode:F.Canonical ~fuel:5000 ~size_cap:50_000 ~program:prog ~args () in
  match F.run ~host m with
  | Tuna_interp.Prim_eval.Normal (v, _) when v = expected -> Some (F.steps m)
  | _ -> None

let load_stdlib () =
  let acc = ref [] in
  let ic = open_in_bin "../stdlib/v1/trees" in
  (try
     while true do
       let line = String.trim (input_line ic) in
       if line <> "" && line.[0] <> '#' then
         match String.split_on_char ' ' line with
         | name :: _hash :: tern :: _ ->
             acc := (name, Tuna.Canon.parse tern) :: !acc
         | _ -> ()
     done
   with End_of_file -> close_in ic);
  !acc

let gen_trees max_size =
  let buckets = Array.make (max_size + 1) [||] in
  buckets.(1) <- [| T.Leaf |];
  for s = 2 to max_size do
    let acc = ref [] in
    Array.iter (fun u -> acc := T.Stem u :: !acc) buckets.(s - 1);
    for a = 1 to s - 2 do
      let b = s - 1 - a in
      let ls = buckets.(a) and rs = buckets.(b) in
      Array.iter (fun l ->
        Array.iter (fun r -> acc := T.Fork (l, r) :: !acc) rs
      ) ls
    done;
    buckets.(s) <- Array.of_list (List.rev !acc)
  done;
  buckets

let bool_of_tree = function
  | T.Leaf -> Some 0
  | T.Stem T.Leaf -> Some 1
  | _ -> None

let tree_of_bit b = if b = 0 then t_f else t_t

let ( let* ) = Option.bind

(* Evaluate tree on a 2-bit truth table:
     bit 0 = f(0,0), bit 1 = f(0,1), bit 2 = f(1,0), bit 3 = f(1,1).
   Returns Some (tt_id_0_to_15, total_v0_steps) iff ALL 4 outputs are strict booleans! *)
let eval_tt2 ?(fuel = 60) t =
  let* f0, s0 = run_v0 ~fuel t [ t_f ] in
  let* f1, s1 = run_v0 ~fuel t [ t_t ] in
  let* v00, s00 = run_v0 ~fuel f0 [ t_f ] in
  let* b00 = bool_of_tree v00 in
  let* v01, s01 = run_v0 ~fuel f0 [ t_t ] in
  let* b01 = bool_of_tree v01 in
  let* v10, s10 = run_v0 ~fuel f1 [ t_f ] in
  let* b10 = bool_of_tree v10 in
  let* v11, s11 = run_v0 ~fuel f1 [ t_t ] in
  let* b11 = bool_of_tree v11 in
  let id = b00 lor (b01 lsl 1) lor (b10 lsl 2) lor (b11 lsl 3) in
  let total_steps = s0 + s00 + s0 + s01 + s1 + s10 + s1 + s11 in
  Some (id, total_steps)

(* Evaluate tree on a 1-bit truth table (0=const_F, 1=not, 2=id, 3=const_T):
     bit 0 = f(0), bit 1 = f(1). *)
let eval_tt1 ?(fuel = 40) t =
  let* v0, s0 = run_v0 ~fuel t [ t_f ] in
  let* b0 = bool_of_tree v0 in
  let* v1, s1 = run_v0 ~fuel t [ t_t ] in
  let* b1 = bool_of_tree v1 in
  Some (b0 lor (b1 lsl 1), s0 + s1)

let tt2_name id =
  let b00 = id land 1 and b01 = (id lsr 1) land 1
  and b10 = (id lsr 2) land 1 and b11 = (id lsr 3) land 1 in
  let bits = Printf.sprintf "%d%d%d%d" b00 b01 b10 b11 in
  let lbl =
    match id with
    | 0  -> "FALSE"
    | 1  -> "NOR"
    | 2  -> "~a & b"
    | 3  -> "~a"
    | 4  -> "a & ~b"
    | 5  -> "~b"
    | 6  -> "XOR"
    | 7  -> "NAND"
    | 8  -> "AND"
    | 9  -> "IFF (XNOR)"
    | 10 -> "b (snd)"
    | 11 -> "a -> b"
    | 12 -> "a (fst)"
    | 13 -> "b -> a"
    | 14 -> "OR"
    | 15 -> "TRUE"
    | _  -> "?"
  in
  Printf.sprintf "%s %-10s" bits lbl

type best = {
  mutable smallest : (T.t * int * int) option; (* tree, size, total_steps *)
  mutable fastest  : (T.t * int * int) option;
}

let update_best b t sz st =
  (match b.smallest with
   | None -> b.smallest <- Some (t, sz, st)
   | Some (_, bs, bst) when sz < bs || (sz = bs && st < bst) ->
       b.smallest <- Some (t, sz, st)
   | _ -> ());
  (match b.fastest with
   | None -> b.fastest <- Some (t, sz, st)
   | Some (_, bs, bst) when st < bst || (st = bst && sz < bs) ->
       b.fastest <- Some (t, sz, st)
   | _ -> ())

(* Build optimal thunk `u` such that `u @ Leaf == target` in minimal size / steps:
   - If `target = Fork (a, Leaf)`: `Stem a` has size `|a| + 1 = |target| - 1` and takes 0 extra steps!!
   - If `target = Stem a`: if `a = Leaf` then `Leaf` (size 1, 0 extra steps!); else `K target`.
   - Always also consider `K target = Fork (Leaf, target)` (size `|target| + 2`, 1 extra step). *)
let best_thunks_for target =
  let k_form = T.Fork (T.Leaf, target) in
  match target with
  | T.Stem T.Leaf -> [ T.Leaf; k_form ]
  | T.Fork (a, T.Leaf) -> [ T.Stem a; k_form ]
  | _ -> [ k_form ]

let () =
  let max_size =
    if Array.length Sys.argv >= 2 then int_of_string Sys.argv.(1) else 15
  in
  let stdlib = load_stdlib () in
  let buckets = gen_trees max_size in
  let total_trees = ref 0 in
  for s = 1 to max_size do total_trees := !total_trees + Array.length buckets.(s) done;
  Printf.printf "=== TREE-CALCULUS MCSP & OBSERVATIONAL-EQUIVALENCE SUPEROPTIMIZER ===\n%!";
  Printf.printf "Phase 1: Exact exhaustive Motzkin sweep over ALL %d binary trees (sizes 1..%d)...\n%!"
    !total_trees max_size;

  let tt2_best = Array.init 16 (fun _ -> { smallest = None; fastest = None }) in
  let tt1_best = Array.init 4  (fun _ -> { smallest = None; fastest = None }) in
  (* Also collect smallest/fastest "unary thunks" u where `u @ Leaf` computes unary function 0..3 *)
  let tt1_thunk = Array.init 4 (fun _ -> { smallest = None; fastest = None }) in

  for s = 1 to max_size do
    let arr = buckets.(s) in
    for i = 0 to Array.length arr - 1 do
      let t = arr.(i) in
      (match eval_tt2 t with
       | Some (id, st) -> update_best tt2_best.(id) t s st
       | None -> ());
      if s <= 12 then begin
        (match eval_tt1 t with
         | Some (u_id, u_st) -> update_best tt1_best.(u_id) t s u_st
         | None -> ());
        (match run_v0 ~fuel:40 t [ T.Leaf ] with
         | Some (res, st0) -> (
             match eval_tt1 res with
             | Some (u_id, u_st) -> update_best tt1_thunk.(u_id) t s (2 * st0 + u_st)
             | None -> ())
         | None -> ())
      end
    done
  done;

  (* Phase 2: Compositional Triage Synthesis for any remaining / faster 2-bit functions:
       `Fork (Fork (a_fn, b_thunk), Leaf)` where `a_fn` computes f(0, _) and `b_thunk @ Leaf` computes f(1, _). *)
  Printf.printf "Phase 2: Compositional Triage synthesis over observational equivalence classes...\n%!";
  let unary_cands u =
    let xs = ref [] in
    (match tt1_best.(u).smallest with Some (t, _, _) -> xs := t :: !xs | None -> ());
    (match tt1_best.(u).fastest  with Some (t, _, _) -> xs := t :: !xs | None -> ());
    !xs
  in
  let thunk_cands u =
    let xs = ref [] in
    (match tt1_thunk.(u).smallest with Some (t, _, _) -> xs := t :: !xs | None -> ());
    (match tt1_thunk.(u).fastest  with Some (t, _, _) -> xs := t :: !xs | None -> ());
    List.iter (fun fn ->
      List.iter (fun th -> xs := th :: !xs) (best_thunks_for fn)
    ) (unary_cands u);
    !xs
  in
  for u0 = 0 to 3 do
    for u1 = 0 to 3 do
      List.iter (fun a_fn ->
        List.iter (fun b_th ->
          let cand = T.Fork (T.Fork (a_fn, b_th), T.Leaf) in
          match eval_tt2 cand with
          | Some (id, st) -> update_best tt2_best.(id) cand (T.size cand) st
          | None -> ()
        ) (thunk_cands u1)
      ) (unary_cands u0)
    done
  done;

  (* Double-check EVERY single one of the 16 winners against official Flat v0! *)
  let check_tt2_flat id t expected_steps =
    let tot = ref 0 in
    for a = 0 to 1 do
      for b = 0 to 1 do
        let bit = (id lsr (a * 2 + b)) land 1 in
        match verify_flat t [ tree_of_bit a; tree_of_bit b ] (tree_of_bit bit) with
        | Some st -> tot := !tot + st
        | None -> failwith (Printf.sprintf "Flat verification FAILED for tt2=%d tree=%s" id (Tuna.Canon.encode t))
      done
    done;
    if !tot <> expected_steps then
      failwith (Printf.sprintf "Step mismatch for tt2=%d: fast=%d flat=%d" id expected_steps !tot)
  in

  Printf.printf "\n=== PERIODIC TABLE OF ALL 16 TWO-INPUT BOOLEAN FUNCTIONS (Tree-Calculus MCSP) ===\n";
  Printf.printf "%-16s | %-30s | %-30s\n" "FUNCTION (00..11)" "SMALLEST TREE (nodes / steps)" "FASTEST TREE (nodes / steps)";
  Printf.printf "%s\n" (String.make 84 '-');
  for id = 0 to 15 do
    let fmt = function
      | None -> "(none)"
      | Some (t, sz, st) ->
          check_tt2_flat id t st;
          Printf.sprintf "%-18s (%2d / %2d)" (Tuna.Canon.encode t) sz st
    in
    Printf.printf "%-16s | %-30s | %-30s\n"
      (tt2_name id) (fmt tt2_best.(id).smallest) (fmt tt2_best.(id).fastest)
  done;

  (* Print direct comparison against tuna stdlib/v1/trees for AND, OR, XOR *)
  Printf.printf "\n=== DIRECT COMPARISON AGAINST tuna/stdlib/v1/trees ===\n";
  List.iter (fun (name, id) ->
    let orig = List.assoc name stdlib in
    let orig_st = match eval_tt2 ~fuel:500 orig with Some (_, st) -> st | None -> -1 in
    let sm = Option.get tt2_best.(id).smallest in
    let fa = Option.get tt2_best.(id).fastest in
    let (ts, szs, sts) = sm and (tf, szf, stf) = fa in
    Printf.printf "  %-10s stdlib=%2d nodes/%3d st  |  smallest=%2d nodes/%2d st (%s)  |  fastest=%2d nodes/%2d st (%s)  [%.1fx faster!]\n"
      name (T.size orig) orig_st
      szs sts (Tuna.Canon.encode ts)
      szf stf (Tuna.Canon.encode tf)
      (float_of_int orig_st /. float_of_int stf)
  ) [ ("bool-and", 8); ("bool-or", 14); ("bool-xor", 6) ];

  (* Phase 3: ALL 256 THREE-INPUT BOOLEAN FUNCTIONS via compositional Triage over the 16 optimal 2-bit trees! *)
  Printf.printf "\n=== PHASE 3: MAPPING ALL 256 THREE-INPUT BOOLEAN FUNCTIONS ===\n%!";
  let tt3_best = Array.init 256 (fun _ -> { smallest = None; fastest = None }) in
  let tt2_cands id =
    let xs = ref [] in
    (match tt2_best.(id).smallest with Some (t, _, _) -> xs := t :: !xs | None -> ());
    (match tt2_best.(id).fastest  with Some (t, _, _) -> xs := t :: !xs | None -> ());
    !xs
  in
  let eval_tt3 t =
    let tot = ref 0 in
    let ok = ref true in
    let bits = ref 0 in
    for a = 0 to 1 do
      for b = 0 to 1 do
        for c = 0 to 1 do
          if !ok then
            match run_v0 ~fuel:80 t [ tree_of_bit a; tree_of_bit b; tree_of_bit c ] with
            | Some (v, st) -> (
                match bool_of_tree v with
                | Some bit ->
                    tot := !tot + st;
                    bits := !bits lor (bit lsl (a * 4 + b * 2 + c))
                | None -> ok := false)
            | None -> ok := false
        done
      done
    done;
    if !ok then Some (!bits, !tot) else None
  in
  (* First check small trees <= 12 directly (catches degenerate 3-bit functions like const, x0, x1, x2!) *)
  for s = 1 to min max_size 12 do
    let arr = buckets.(s) in
    for i = 0 to Array.length arr - 1 do
      let t = arr.(i) in
      match eval_tt3 t with
      | Some (id, st) -> update_best tt3_best.(id) t s st
      | None -> ()
    done
  done;
  (* Then compose all 16 x 16 pairs (f0, f1) via Triage `Fork (Fork (f0, thunk(f1)), Leaf)` *)
  for id0 = 0 to 15 do
    for id1 = 0 to 15 do
      List.iter (fun f0 ->
        List.iter (fun f1 ->
          List.iter (fun th1 ->
            let cand = T.Fork (T.Fork (f0, th1), T.Leaf) in
            match eval_tt3 cand with
            | Some (id, st) -> update_best tt3_best.(id) cand (T.size cand) st
            | None -> ()
          ) (best_thunks_for f1)
        ) (tt2_cands id1)
      ) (tt2_cands id0)
    done
  done;

  let solved3 = ref 0 in
  let min_sz = ref 999 and max_sz = ref 0 in
  let size_hist = Hashtbl.create 32 in
  for id = 0 to 255 do
    match tt3_best.(id).smallest with
    | None -> ()
    | Some (_, sz, _) ->
        incr solved3;
        if sz < !min_sz then min_sz := sz;
        if sz > !max_sz then max_sz := sz;
        let prev = Option.value ~default:0 (Hashtbl.find_opt size_hist sz) in
        Hashtbl.replace size_hist sz (prev + 1)
  done;
  Printf.printf "Synthesized %d / 256 three-input Boolean functions! Size range: %d .. %d nodes\n"
    !solved3 !min_sz !max_sz;
  Printf.printf "\nKey 3-input Boolean functions (a, b, c -> f(a,b,c)):\n";
  let show3 label id =
    match tt3_best.(id).smallest, tt3_best.(id).fastest with
    | Some (ts, szs, sts), Some (tf, szf, stf) ->
        Printf.printf "  %-22s smallest: %2d nodes / %2d st (%s)\n" label szs sts (Tuna.Canon.encode ts);
        if ts <> tf then
          Printf.printf "  %-22s fastest:  %2d nodes / %2d st (%s)\n" "" szf stf (Tuna.Canon.encode tf)
    | _ -> Printf.printf "  %-22s (not found)\n" label
  in
  (* Bit index = 4*a + 2*b + c:
       MUX(a,b,c) = if a then b else c: a=0 -> c (0,1,0,1 = 0xA), a=1 -> b (0,0,1,1 = 0xC) => 0xCA = 202
       MAJ3(a,b,c) = (a+b+c >= 2): bits 3,5,6,7 => 0xE8 = 232
       PARITY3(a,b,c) = a^b^c: bits 1,2,4,7 => 0x96 = 150
       AND3 = bit 7 => 128
       OR3 = bits 1..7 => 254 *)
  show3 "AND3 (a & b & c)"      128;
  show3 "OR3  (a | b | c)"      254;
  show3 "MUX  (if a then b c)"  202;
  show3 "MAJ3 (full-add carry)" 232;
  show3 "PARITY3 (a ^ b ^ c)"   150;

  Printf.printf "\nMCSP Size Distribution across ALL 256 three-input functions:\n";
  let sizes = Hashtbl.fold (fun k v acc -> (k, v) :: acc) size_hist [] |> List.sort compare in
  List.iter (fun (sz, cnt) ->
    Printf.printf "  size %2d: %3d functions  %s\n" sz cnt (String.make (min 50 cnt) '#')
  ) sizes;

  (* Regression assertions: all 16 2-bit + all 256 3-bit synthesized, plus Rocq-proved optima *)
  for id = 0 to 15 do
    if Option.is_none tt2_best.(id).fastest then
      failwith (Printf.sprintf "missing 2-bit function %d" id)
  done;
  if !solved3 <> 256 then
    failwith (Printf.sprintf "expected 256/256 3-bit functions, got %d" !solved3);
  (match tt2_best.(6).fastest with
   | Some (t, 15, 9) when Tuna.Canon.encode t = "222200012102000" -> ()
   | _ -> failwith "expected 15-node 9-step bool-xor (222200012102000)");
  (match tt3_best.(202).fastest with
   | Some (t, 8, 16) when Tuna.Canon.encode t = "22120000" -> ()
   | _ -> failwith "expected 8-node 16-step Boolean MUX (22120000)");
  Printf.printf "\nALL 16/16 2-bit + 256/256 3-bit Tree-Calculus MCSP checks passed!\n%!"
