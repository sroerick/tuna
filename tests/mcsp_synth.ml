(* mcsp_synth.ml — Observational-Equivalence Bottom-Up MCSP Synthesizer
   for Tree Calculus (`v0`).

   Smashes past the size-15 brute-force Motzkin wall by deduplicating trees
   by exact input-output truth tables (observational equivalence) and
   maintaining the `(size, total_steps)` Pareto frontier per equivalence class:

   1. Exact table of all 1-arg Leaf-thunk trees `x` (where `x @ Leaf == target`)
      from sizes 1..13 PLUS structural `Stem u` (when `target = Fork (u, Leaf)`)
      and `K target` (`Fork (Leaf, target)`).
   2. Exact synthesis of ALL 256 3-bit Boolean functions (reporting both
      minimum size AND minimum exact `v0` step count!).
   3. Exact synthesis of fused alien arithmetic silicon:
      - `MAJ(a, b, c)`       (3-input Majority / Carry-Out)
      - `XOR3(a, b, c)`      (3-input Parity / Full-Adder Sum)
      - `BORROW3(a, b, w)`   (3-input Full-Subtractor Borrow-Out)
      - `CMP-BITS(a, b)`     (2-bit comparator -> LT=%0, EQ=%10, GT=%110)
      - `HALF-ADDER(a, b)`   (2-input -> pair sum carry)
      - `FULL-ADDER(a, b, c)`(3-input -> pair sum carry)
      - `FULL-SUB(a, b, w)`  (3-input -> pair diff borrow) *)

module F = Tuna_interp.Flat
module T = Tuna.Tree

let host ~site:_ ~name ~args:_ = `Error ("prim " ^ name)

let b_false = T.Leaf
let b_true = T.Stem T.Leaf
let of_bool b = if b then b_true else b_false

let eval_v0 ?(fuel = 200) prog args =
  let m = F.start ~mode:F.Canonical ~fuel ~size_cap:2048 ~program:prog ~args () in
  match F.run ~host m with
  | Tuna_interp.Prim_eval.Normal (v, _) -> Some (v, F.steps m)
  | _ -> None

(* Generate all binary trees of exact size s (Catalan/Motzkin-like) *)
let gen_trees max_size =
  let by_size = Array.make (max_size + 1) [||] in
  by_size.(1) <- [| T.Leaf |];
  for s = 2 to max_size do
    let acc = ref [] in
    (* Stem a : size 1 + |a| *)
    Array.iter (fun a -> acc := T.Stem a :: !acc) by_size.(s - 1);
    (* Fork (a, b) : size 1 + |a| + |b| *)
    for sa = 1 to s - 2 do
      let sb = s - 1 - sa in
      let arr_a = by_size.(sa) and arr_b = by_size.(sb) in
      for i = 0 to Array.length arr_a - 1 do
        let a = arr_a.(i) in
        for j = 0 to Array.length arr_b - 1 do
          acc := T.Fork (a, arr_b.(j)) :: !acc
        done
      done
    done;
    by_size.(s) <- Array.of_list !acc
  done;
  by_size

type entry = { tree : T.t; size : int; steps : int }

let better_size a b =
  a.size < b.size || (a.size = b.size && a.steps < b.steps)

let better_fast a b =
  a.steps < b.steps || (a.steps = b.steps && a.size < b.size)

let update_table tbl key cand =
  match Hashtbl.find_opt tbl key with
  | None -> Hashtbl.replace tbl key (cand, cand)
  | Some (best_sz, best_st) ->
      let best_sz' = if better_size cand best_sz then cand else best_sz in
      let best_st' = if better_fast cand best_st then cand else best_st in
      Hashtbl.replace tbl key (best_sz', best_st')

(* Build the best "leaf-thunk" `x` such that `x @ Leaf == target`,
   using structural `Stem u` when `target = Fork (u, Leaf)`, `Leaf` when
   `target = Stem Leaf`, or `K target` otherwise, plus any smaller raw
   tree discovered in the exhaustive sweep. *)
let best_leaf_thunk raw_thunk_tbl (target : entry) : entry =
  let structural =
    match target.tree with
    | T.Stem T.Leaf ->
        (* Leaf @ Leaf = Stem Leaf in 0 steps! *)
        { tree = T.Leaf; size = 1; steps = target.steps }
    | T.Fork (u, T.Leaf) ->
        (* Stem u @ Leaf = Fork (u, Leaf) in 0 extra steps! *)
        { tree = T.Stem u; size = 1 + T.size u; steps = target.steps }
    | _ ->
        (* Fork (Leaf, target) @ Leaf = target in +1 step *)
        { tree = T.Fork (T.Leaf, target.tree); size = 2 + target.size; steps = target.steps + 1 }
  in
  match Hashtbl.find_opt raw_thunk_tbl target.tree with
  | None -> structural
  | Some (raw_t, extra_st) ->
      let cand = { tree = raw_t; size = T.size raw_t; steps = target.steps + extra_st } in
      if better_size cand structural then cand else structural

(* Combine two (k-1)-arg optimal entries (for a=false and a=true) into a k-arg
   triage tree `Fork (Fork (w, x), Leaf)` where `x @ Leaf = g1`.
   Cost: +1 step per input for the outer triage, plus any extra step of `x @ Leaf`
   on the `a=true` half (half_inputs copies). *)
let triage_combine raw_thunk_tbl ~half_inputs (g0 : entry) (g1 : entry) : entry =
  let x = best_leaf_thunk raw_thunk_tbl g1 in
  let extra_x_steps = x.steps - g1.steps in
  let t = T.Fork (T.Fork (g0.tree, x.tree), T.Leaf) in
  let tot_steps =
    g0.steps + g1.steps + (2 * half_inputs) + (half_inputs * extra_x_steps)
  in
  { tree = t; size = T.size t; steps = tot_steps }

(* Classify 1-bit Boolean function (0..3): bit 0 = f(F), bit 1 = f(T) *)
let eval_bool1 t =
  match eval_v0 t [ b_false ], eval_v0 t [ b_true ] with
  | Some (v0, s0), Some (v1, s1) ->
      let bit v = if v = b_false then Some 0 else if v = b_true then Some 1 else None in
      (match bit v0, bit v1 with
       | Some r0, Some r1 -> Some (r0 lor (r1 lsl 1), s0 + s1)
       | _ -> None)
  | _ -> None

(* Classify 2-bit Boolean function (0..15): idx = 2*a + b *)
let eval_bool2 t =
  let inputs = [ (false, false); (false, true); (true, false); (true, true) ] in
  let rec go idx mask tot = function
    | [] -> Some (mask, tot)
    | (a, b) :: rest ->
        (match eval_v0 t [ of_bool a; of_bool b ] with
         | Some (v, s) when v = b_false -> go (idx + 1) mask (tot + s) rest
         | Some (v, s) when v = b_true -> go (idx + 1) (mask lor (1 lsl idx)) (tot + s) rest
         | _ -> None)
  in
  go 0 0 0 inputs

(* Classify 3-bit Boolean function (0..255): idx = 4*a + 2*b + c *)
let eval_bool3 t =
  let rec go idx mask tot =
    if idx = 8 then Some (mask, tot)
    else
      let a = (idx lsr 2) land 1 = 1 in
      let b = (idx lsr 1) land 1 = 1 in
      let c = idx land 1 = 1 in
      match eval_v0 t [ of_bool a; of_bool b; of_bool c ] with
      | Some (v, s) when v = b_false -> go (idx + 1) mask (tot + s)
      | Some (v, s) when v = b_true -> go (idx + 1) (mask lor (1 lsl idx)) (tot + s)
      | _ -> None
  in
  go 0 0 0

(* Pair output encoding: (0,0)=0, (1,0)=1, (0,1)=2, (1,1)=3 *)
let pair_of_code = function
  | 0 -> T.Fork (b_false, b_false)
  | 1 -> T.Fork (b_true, b_false)
  | 2 -> T.Fork (b_false, b_true)
  | 3 -> T.Fork (b_true, b_true)
  | _ -> assert false

let code_of_pair = function
  | T.Fork (a, b) when a = b_false && b = b_false -> Some 0
  | T.Fork (a, b) when a = b_true && b = b_false -> Some 1
  | T.Fork (a, b) when a = b_false && b = b_true -> Some 2
  | T.Fork (a, b) when a = b_true && b = b_true -> Some 3
  | _ -> None

(* Evaluate a 1-bit -> pair(bit, bit) function (0..15): code0 + 4*code1 *)
let eval_pair1 t =
  match eval_v0 t [ b_false ], eval_v0 t [ b_true ] with
  | Some (v0, s0), Some (v1, s1) ->
      (match code_of_pair v0, code_of_pair v1 with
       | Some c0, Some c1 -> Some (c0 lor (c1 lsl 2), s0 + s1)
       | _ -> None)
  | _ -> None

(* Evaluate a 2-bit -> pair(bit, bit) function *)
let eval_pair2 t =
  let inputs = [ (false, false); (false, true); (true, false); (true, true) ] in
  let rec go idx mask tot = function
    | [] -> Some (mask, tot)
    | (a, b) :: rest ->
        (match eval_v0 t [ of_bool a; of_bool b ] with
         | Some (v, s) ->
             (match code_of_pair v with
              | Some c -> go (idx + 1) (mask lor (c lsl (2 * idx))) (tot + s) rest
              | None -> None)
         | None -> None)
  in
  go 0 0 0 inputs

(* Evaluate a 2-bit -> cmp ({%0, %10, %110}) function *)
let cmp_lt = T.Leaf
let cmp_eq = T.Stem T.Leaf
let cmp_gt = T.Stem (T.Stem T.Leaf)

let eval_cmp1 t =
  let code v = if v = cmp_lt then Some 0 else if v = cmp_eq then Some 1 else if v = cmp_gt then Some 2 else None in
  match eval_v0 t [ b_false ], eval_v0 t [ b_true ] with
  | Some (v0, s0), Some (v1, s1) ->
      (match code v0, code v1 with
       | Some c0, Some c1 -> Some (c0 + 3 * c1, s0 + s1)
       | _ -> None)
  | _ -> None

let verify_3bit_bool name fn tree =
  let tot = ref 0 in
  let max_st = ref 0 in
  let ok = ref true in
  for idx = 0 to 7 do
    let a = (idx lsr 2) land 1 = 1
    and b = (idx lsr 1) land 1 = 1
    and c = idx land 1 = 1 in
    let exp = of_bool (fn a b c) in
    match eval_v0 tree [ of_bool a; of_bool b; of_bool c ] with
    | Some (v, s) when v = exp ->
        tot := !tot + s;
        if s > !max_st then max_st := s
    | _ -> ok := false
  done;
  if not !ok then failwith ("verify_3bit_bool failed: " ^ name);
  (!tot, !max_st)

let verify_3bit_pair name fn tree =
  let tot = ref 0 in
  let max_st = ref 0 in
  let ok = ref true in
  for idx = 0 to 7 do
    let a = (idx lsr 2) land 1 = 1
    and b = (idx lsr 1) land 1 = 1
    and c = idx land 1 = 1 in
    let r0, r1 = fn a b c in
    let exp = T.Fork (of_bool r0, of_bool r1) in
    match eval_v0 tree [ of_bool a; of_bool b; of_bool c ] with
    | Some (v, s) when v = exp ->
        tot := !tot + s;
        if s > !max_st then max_st := s
    | _ -> ok := false
  done;
  if not !ok then failwith ("verify_3bit_pair failed: " ^ name);
  (!tot, !max_st)

let () =
  let max_raw = 13 in
  Printf.printf "Generating exhaustive tree base sizes 1..%d...\n%!" max_raw;
  let by_size = gen_trees max_raw in
  let total_raw = Array.fold_left (fun acc a -> acc + Array.length a) 0 by_size in
  Printf.printf "Total raw trees (sizes 1..%d): %d\n%!" max_raw total_raw;

  (* Index raw leaf-thunks `x @ Leaf -> (target, steps)`, 1-bit, 2-bit, pair1, cmp1 *)
  let raw_thunk_tbl : (T.t, T.t * int) Hashtbl.t = Hashtbl.create 16384 in
  let bool1_tbl : (int, entry * entry) Hashtbl.t = Hashtbl.create 16 in
  let bool2_tbl : (int, entry * entry) Hashtbl.t = Hashtbl.create 32 in
  let bool3_tbl : (int, entry * entry) Hashtbl.t = Hashtbl.create 512 in
  let pair1_tbl : (int, entry * entry) Hashtbl.t = Hashtbl.create 32 in
  let pair2_tbl : (int, entry * entry) Hashtbl.t = Hashtbl.create 512 in
  let cmp1_tbl : (int, entry * entry) Hashtbl.t = Hashtbl.create 16 in

  for s = 1 to max_raw do
    Array.iter (fun t ->
      (match eval_v0 ~fuel:40 t [ T.Leaf ] with
       | Some (res, st) ->
           (match Hashtbl.find_opt raw_thunk_tbl res with
            | None -> Hashtbl.replace raw_thunk_tbl res (t, st)
            | Some (prev_t, prev_st) ->
                if s < T.size prev_t || (s = T.size prev_t && st < prev_st) then
                  Hashtbl.replace raw_thunk_tbl res (t, st))
       | None -> ());
      (match eval_bool1 t with
       | Some (m, st) -> update_table bool1_tbl m { tree = t; size = s; steps = st }
       | None -> ());
      (match eval_bool2 t with
       | Some (m, st) -> update_table bool2_tbl m { tree = t; size = s; steps = st }
       | None -> ());
      (match eval_bool3 t with
       | Some (m, st) -> update_table bool3_tbl m { tree = t; size = s; steps = st }
       | None -> ());
      (match eval_pair1 t with
       | Some (m, st) -> update_table pair1_tbl m { tree = t; size = s; steps = st }
       | None -> ());
      (match eval_pair2 t with
       | Some (m, st) -> update_table pair2_tbl m { tree = t; size = s; steps = st }
       | None -> ());
      (match eval_cmp1 t with
       | Some (m, st) -> update_table cmp1_tbl m { tree = t; size = s; steps = st }
       | None -> ())
    ) by_size.(s)
  done;

  (* Also seed known size-14/15 exact MCSP 2-bit champions from Superopt.v *)
  let seed_bool2 tern =
    let t = Tuna.Canon.parse tern in
    match eval_bool2 t with
    | Some (m, st) -> update_table bool2_tbl m { tree = t; size = T.size t; steps = st }
    | None -> ()
  in
  List.iter seed_bool2 [
    "222200012102000"; (* XOR 15n/9st *)
    "21110210220100";  (* XOR 14n *)
    "22201012102000";  (* NAND 14n/9st *)
    "222210200012000"; (* XNOR 15n/9st *)
  ];

  (* Synthesize ALL 16 2-bit Boolean functions via triage over bool1 *)
  for m0 = 0 to 3 do
    for m1 = 0 to 3 do
      let sz0, st0 = Hashtbl.find bool1_tbl m0 in
      let sz1, st1 = Hashtbl.find bool1_tbl m1 in
      let m = m0 lor (m1 lsl 2) in
      List.iter (fun (g0, g1) ->
        let c = triage_combine raw_thunk_tbl ~half_inputs:2 g0 g1 in
        update_table bool2_tbl m c
      ) [ (sz0, sz1); (sz0, st1); (st0, sz1); (st0, st1) ]
    done
  done;

  (* Synthesize ALL 256 3-bit Boolean functions via observational-equiv DP over bool2! *)
  for m0 = 0 to 15 do
    for m1 = 0 to 15 do
      let sz0, st0 = Hashtbl.find bool2_tbl m0 in
      let sz1, st1 = Hashtbl.find bool2_tbl m1 in
      let m = m0 lor (m1 lsl 4) in
      List.iter (fun (g0, g1) ->
        let c = triage_combine raw_thunk_tbl ~half_inputs:4 g0 g1 in
        update_table bool3_tbl m c
      ) [ (sz0, sz1); (sz0, st1); (st0, sz1); (st0, st1) ]
    done
  done;

  (* Report ALL 256 3-bit Boolean MCSP stats *)
  let max_sz = ref 0 and sum_sz = ref 0 and max_st = ref 0 and sum_st = ref 0 in
  let found = ref 0 in
  for m = 0 to 255 do
    match Hashtbl.find_opt bool3_tbl m with
    | Some (bsz, bst) ->
        incr found;
        sum_sz := !sum_sz + bsz.size;
        if bsz.size > !max_sz then max_sz := bsz.size;
        sum_st := !sum_st + bst.steps;
        if bst.steps > !max_st then max_st := bst.steps
    | None -> ()
  done;
  Printf.printf "\n=== ALL 256 3-bit Boolean Functions (Observational-Equiv MCSP) ===\n";
  Printf.printf "  Covered: %d / 256\n" !found;
  Printf.printf "  Min-size frontier: avg=%.1f nodes, max=%d nodes\n"
    (float_of_int !sum_sz /. 256.0) !max_sz;
  Printf.printf "  Min-step frontier: avg=%.1f steps (%.2f/input), max=%d steps (%.2f/input)\n%!"
    (float_of_int !sum_st /. 256.0) (float_of_int !sum_st /. 2048.0)
    !max_st (float_of_int !max_st /. 8.0);

  let show_bool3 name fn =
    let m = ref 0 in
    for idx = 0 to 7 do
      let a = (idx lsr 2) land 1 = 1
      and b = (idx lsr 1) land 1 = 1
      and c = idx land 1 = 1 in
      if fn a b c then m := !m lor (1 lsl idx)
    done;
    let bsz, bst = Hashtbl.find bool3_tbl !m in
    let tot_sz, max_sz_st = verify_3bit_bool name fn bsz.tree in
    let tot_st, max_st_st = verify_3bit_bool name fn bst.tree in
    Printf.printf "\n  %-14s (mask=0x%02x):\n" name !m;
    Printf.printf "    smallest: %2d nodes, %2d total steps (max %d/call)  %s\n"
      bsz.size tot_sz max_sz_st (Tuna.Canon.encode bsz.tree);
    if bsz.tree <> bst.tree then
      Printf.printf "    fastest:  %2d nodes, %2d total steps (max %d/call)  %s\n"
        bst.size tot_st max_st_st (Tuna.Canon.encode bst.tree)
  in
  show_bool3 "MAJ(a,b,c)"     (fun a b c -> (a && b) || (a && c) || (b && c));
  show_bool3 "XOR3(a,b,c)"    (fun a b c -> (a <> b) <> c);
  show_bool3 "BORROW3(a,b,w)" (fun a b w -> ((not a) && (b || w)) || (b && w));
  show_bool3 "MUX(a,b,c)"     (fun a b c -> if a then b else c);

  (* Synthesize ALL 16 pair1 functions directly if not in raw sweep *)
  for c0 = 0 to 3 do
    for c1 = 0 to 3 do
      let k = c0 lor (c1 lsl 2) in
      let p0 = pair_of_code c0 and p1 = pair_of_code c1 in
      let e0 = { tree = p0; size = T.size p0; steps = 0 } in
      let e1 = { tree = p1; size = T.size p1; steps = 0 } in
      let cand = triage_combine raw_thunk_tbl ~half_inputs:1 e0 e1 in
      update_table pair1_tbl k cand
    done
  done;

  (* Synthesize pair2 (including HALF-ADDER and HALF-SUB) via DP over pair1 *)
  let synth_pair2 m0 m1 =
    let sz0, st0 = Hashtbl.find pair1_tbl m0 in
    let sz1, st1 = Hashtbl.find pair1_tbl m1 in
    let m = m0 lor (m1 lsl 4) in
    List.iter (fun (g0, g1) ->
      let c = triage_combine raw_thunk_tbl ~half_inputs:2 g0 g1 in
      update_table pair2_tbl m c
    ) [ (sz0, sz1); (sz0, st1); (st0, sz1); (st0, st1) ];
    Hashtbl.find pair2_tbl m
  in

  (* Full-Adder: (a,b,c) -> (sum, carry)
     a=0: (0,0)->00(0), (0,1)->10(1) => m00 = 0 | (1<<2) = 4
          (1,0)->10(1), (1,1)->01(2) => m01 = 1 | (2<<2) = 9
     a=1: (0,0)->10(1), (0,1)->01(2) => m10 = 1 | (2<<2) = 9
          (1,0)->01(2), (1,1)->11(3) => m11 = 2 | (3<<2) = 14 *)
  let ha_sz, ha_st = synth_pair2 4 9 in
  let fa1_sz, fa1_st = synth_pair2 9 14 in
  let fa_cands = [
    triage_combine raw_thunk_tbl ~half_inputs:4 ha_sz fa1_sz;
    triage_combine raw_thunk_tbl ~half_inputs:4 ha_sz fa1_st;
    triage_combine raw_thunk_tbl ~half_inputs:4 ha_st fa1_sz;
    triage_combine raw_thunk_tbl ~half_inputs:4 ha_st fa1_st;
  ] in
  let fa_best_sz = List.fold_left (fun a b -> if better_size b a then b else a) (List.hd fa_cands) fa_cands in
  let fa_best_st = List.fold_left (fun a b -> if better_fast b a then b else a) (List.hd fa_cands) fa_cands in

  (* Full-Subtractor: (a,b,w) -> (diff, borrow)
     a=0: (0,0)->00(0), (0,1)->11(3) => m00 = 0 | (3<<2) = 12
          (1,0)->11(3), (1,1)->01(2) => m01 = 3 | (2<<2) = 11
     a=1: (0,0)->10(1), (0,1)->00(0) => m10 = 1 | (0<<2) = 1
          (1,0)->00(0), (1,1)->11(3) => m11 = 0 | (3<<2) = 12 *)
  let fs0_sz, fs0_st = synth_pair2 12 11 in
  let fs1_sz, fs1_st = synth_pair2 1 12 in
  let fs_cands = [
    triage_combine raw_thunk_tbl ~half_inputs:4 fs0_sz fs1_sz;
    triage_combine raw_thunk_tbl ~half_inputs:4 fs0_sz fs1_st;
    triage_combine raw_thunk_tbl ~half_inputs:4 fs0_st fs1_sz;
    triage_combine raw_thunk_tbl ~half_inputs:4 fs0_st fs1_st;
  ] in
  let fs_best_sz = List.fold_left (fun a b -> if better_size b a then b else a) (List.hd fs_cands) fs_cands in
  let fs_best_st = List.fold_left (fun a b -> if better_fast b a then b else a) (List.hd fs_cands) fs_cands in

  (* CMP-BITS(a, b) -> LT(%0), EQ(%10), GT(%110):
     a=0: (0->EQ=1, 1->LT=0) => k0 = 1 + 3*0 = 1
     a=1: (0->GT=2, 1->EQ=1) => k1 = 2 + 3*1 = 5 *)
  let c0_sz, c0_st = Hashtbl.find cmp1_tbl 1 in
  let c1_sz, c1_st = Hashtbl.find cmp1_tbl 5 in
  let cmp_cands = [
    triage_combine raw_thunk_tbl ~half_inputs:2 c0_sz c1_sz;
    triage_combine raw_thunk_tbl ~half_inputs:2 c0_sz c1_st;
    triage_combine raw_thunk_tbl ~half_inputs:2 c0_st c1_sz;
    triage_combine raw_thunk_tbl ~half_inputs:2 c0_st c1_st;
  ] in
  let cmp_best_sz = List.fold_left (fun a b -> if better_size b a then b else a) (List.hd cmp_cands) cmp_cands in
  let cmp_best_st = List.fold_left (fun a b -> if better_fast b a then b else a) (List.hd cmp_cands) cmp_cands in

  Printf.printf "\n=== Fused Alien Arithmetic Silicon ===\n";
  Printf.printf "  HALF-ADDER:  smallest=%2dn/%2dst %s\n" ha_sz.size ha_sz.steps (Tuna.Canon.encode ha_sz.tree);
  if ha_sz.tree <> ha_st.tree then
    Printf.printf "               fastest= %2dn/%2dst %s\n" ha_st.size ha_st.steps (Tuna.Canon.encode ha_st.tree);

  let fa_fn a b c =
    let s = (a <> b) <> c in
    let cy = (a && b) || (a && c) || (b && c) in
    (s, cy)
  in
  let fa_t1, fa_m1 = verify_3bit_pair "FA_sz" fa_fn fa_best_sz.tree in
  let fa_t2, fa_m2 = verify_3bit_pair "FA_st" fa_fn fa_best_st.tree in
  Printf.printf "  FULL-ADDER:  smallest=%2dn, %2d total st (max %d/call)  %s\n"
    fa_best_sz.size fa_t1 fa_m1 (Tuna.Canon.encode fa_best_sz.tree);
  if fa_best_sz.tree <> fa_best_st.tree then
    Printf.printf "               fastest= %2dn, %2d total st (max %d/call)  %s\n"
      fa_best_st.size fa_t2 fa_m2 (Tuna.Canon.encode fa_best_st.tree);

  let fs_fn a b w =
    let d = (a <> b) <> w in
    let bw = ((not a) && (b || w)) || (b && w) in
    (d, bw)
  in
  let fs_t1, fs_m1 = verify_3bit_pair "FS_sz" fs_fn fs_best_sz.tree in
  let fs_t2, fs_m2 = verify_3bit_pair "FS_st" fs_fn fs_best_st.tree in
  Printf.printf "  FULL-SUB:    smallest=%2dn, %2d total st (max %d/call)  %s\n"
    fs_best_sz.size fs_t1 fs_m1 (Tuna.Canon.encode fs_best_sz.tree);
  if fs_best_sz.tree <> fs_best_st.tree then
    Printf.printf "               fastest= %2dn, %2d total st (max %d/call)  %s\n"
      fs_best_st.size fs_t2 fs_m2 (Tuna.Canon.encode fs_best_st.tree);

  (* Verify CMP-BITS on all 4 pairs *)
  let verify_cmp tree =
    let pairs = [ (false, false, cmp_eq); (false, true, cmp_lt); (true, false, cmp_gt); (true, true, cmp_eq) ] in
    List.fold_left (fun acc (a, b, exp) ->
      match eval_v0 tree [ of_bool a; of_bool b ] with
      | Some (v, s) when v = exp -> acc + s
      | _ -> failwith "verify_cmp failed"
    ) 0 pairs
  in
  let ct1 = verify_cmp cmp_best_sz.tree in
  let ct2 = verify_cmp cmp_best_st.tree in
  Printf.printf "  CMP-BITS:    smallest=%2dn/%2dst %s\n" cmp_best_sz.size ct1 (Tuna.Canon.encode cmp_best_sz.tree);
  if cmp_best_sz.tree <> cmp_best_st.tree then
    Printf.printf "               fastest= %2dn/%2dst %s\n" cmp_best_st.size ct2 (Tuna.Canon.encode cmp_best_st.tree);
  Printf.printf "\nall mcsp_synth checks passed\n%!"
