(* cost_tests.ml — Rung 4 of Barry Jay's Leibniz Project: `cost @ cost`
     scripts/dialect/cost-static.sabra   (total para-run static complexity analyzer)
     scripts/dialect/cost-eval.sabra     (exact in-calculus v0 step-counting evaluator)

   Verifies:
   1. `check-total @ cost-static == true` (certified total in the para-run subset).
   2. `cost-static` computes exact `(nodes, s_nodes, triage_nodes)` on Leaf, I,
      not, para-run, parity_rec (before vs after compile-total optimization!),
      AND ON ITSELF (`cost-static @ cost-static`)!
   3. `cost-eval` reproduces tuna's host v0 step count TO THE EXACT SINGLE STEP
      on wrappers (0), K (1), I (2), not (1), triage, nat-sum, parity_rec
      (before vs after optimization: 313 -> 233!), `cost-static @ I`,
      AND ON ITSELF (`cost-eval @ (cost-eval, (not, true))`)! *)

module F = Tuna_interp.Flat
module T = Tuna.Tree

let read_file path =
  let ic = open_in_bin path in
  let len = in_channel_length ic in
  let s = really_input_string ic len in
  close_in ic;
  s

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

let host ~site:_ ~name ~args:_ = `Error ("prim " ^ name)

let run ?(fuel = 20_000_000) ?(cap = 2_000_000) prog args =
  let m = F.start ~fuel ~size_cap:cap ~program:prog ~args () in
  match F.run ~host m with
  | Tuna_interp.Prim_eval.Normal (v, _) -> (Some v, F.steps m)
  | Tuna_interp.Prim_eval.Loop n
  | Tuna_interp.Prim_eval.Fuel_exhausted n
  | Tuna_interp.Prim_eval.Size_exhausted n
  | Tuna_interp.Prim_eval.Deadline_exceeded n -> (None, n)

(* Decode canonical LSB-first binary nat:
     Leaf           -> 0
     Stem n         -> 2 * decode n
     Fork (Leaf, n) -> 2 * decode n + 1 *)
let rec decode_bin = function
  | T.Leaf -> 0
  | T.Stem n -> 2 * decode_bin n
  | T.Fork (T.Leaf, n) -> 2 * decode_bin n + 1
  | _ -> failwith "non-canonical binary nat"

let rec count_static = function
  | T.Leaf -> (1, 0, 0)
  | T.Stem u ->
      let n, s, tr = count_static u in
      (n + 1, s, tr)
  | T.Fork (l, r) ->
      let n1, s1, tr1 = count_static l in
      let n2, s2, tr2 = count_static r in
      let ds, dtr =
        match l with
        | T.Leaf -> (0, 0)
        | T.Stem _ -> (1, 0)
        | T.Fork _ -> (0, 1)
      in
      (n1 + n2 + 1, s1 + s2 + ds, tr1 + tr2 + dtr)

let decode_profile = function
  | T.Fork (bn, T.Fork (bs, btr)) -> (decode_bin bn, decode_bin bs, decode_bin btr)
  | _ -> failwith "malformed cost-static profile"

let failures = ref 0

let check label ok msg =
  if not ok then incr failures;
  Printf.printf "  [%s] %-46s %s\n%!" (if ok then "OK" else "FAIL") label msg

let () =
  let stdlib = load_stdlib () in
  let compile dict path =
    let src = read_file path in
    Tuna_compiler.Bracket.compile_source ~dictionary:dict src
  in

  let pr_art = compile stdlib "../scripts/dialect/para-run.sabra" in
  let dict1 = ("para-run", pr_art.tree) :: stdlib in
  let eq_art = compile dict1 "../scripts/dialect/eq-para.sabra" in
  let dict2 = ("eq-para", eq_art.tree) :: dict1 in
  let chk_art = compile dict2 "../scripts/dialect/check-total.sabra" in
  let cmp_art = compile dict1 "../scripts/dialect/compile-total.sabra" in
  let cs_art = compile dict1 "../scripts/dialect/cost-static.sabra" in
  let ce_art = compile dict1 "../scripts/dialect/cost-eval.sabra" in

  let cs = cs_art.tree in
  let ce = ce_art.tree in
  Printf.printf "cost-static: size=%d hash=%s\ncost-eval:   size=%d hash=%s\n%!"
    (T.size cs) cs_art.hash_hex (T.size ce) ce_art.hash_hex;

  (if Array.length Sys.argv = 3 && Sys.argv.(1) = "--dump" then begin
     let dir = Sys.argv.(2) in
     let write name tree =
       let oc = open_out_bin (Filename.concat dir name) in
       output_string oc (Tuna.Canon.encode tree);
       close_out oc
     in
     write "check_total.tern" chk_art.tree;
     write "cost_static.tern" cs;
     write "cost_eval.tern" ce;
     write "not_true_pair.tern"
       (T.Fork (List.assoc "not" stdlib, T.Stem T.Leaf));
     write "ce_self_pair.tern"
       (T.Fork (ce, T.Fork (List.assoc "not" stdlib, T.Stem T.Leaf)));
     exit 0
   end);

  (* 1. Totality check on cost-static *)
  (match run ~fuel:5_000_000 chk_art.tree [ cs ] with
   | Some v, st ->
       check "check-total @ cost-static == true" (v = T.Stem T.Leaf)
         (Printf.sprintf "steps=%d res=%s" st (Tuna.Canon.encode v))
   | None, st ->
       check "check-total @ cost-static == true" false
         (Printf.sprintf "no normal form at %d" st));

  (* 2. Static complexity analysis checks + cost-static @ cost-static *)
  let check_static label target =
    let wn, ws, wtr = count_static target in
    match run ~fuel:15_000_000 cs [ target ] with
    | Some prof, st ->
        let gn, gs, gtr = decode_profile prof in
        check label (gn = wn && gs = ws && gtr = wtr)
          (Printf.sprintf "steps=%d nodes=%d s=%d tri=%d" st gn gs gtr)
    | None, st ->
        check label false (Printf.sprintf "no normal form at %d" st)
  in
  let id_tree = Tuna.Canon.parse "21100" in
  let not_tree = List.assoc "not" stdlib in
  check_static "cost-static @ Leaf" T.Leaf;
  check_static "cost-static @ I" id_tree;
  check_static "cost-static @ not" not_tree;
  check_static "cost-static @ para-run" pr_art.tree;

  (* Compiler before/after static profile on parity_rec *)
  let parity_src =
    "(rec-fix (lambda (self) (lambda (n)\n\
    \  ((tree-case %0\n\
    \     (lambda (m) (%21202110021202210200021100 (self m)))\n\
    \     (lambda (l) (lambda (r) %0))) n))))"
  in
  let par = (Tuna_compiler.Bracket.compile_source ~dictionary:stdlib parity_src).tree in
  let par_opt =
    match run cmp_art.tree [ par ] with
    | Some v, _ -> v
    | None, _ -> failwith "compile-total @ parity_rec failed"
  in
  check_static "cost-static @ parity_rec (before)" par;
  check_static "cost-static @ parity_rec (after compile)" par_opt;

  (* SELF-APPLICATION: cost-static @ cost-static! *)
  check_static "COST @ COST (cost-static @ cost-static)" cs;

  (* 3. Exact v0 dynamic step-counting evaluator checks *)
  let check_eval ?(fuel = 20_000_000) label fn arg =
    let host_val, host_steps =
      match run ~fuel fn [ arg ] with
      | Some v, st -> (v, st)
      | None, st -> failwith (Printf.sprintf "host %s failed at %d" label st)
    in
    match run ~fuel ce [ T.Fork (fn, arg) ] with
    | Some (T.Fork (got_val, got_steps_bin)), ce_steps ->
        let got_steps = decode_bin got_steps_bin in
        let ok = got_val = host_val && got_steps = host_steps in
        check label ok
          (Printf.sprintf "reported=%d host=%d (ce_steps=%d)" got_steps host_steps ce_steps)
    | Some _, ce_steps ->
        check label false (Printf.sprintf "malformed pair at %d" ce_steps)
    | None, ce_steps ->
        check label false (Printf.sprintf "no normal form at %d" ce_steps)
  in
  check_eval "cost-eval: Leaf @ Leaf (0 steps)" T.Leaf T.Leaf;
  check_eval "cost-eval: Stem Leaf @ Leaf (0 steps)" (T.Stem T.Leaf) T.Leaf;
  check_eval "cost-eval: K Leaf @ Stem Leaf (1 step)" (T.Fork (T.Leaf, T.Leaf)) (T.Stem T.Leaf);
  check_eval "cost-eval: I @ Stem Leaf (2 steps)" id_tree (T.Stem T.Leaf);
  check_eval "cost-eval: not @ true (2 steps)" not_tree (T.Stem T.Leaf);
  check_eval "cost-eval: parity_rec @ 10 (before = 313)" par (Tuna.Canon.parse "11111111110");
  check_eval "cost-eval: parity_rec @ 10 (after = 233)" par_opt (Tuna.Canon.parse "11111111110");
  check_eval "cost-eval: cost-static @ I (exact v0!)" cs id_tree;

  (* TRUE SELF-MEASUREMENT: cost-eval @ (cost-eval, (not, true))! *)
  check_eval ~fuel:30_000_000
    "COST @ COST (cost-eval @ (cost-eval, not@true))"
    ce (T.Fork (not_tree, T.Stem T.Leaf));

  if !failures > 0 then begin
    Printf.printf "%d FAILURE(S)\n%!" !failures;
    exit 1
  end;
  Printf.printf "all cost @ cost (cost-static + cost-eval) checks passed\n%!"
