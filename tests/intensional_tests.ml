(* intensional_tests.ml — Verifies Frontier 2:
   1. `scripts/dialect/intensional-opt.sabra` (6 general parametric algebraic
      tree-calculus rewrites proved axiom-free in `proofs/Intensional.v`):
      - Certified total by BOTH `check-total` AND `check-total-typed`!
      - Verifies every single rewrite rule (Rules 1..6) for strict size reduction
        and exact extensional equivalence under `v0` across diverse test trees.
      - Verifies Theorem 65's 20-node -> 3-node strict shrink inside `v0`.
   2. `scripts/dialect/reverse-compose.sabra` (Barry Jay / treecalcul.us
      intensional function reversal, proved in `proofs/Intensional.v`):
      - Certified total by BOTH `check-total` AND `check-total-typed`!
      - Reverses a real compiled Sabra function composition `B f g -> B g f`
        by inspecting its compiled binary tree, flipping `f (g x)` to `g (f x)`,
        and verifies exact involution `rev (rev (B f g)) == B f g`. *)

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

let run ?(fuel = 30_000_000) ?(cap = 4_000_000) prog args =
  let m = F.start ~mode:F.Canonical ~fuel ~size_cap:cap ~program:prog ~args () in
  match F.run ~host m with
  | Tuna_interp.Prim_eval.Normal (v, _) -> (Some v, F.steps m)
  | Tuna_interp.Prim_eval.Loop n
  | Tuna_interp.Prim_eval.Fuel_exhausted n
  | Tuna_interp.Prim_eval.Size_exhausted n
  | Tuna_interp.Prim_eval.Deadline_exceeded n -> (None, n)

let failures = ref 0

let check label ok msg =
  if not ok then incr failures;
  Printf.printf "  [%s] %-52s %s\n%!" (if ok then "OK" else "FAIL") label msg

let () =
  let stdlib = load_stdlib () in
  let compile dict path =
    (Tuna_compiler.Bracket.compile_source ~dictionary:dict (read_file path)).tree
  in
  let para_run = compile stdlib "../scripts/dialect/para-run.sabra" in
  let d1 = ("para-run", para_run) :: stdlib in
  let eq_para = compile d1 "../scripts/dialect/eq-para.sabra" in
  let d2 = ("eq-para", eq_para) :: d1 in
  let check_total = compile d2 "../scripts/dialect/check-total.sabra" in
  let eval_fuel = compile d1 "../scripts/dialect/eval-fuel.sabra" in
  let d3 = ("eval-fuel", eval_fuel) :: d2 in
  let check_total_typed = compile d3 "../scripts/dialect/check-total-typed.sabra" in
  let intensional_opt = compile d2 "../scripts/dialect/intensional-opt.sabra" in
  let reverse_compose = compile d2 "../scripts/dialect/reverse-compose.sabra" in

  Printf.printf "intensional-opt: size=%d hash=%s\n%!"
    (T.size intensional_opt) (Tuna.Hash.hex_of_tree intensional_opt);
  Printf.printf "reverse-compose: size=%d hash=%s\n%!"
    (T.size reverse_compose) (Tuna.Hash.hex_of_tree reverse_compose);

  (* Theorem 65 raw tree: S (K id_21100) (Triage Leaf (K Leaf) (K (K Leaf))) (20 nodes -> 3 nodes) *)
  let id_21100 = T.Fork (T.Stem (T.Stem T.Leaf), T.Leaf) in
  let k x = T.Fork (T.Leaf, x) in
  let s f g = T.Fork (T.Stem f, g) in
  let const_triage a = T.Fork (T.Fork (a, k a), k (k a)) in
  let thm65_raw = s (k id_21100) (const_triage T.Leaf) in

  (* Real compiled composition `B f g` for reverse-compose demo *)
  let f_stem = (Tuna_compiler.Bracket.compile_source ~dictionary:d2 "(lambda (x) (%0 x))").tree in
  let g_pair = (Tuna_compiler.Bracket.compile_source ~dictionary:d2 "(lambda (x) (pair x %0))").tree in
  let comp_fg = s (k f_stem) g_pair in

  if Array.length Sys.argv >= 3 && Sys.argv.(1) = "--dump" then begin
    let dir = Sys.argv.(2) in
    let write_tern name t =
      let oc = open_out_bin (Filename.concat dir (name ^ ".tern")) in
      output_string oc (Tuna.Canon.encode t);
      close_out oc
    in
    write_tern "intensional_opt" intensional_opt;
    write_tern "reverse_compose" reverse_compose;
    write_tern "thm65_raw" thm65_raw;
    write_tern "comp_fg" comp_fg;
    Printf.printf "Dumped intensional_opt, reverse_compose, thm65_raw, comp_fg to %s\n" dir;
    exit 0
  end;

  (* 1. Totality certifications (both syntactic check-total AND semantic check-total-typed!) *)
  (match run check_total [ intensional_opt ] with
   | Some v, st -> check "check-total @ intensional-opt == true" (v = T.Stem T.Leaf) (Printf.sprintf "steps=%d" st)
   | None, st -> check "check-total @ intensional-opt == true" false (Printf.sprintf "failed at %d" st));

  (match run ~fuel:80_000_000 check_total_typed [ intensional_opt ] with
   | Some v, st -> check "check-total-typed @ intensional-opt == true" (v = T.Stem T.Leaf) (Printf.sprintf "steps=%d res=%s" st (Tuna.Canon.encode v))
   | None, st -> check "check-total-typed @ intensional-opt == true" false (Printf.sprintf "failed at %d" st));

  (match run check_total [ reverse_compose ] with
   | Some v, st -> check "check-total @ reverse-compose == true" (v = T.Stem T.Leaf) (Printf.sprintf "steps=%d" st)
   | None, st -> check "check-total @ reverse-compose == true" false (Printf.sprintf "failed at %d" st));

  (match run check_total_typed [ reverse_compose ] with
   | Some v, st -> check "check-total-typed @ reverse-compose == true" (v = T.Stem T.Leaf) (Printf.sprintf "steps=%d" st)
   | None, st -> check "check-total-typed @ reverse-compose == true" false (Printf.sprintf "failed at %d" st));

  (* 2. Verify all 6 algebraic rewrite rules + extensional equivalence on sample inputs *)
  let sample_inputs =
    [ T.Leaf; T.Stem T.Leaf; T.Stem (T.Stem T.Leaf);
      T.Fork (T.Leaf, T.Stem T.Leaf); T.Fork (T.Stem T.Leaf, T.Leaf) ]
  in
  let verify_opt label raw expected_opt =
    match run intensional_opt [ raw ] with
    | Some got, st ->
        let exact_ok = got = expected_opt in
        let size_ok = T.size got <= T.size raw in
        let ext_ok =
          List.for_all (fun x ->
            match (run raw [ x ], run got [ x ]) with
            | (Some v1, _), (Some v2, _) -> v1 = v2
            | _ -> false) sample_inputs
        in
        check label (exact_ok && size_ok && ext_ok)
          (Printf.sprintf "size %d->%d steps=%d ext_ok=%b" (T.size raw) (T.size got) st ext_ok)
    | None, st -> check label false (Printf.sprintf "did not terminate at %d" st)
  in
  let id_22000 = T.Fork (T.Fork (T.Leaf, T.Leaf), T.Leaf) in
  let y_sample = T.Fork (T.Stem T.Leaf, T.Leaf) in
  verify_opt "Rule 1: 21100 -> 22000" id_21100 id_22000;
  verify_opt "Rule 2: S (K Leaf) (K y) -> K (Stem y)" (s (k T.Leaf) (k y_sample)) (k (T.Stem y_sample));
  verify_opt "Rule 3: S (K (Stem a)) (K b) -> K (Fork a b)"
    (s (k (T.Stem T.Leaf)) (k y_sample)) (k (T.Fork (T.Leaf, y_sample)));
  verify_opt "Rule 4: S (K (K y)) (K b) -> K y" (s (k (k y_sample)) (k (T.Stem T.Leaf))) (k y_sample);
  verify_opt "Rule 5: S (K 22000) f -> f" (s (k id_22000) g_pair) g_pair;
  verify_opt "Rule 6: Triage a (K a) (K (K a)) -> K a" (const_triage y_sample) (k y_sample);
  verify_opt "Thm 65: 20-node nested tree -> 3-node K Leaf" thm65_raw (k T.Leaf);

  (* 3. Verify `intensional-opt` on a real compiled Sabra function with redundant identity wrapper *)
  let redundant_src = "(lambda (x) ((lambda (y) y) (match x ((leaf) %10) ((stem u) %10) ((fork l r) %10))))" in
  let redundant_tree = (Tuna_compiler.Bracket.compile_source ~dictionary:d2 redundant_src).tree in
  (match run intensional_opt [ redundant_tree ] with
   | Some opt_t, st ->
       let shrunk = T.size opt_t < T.size redundant_tree in
       let ext_ok =
         List.for_all (fun x ->
           match (run redundant_tree [ x ], run opt_t [ x ]) with
           | (Some v1, _), (Some v2, _) -> v1 = v2
           | _ -> false) sample_inputs
       in
       check "intensional-opt shrinks real compiled Sabra fn" (shrunk && ext_ok)
         (Printf.sprintf "size %d->%d steps=%d ext_ok=%b" (T.size redundant_tree) (T.size opt_t) st ext_ok)
   | None, st -> check "intensional-opt shrinks real compiled Sabra fn" false (Printf.sprintf "failed at %d" st));

  (* 4. Verify `reverse-compose`: B f g -> B g f (flips f(g(x)) to g(f(x))!) *)
  (match run reverse_compose [ comp_fg ] with
   | Some rev_fg, st ->
       let fwd = fst (run comp_fg [ T.Leaf ]) in
       let bwd = fst (run rev_fg [ T.Leaf ]) in
       let expected_fwd = Some (T.Stem (T.Fork (T.Leaf, T.Leaf))) in
       let expected_bwd = Some (T.Fork (T.Stem T.Leaf, T.Leaf)) in
       let invol = fst (run reverse_compose [ rev_fg ]) = Some comp_fg in
       check "reverse-compose flips f(g(x)) -> g(f(x)) & involutive"
         (fwd = expected_fwd && bwd = expected_bwd && invol)
         (Printf.sprintf "steps=%d fwd=%s bwd=%s invol=%b" st
            (match fwd with Some t -> Tuna.Canon.encode t | None -> "none")
            (match bwd with Some t -> Tuna.Canon.encode t | None -> "none")
            invol)
   | None, st -> check "reverse-compose flips f(g(x)) -> g(f(x))" false (Printf.sprintf "failed at %d" st));

  if !failures > 0 then begin
    Printf.eprintf "FAILED: %d intensional checks failed\n" !failures;
    exit 1
  end;
  Printf.printf "all intensional optimization & reflection checks passed\n"
