(* Wave 3 Test Suite:
   - Wave 3.2: `certify-security.sabra` (Total Functional NI, Timing NI,
     3-way security separation, and certified linear `O(|x|)` paramorphism gas)
   - Wave 3.3: `Silicon_synth` (Alien Silicon 2.0 hybrid exhaustive + triage
     synthesizer for `S`-free optimal combinators) *)

open Tuna.Tree
module B = Tuna_compiler.Bracket
module Eval = Tuna_interp.Eval
module SS = Tuna_compiler.Silicon_synth

let pass_count = ref 0
let fail_count = ref 0

let check name cond =
  if cond then (
    incr pass_count;
    Printf.printf "  [OK]   %s\n%!" name)
  else (
    incr fail_count;
    Printf.printf "  [FAIL] %s\n%!" name)

let read_file path =
  let ic = open_in path in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic;
  s

let root_dir =
  if Sys.file_exists "stdlib/v1/trees" then "."
  else ".."

let rel p = Filename.concat root_dir p

let load_stdlib () =
  let tbl = Hashtbl.create 128 in
  let ic = open_in_bin (rel "stdlib/v1/trees") in
  (try
     while true do
       let line = String.trim (input_line ic) in
       if line <> "" && line.[0] <> '#' then
         match String.split_on_char ' ' line with
         | name :: _hash :: tern :: _ ->
             Hashtbl.replace tbl name (Tuna.Canon.parse tern)
         | _ -> ()
     done
   with End_of_file -> close_in ic);
  tbl

let compile_with env path =
  let src = read_file (rel path) in
  let dict = Hashtbl.fold (fun k v acc -> (k, v) :: acc) env [] in
  (B.compile_source ~dictionary:dict src).tree

let eval_v0 ?(fuel = 5_000_000) ?(size_cap = 1_000_000) prog args =
  match Eval.eval ~mode:Eval.Canonical ~fuel ~size_cap ~program:prog args with
  | Eval.Normal (v, st) -> (v, st)
  | Eval.Fuel_exhausted st -> failwith (Printf.sprintf "Fuel exhausted at %d" st)
  | Eval.Size_exhausted st -> failwith (Printf.sprintf "Size exhausted at %d" st)
  | Eval.Loop st -> failwith (Printf.sprintf "Loop at %d" st)
  | Eval.Deadline_exceeded st -> failwith (Printf.sprintf "Deadline at %d" st)

let eval_v1 ?(fuel = 5_000_000) ?(size_cap = 1_000_000) prog args =
  match Eval.eval ~mode:Eval.Sharing ~fuel ~size_cap ~program:prog args with
  | Eval.Normal (v, st) -> (v, st)
  | Eval.Fuel_exhausted st -> failwith (Printf.sprintf "v1 Fuel exhausted at %d" st)
  | Eval.Size_exhausted st -> failwith (Printf.sprintf "v1 Size exhausted at %d" st)
  | Eval.Loop st -> failwith (Printf.sprintf "v1 Loop at %d" st)
  | Eval.Deadline_exceeded st -> failwith (Printf.sprintf "v1 Deadline at %d" st)

let () =
  Printf.printf "=== Wave 3.2: Intensional Security & Linear Gas Certifier ===\n%!";
  let env = load_stdlib () in
  let para_run = compile_with env "scripts/dialect/para-run.sabra" in
  Hashtbl.replace env "para-run" para_run;
  let eq_para = compile_with env "scripts/dialect/eq-para.sabra" in
  Hashtbl.replace env "eq-para" eq_para;
  let check_total = compile_with env "scripts/dialect/check-total.sabra" in
  let analyze = compile_with env "scripts/dialect/intensional-analyze.sabra" in
  let cert_sec = compile_with env "scripts/dialect/certify-security.sabra" in

  Printf.printf "  certify-security.sabra compiled size = %d nodes\n%!" (size cert_sec);

  (* 1. Self-certification: check-total and is-prim-free *)
  let tot, tot_st = eval_v1 check_total [ cert_sec ] in
  check (Printf.sprintf "certify-security.sabra passes check-total (v1 steps=%d)" tot_st)
    (tot = Stem Leaf);
  let pure, _ = eval_v1 analyze [ Fork (Leaf, cert_sec) ] in
  check "certify-security.sabra passes is-prim-free" (pure = Stem Leaf);

  (* Build test functions matching SecurityAndGas.v *)
  let k_comb = Stem Leaf in
  let is_leaf = Hashtbl.find env "is-leaf" in
  let first_fn = Hashtbl.find env "first" in
  let compose f g = Fork (Stem (Fork (Leaf, f)), g) in
  let id_22000 = Fork (Fork (Leaf, Leaf), Leaf) in

  let ni_safe_fn = compose k_comb is_leaf in          (* B K is-leaf *)
  let kk_leaf = Fork (Leaf, Fork (Leaf, Leaf)) in     (* K (K Leaf) *)
  let const_time_secret_fn = Fork (Leaf, id_22000) in (* K id_22000 *)
  let timing_leak_fn = Fork (Leaf, first_fn) in       (* K first *)

  let mode_ni = Leaf in
  let mode_tni = Stem Leaf in
  let mode_lin = Stem (Stem Leaf) in

  let run_sec mode fn = fst (eval_v0 cert_sec [ Fork (mode, fn) ]) in

  (* 2. Functional Non-Interference (mode = %0) *)
  check "certify-ni ACCEPTS K (Stem Leaf)" (run_sec mode_ni k_comb = Stem Leaf);
  check "certify-ni ACCEPTS K (K Leaf)" (run_sec mode_ni kk_leaf = Stem Leaf);
  check "certify-ni ACCEPTS B K is-leaf (ni_safe_fn)" (run_sec mode_ni ni_safe_fn = Stem Leaf);
  check "certify-ni REJECTS K id_22000 (leaks secret value)"
    (run_sec mode_ni const_time_secret_fn = Leaf);
  check "certify-ni REJECTS K first (leaks secret + timing)"
    (run_sec mode_ni timing_leak_fn = Leaf);

  (* 3. Timing Non-Interference (mode = %10) — sharp 3-way separation! *)
  check "certify-timing-ni ACCEPTS B K is-leaf (NI => TimingNI)"
    (run_sec mode_tni ni_safe_fn = Stem Leaf);
  check "certify-timing-ni ACCEPTS K id_22000 (constant-time secret use!)"
    (run_sec mode_tni const_time_secret_fn = Stem Leaf);
  check "certify-timing-ni REJECTS K first (1 step vs 2 step timing leak!)"
    (run_sec mode_tni timing_leak_fn = Leaf);

  (* Direct v0 step-count verification of the timing separation! *)
  let _, st_ct_1 = eval_v0 const_time_secret_fn [ Leaf; Leaf ] in
  let _, st_ct_2 = eval_v0 const_time_secret_fn [ Leaf; Fork (Stem Leaf, Leaf) ] in
  check (Printf.sprintf "const_time_secret_fn exact v0 steps equal (%d = %d)" st_ct_1 st_ct_2)
    (st_ct_1 = st_ct_2);
  let _, st_lk_1 = eval_v0 timing_leak_fn [ Leaf; Leaf ] in
  let _, st_lk_2 = eval_v0 timing_leak_fn [ Leaf; Fork (Leaf, Leaf) ] in
  check (Printf.sprintf "timing_leak_fn exact v0 steps differ (%d <> %d)" st_lk_1 st_lk_2)
    (st_lk_1 <> st_lk_2);

  (* 4. Certified Linear O(|x|) Paramorphism Gas (mode = %110) *)
  let mk_para_tree fl fs ff =
    let spec = Fork (Fork (fl, fs), ff) in
    Fork (Stem (Fork (Stem (Fork (Leaf, Stem (Stem para_run))), Stem Leaf)), Fork (Leaf, spec))
  in
  let simple_size_para = mk_para_tree Leaf (Fork (Leaf, Leaf)) (Fork (Leaf, Leaf)) in
  let omega =
    let self_app = Fork (Stem (Fork (Fork (Leaf, Leaf), Leaf)), Fork (Fork (Leaf, Leaf), Leaf)) in
    Fork (Stem self_app, self_app)
  in
  check "certify-linear-para ACCEPTS simple single-pass para-run function"
    (run_sec mode_lin simple_size_para = Stem Leaf);
  check "certify-linear-para ACCEPTS eq-para.sabra (non-nested para-run)"
    (run_sec mode_lin eq_para = Stem Leaf);
  check "certify-linear-para REJECTS omega (unbounded recursion)"
    (run_sec mode_lin omega = Leaf);
  check "certify-linear-para REJECTS nested para-run (check-total.sabra)"
    (run_sec mode_lin check_total = Leaf);

  Printf.printf "\n=== Wave 3.3: Alien Silicon 2.0 Synthesizer ===\n%!";
  let t0 = Unix.gettimeofday () in
  let results = SS.synthesize_all ~max_size:24 () in
  let elapsed = Unix.gettimeofday () -. t0 in
  Printf.printf "  Synthesized %d/%d specs in %.3fs:\n%!"
    (List.length results) (List.length SS.builtin_specs) elapsed;
  List.iter
    (fun (r : SS.synthesis_result) ->
      Printf.printf "    %-14s size=%2d  max_steps=%2d  tot_steps=%2d  s_free=%b  ternary=%s\n%!"
        r.spec_name r.size r.max_steps r.total_steps r.s_free (Tuna.Canon.encode r.tree))
    results;

  check "Synthesized all 6 Alien Silicon 2.0 combinators"
    (List.length results = List.length SS.builtin_specs);
  List.iter
    (fun (r : SS.synthesis_result) ->
      check (Printf.sprintf "%s is S-free (EvalCostNoS) and size <= 24" r.spec_name)
        (r.s_free && r.size <= 24))
    results;

  Printf.printf "\n=== Summary: %d passed, %d failed ===\n%!" !pass_count !fail_count;
  if !fail_count > 0 then exit 1
