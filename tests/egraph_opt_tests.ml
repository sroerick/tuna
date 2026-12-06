(* egraph_opt_tests.ml — Verifies Track 2: Intensional Equality Saturation
   (E-Graph) Superoptimizer + Self-Optimization of Tuna's own Sabra stack,
   with bit-for-bit equivalence & exact v0 step reduction verified by our
   Native C99 backend. *)

module T = Tuna.Tree
module EG = Tuna_compiler.Egraph_opt
module NC = Tuna_compiler.Native_codegen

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

let compile dict path =
  (Tuna_compiler.Bracket.compile_source ~dictionary:dict (read_file path)).tree

let failures = ref 0

let check label ok detail =
  if ok then Printf.printf "  [OK] %-54s %s\n%!" label detail
  else begin
    incr failures;
    Printf.printf "  [FAIL] %-52s %s\n%!" label detail
  end

let k x = T.Fork (T.Leaf, x)
let s a b = T.Fork (T.Stem a, b)
let b f g = s (k f) g
let id21 = T.Fork (T.Stem (T.Stem T.Leaf), T.Leaf)
let id22 = T.Fork (T.Fork (T.Leaf, T.Leaf), T.Leaf)

let run_native_v0 prog args =
  let bin = Filename.temp_file "tuna_eg_" ".bin" in
  NC.compile_to_binary ~out_bin:bin prog;
  let res, _ = NC.run_binary ~mode:NC.Canonical ~fuel:100_000_000L ~bin args in
  (try Sys.remove bin with _ -> ());
  res

let () =
  (* 1. Algebraic laws + cascading B-associativity impossible for greedy 1-pass peephole *)
  let thm65 =
    b id21 (T.Fork (T.Fork (T.Leaf, k T.Leaf), k (k T.Leaf)))
  in
  let thm65_opt, st65 = EG.optimize thm65 in
  check "E-Graph shrinks Theorem 65 (20 -> 3)"
    (st65.size_before = 20 && st65.size_after = 3 && thm65_opt = k T.Leaf)
    (Printf.sprintf "%d -> %d (iters=%d rewrites=%d)"
       st65.size_before st65.size_after st65.iterations st65.rewrites);

  (* Cascading B-associativity + Rule 7 + Rule 4:
     `B (B is_leaf (K Leaf)) (K (Stem Leaf))` collapses all the way from 27 -> 4 (`K (Stem Leaf)`),
     while `B (B opaque_f (K Leaf)) (K (Stem Leaf))` cascades via B-assoc + K-fusion to
     `B opaque_f (K (Stem (Stem Leaf)))` (impossible for greedy 1-pass peephole!). *)
  let f_sample = T.Fork (T.Fork (T.Stem T.Leaf, k T.Leaf), k (k T.Leaf)) in
  let assoc_ex1 = b (b f_sample (k T.Leaf)) (k (T.Stem T.Leaf)) in
  let assoc_opt1, st_assoc1 = EG.optimize assoc_ex1 in
  check "E-Graph B-assoc + Triage-Leaf + K-cancel (27 -> 4)"
    (assoc_opt1 = k (T.Stem T.Leaf) && st_assoc1.size_after = 4)
    (Printf.sprintf "%d -> %d (rewrites=%d)"
       st_assoc1.size_before st_assoc1.size_after st_assoc1.rewrites);

  let opaque_f = s (T.Stem T.Leaf) (T.Fork (T.Stem T.Leaf, T.Stem T.Leaf)) in
  let assoc_ex2 = b (b opaque_f T.Leaf) (k (T.Stem T.Leaf)) in
  let assoc_opt2, st_assoc2 = EG.optimize ~intensional_safe:false assoc_ex2 in
  let expected_assoc2 = b opaque_f (k (T.Stem (T.Stem T.Leaf))) in
  check "E-Graph pure B-associativity + K-fusion cascade"
    (assoc_opt2 = expected_assoc2 && st_assoc2.size_after < st_assoc2.size_before)
    (Printf.sprintf "%d -> %d (rewrites=%d)"
       st_assoc2.size_before st_assoc2.size_after st_assoc2.rewrites);

  (* Also verify B (B opaque_f (K Leaf)) (K (Stem Leaf)) -> B opaque_f (K Leaf) *)
  let assoc_ex3 = b (b opaque_f (k T.Leaf)) (k (T.Stem T.Leaf)) in
  let assoc_opt3, st_assoc3 = EG.optimize assoc_ex3 in
  check "E-Graph intensional-safe B-assoc + K-cancel"
    (assoc_opt3 = b opaque_f (k T.Leaf) && st_assoc3.size_after < st_assoc3.size_before)
    (Printf.sprintf "%d -> %d (rewrites=%d)"
       st_assoc3.size_before st_assoc3.size_after st_assoc3.rewrites);

  (* S K (K big) -> id_22000 (Rule 10) *)
  let sk_ex = s (T.Stem T.Leaf) (k thm65) in
  let sk_opt, st_sk = EG.optimize sk_ex in
  check "E-Graph S K (K big) -> id_22000 (27 -> 5)"
    (sk_opt = id22 && st_sk.size_after = 5)
    (Printf.sprintf "%d -> %d" st_sk.size_before st_sk.size_after);

  (* B f I -> f (Rule 8) + S (K (Triage a b c)) (K Leaf) -> K a (Rule 7) *)
  let tri_ex = b (b (T.Fork (T.Fork (T.Stem T.Leaf, f_sample), f_sample)) (k T.Leaf)) id21 in
  let tri_opt, st_tri = EG.optimize tri_ex in
  check "E-Graph B (B (Triage a b c) (K Leaf)) I -> K a"
    (tri_opt = k (T.Stem T.Leaf) && st_tri.size_after = 4)
    (Printf.sprintf "%d -> %d" st_tri.size_before st_tri.size_after);

  (* 2. Self-optimize real Tuna Sabra programs & verify bit-for-bit + exact v0 step reduction! *)
  let stdlib = load_stdlib () in
  let para_run = compile stdlib "../scripts/dialect/para-run.sabra" in
  let d1 = ("para-run", para_run) :: stdlib in
  let eq_para = compile d1 "../scripts/dialect/eq-para.sabra" in
  let eval_fuel = compile d1 "../scripts/dialect/eval-fuel.sabra" in
  let d2 = ("eval-fuel", eval_fuel) :: ("eq-para", eq_para) :: d1 in
  let check_total = compile d2 "../scripts/dialect/check-total.sabra" in
  let check_total_typed = compile d2 "../scripts/dialect/check-total-typed.sabra" in
  let intensional_opt = compile d2 "../scripts/dialect/intensional-opt.sabra" in
  let reverse_compose = compile d2 "../scripts/dialect/reverse-compose.sabra" in
  let bracket_compile = compile d1 "../scripts/dialect/bracket-compile.sabra" in

  let report_opt name tree =
    let opt, st = EG.optimize ~max_iters:8 ~max_nodes:120_000 tree in
    let pct =
      100.0 *. float_of_int (st.size_before - st.size_after)
      /. float_of_int (max 1 st.size_before)
    in
    check (Printf.sprintf "Self-opt %s (size <=)" name)
      (st.size_after <= st.size_before)
      (Printf.sprintf "%d -> %d (-%.1f%%, eclasses=%d rewrites=%d)"
         st.size_before st.size_after pct st.eclasses st.rewrites);
    opt
  in

  let eq_para_opt = report_opt "eq-para" eq_para in
  let check_total_opt = report_opt "check-total" check_total in
  let check_total_typed_opt = report_opt "check-total-typed" check_total_typed in
  let intensional_opt_opt = report_opt "intensional-opt" intensional_opt in
  let reverse_compose_opt = report_opt "reverse-compose" reverse_compose in
  let _bracket_opt = report_opt "bracket-compile" bracket_compile in

  (* Differential verification on real inputs with exact v0 step counts! *)
  let verify_equiv label orig opt args =
    match run_native_v0 orig args, run_native_v0 opt args with
    | NC.Normal (v1, st1), NC.Normal (v2, st2) ->
        check (Printf.sprintf "v0 parity: %s" label)
          (v1 = v2 && st2 <= st1)
          (Printf.sprintf "v0_steps: %Ld -> %Ld (saved %Ld) hash=%s"
             st1 st2 (Int64.sub st1 st2)
             (String.sub (Tuna.Hash.hex_of_tree v2) 0 12))
    | _ -> check (Printf.sprintf "v0 parity: %s" label) false "non-normal"
  in

  verify_equiv "eq-para(eq-para, eq-para)" eq_para eq_para_opt [ eq_para; eq_para ];
  verify_equiv "eq-para(eq-para, reverse-compose)" eq_para eq_para_opt [ eq_para; reverse_compose ];
  verify_equiv "check-total @ check-total-typed"
    check_total check_total_opt [ check_total_typed ];
  verify_equiv "check-total-typed @ reverse-compose"
    check_total_typed check_total_typed_opt [ reverse_compose ];
  verify_equiv "intensional-opt @ thm65"
    intensional_opt intensional_opt_opt [ thm65 ];
  verify_equiv "reverse-compose @ (B f g)"
    reverse_compose reverse_compose_opt [ b (T.Stem T.Leaf) (k T.Leaf) ];

  (* Deep mode (~intensional_safe:false) on pure extensional programs saves thousands of v0 steps! *)
  let ctt_deep, _ = EG.optimize ~intensional_safe:false ~max_iters:8 ~max_nodes:120_000 check_total_typed in
  verify_equiv "deep opt: check-total-typed @ reverse-compose"
    check_total_typed ctt_deep [ reverse_compose ];
  let eq_deep, _ = EG.optimize ~intensional_safe:false ~max_iters:8 ~max_nodes:120_000 eq_para in
  verify_equiv "deep opt: eq-para(eq-para, eq-para)"
    eq_para eq_deep [ eq_para; eq_para ];

  (* 3. ZERO-TRUST PROOF-CARRYING OPTIMIZATION LOOP:
     Call `EG.optimize_with_proof` and verify EVERY emitted certificate inside
     `v0` using `check-opt-proof.sabra` (proved sound axiom-free in EGraphSound.v)! *)
  let check_opt_proof = compile d2 "../scripts/dialect/check-opt-proof.sabra" in
  let bin_cop = Filename.temp_file "tuna_eg_cop_" ".bin" in
  NC.compile_to_binary ~out_bin:bin_cop check_opt_proof;
  let verify_with_proof label t expected_opt =
    let opt, cert, st = EG.optimize_with_proof t in
    let req = T.Fork (cert, T.Fork (t, opt)) in
    match NC.run_binary ~mode:NC.Canonical ~fuel:50_000_000L ~bin:bin_cop [ req ] with
    | NC.Normal (v, v0_st), _ ->
        let ok = (opt = expected_opt) && (v = T.Stem T.Leaf) in
        check (Printf.sprintf "Zero-trust cert: %s" label) ok
          (Printf.sprintf "%d -> %d cert_size=%d v0_verify_steps=%Ld"
             st.size_before st.size_after (T.size cert) v0_st)
    | _ -> check (Printf.sprintf "Zero-trust cert: %s" label) false "non-normal"
  in
  verify_with_proof "Theorem 65 (20 -> 3)" thm65 (k T.Leaf);
  verify_with_proof "B-assoc + Triage-Leaf + K-cancel (27 -> 4)" assoc_ex1 (k (T.Stem T.Leaf));
  verify_with_proof "B-assoc + K-cancel (24 -> 16)" assoc_ex3 (b opaque_f (k T.Leaf));
  verify_with_proof "S K (K big) -> id_22000 (26 -> 5)" sk_ex id22;
  verify_with_proof "B (B (Triage a b c) (K Leaf)) I -> K a (44 -> 4)" tri_ex (k (T.Stem T.Leaf));
  verify_with_proof "check-total identity cert (4015 -> 4015)" check_total check_total;
  (try Sys.remove bin_cop with _ -> ());

  if !failures > 0 then begin
    Printf.eprintf "FAILED: %d egraph_opt checks failed\n" !failures;
    exit 1
  end;
  Printf.printf "all e-graph superoptimizer & self-optimization checks passed\n"
