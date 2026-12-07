(* evolve_tests.ml — End-to-End Verification of `tuna evolve` (Closed-Loop
 * Proof-Carrying Self-Improvement Engine):
 *   1. E-Graph compression + live AOT verification via stdlib/v2's embedded
 *      `check-opt-proof` and `check-total`
 *   2. Alien Silicon 3.0 synthesis (`bool-converse-imp`, `bool-exactly1`,
 *      `bool-eq3`, `half-adder`, `half-sub`, `tree-tag`, `is-stem-stem`) +
 *      live AOT proof verification via stdlib/v2's embedded `tree-kernel`
 *   3. Autonomous universal rewrite-rule discovery (14 strictly-shrinking laws
 *      proved natively and verified via `tree-kernel` AOT!) *)

open Tuna.Tree
module B = Tuna_compiler.Bracket
module EV = Tuna_compiler.Evolve
module NC = Tuna_compiler.Native_codegen
module TK = Tuna_compiler.Tree_kernel
module SD = Tuna_stdlib.Std_dict

let pass_count = ref 0
let fail_count = ref 0

let check name cond =
  if cond then (
    incr pass_count;
    Printf.printf "  [OK]   %s\n%!" name)
  else (
    incr fail_count;
    Printf.printf "  [FAIL] %s\n%!" name)

let () =
  Printf.printf "=== tuna evolve: Closed-Loop Proof-Carrying Self-Improvement Suite ===\n%!";
  let d2 = SD.dictionary_v2 () in
  let find2 n = List.assoc n d2 in

  (* Compile stdlib/v2's own embedded verifiers to AOT C binaries *)
  let cop_bin = Filename.temp_file "tuna_ev_cop_" ".bin" in
  let tk_bin = Filename.temp_file "tuna_ev_tk_" ".bin" in
  let tot_bin = Filename.temp_file "tuna_ev_tot_" ".bin" in
  NC.compile_to_binary ~out_bin:cop_bin (find2 "check-opt-proof");
  NC.compile_to_binary ~out_bin:tk_bin (find2 "tree-kernel");
  NC.compile_to_binary ~out_bin:tot_bin (find2 "check-total");

  let check_opt_aot (c : EV.compress_result) =
    let req = Fork (c.cert_tree, Fork (c.orig_tree, c.opt_tree)) in
    match NC.run_binary ~mode:NC.Aot ~fuel:50_000_000L ~bin:cop_bin [ req ] with
    | NC.Normal (Stem Leaf, _), _ -> true
    | _ -> false
  in
  let check_total_aot t =
    match NC.run_binary ~mode:NC.Aot ~fuel:50_000_000L ~bin:tot_bin [ t ] with
    | NC.Normal (Stem Leaf, _), _ -> true
    | _ -> false
  in
  let check_kernel_aot ctx lhs rhs pf =
    let req = TK.encode_request ctx lhs rhs pf in
    match NC.run_binary ~mode:NC.Aot ~fuel:50_000_000L ~bin:tk_bin [ req ] with
    | NC.Normal (Stem Leaf, _), dt -> (true, dt *. 1000.0)
    | _, dt -> (false, dt *. 1000.0)
  in

  (* 1. Proof-carrying E-graph compression on a deliberately unoptimized Sabra tree
        + representative stdlib/v2 entries *)
  let id_21100 = Tuna.Canon.parse "21100" in
  let compose f g = Fork (Stem (Fork (Leaf, f)), g) in
  let redundant_triage =
    Fork (Fork (Leaf, Fork (Leaf, Leaf)), Fork (Leaf, Fork (Leaf, Leaf)))
  in
  let unopt_prog =
    compose id_21100 (compose (Fork (Leaf, redundant_triage)) id_21100)
  in
  let sabra_prog =
    (B.compile_source ~dictionary:d2 "(lambda (x) (id (id-sk (not (not x)))))").tree
  in
  let targets =
    [ ("unopt-compose-triage", unopt_prog);
      ("sabra-double-id-not", sabra_prog);
      ("v2:check-total", find2 "check-total");
      ("v2:int-add", find2 "int-add");
      ("v2:int-mul", find2 "int-mul");
      ("v2:list-sort", find2 "list-sort") ]
  in
  let rep = EV.run_full ~rounds:2 ~max_size:36 targets in
  Printf.printf "  Evolve completed in %.2fs (saved=%d nodes, silicon3=%d, rules=%d, proofs=%d)\n%!"
    rep.elapsed_s rep.total_nodes_saved (List.length rep.silicon_discoveries)
    (List.length rep.discovered_rules) rep.total_proofs_verified;

  List.iter
    (fun (c : EV.compress_result) ->
      let cert_ok = check_opt_aot c in
      let tot_ok = check_total_aot c.opt_tree in
      check
        (Printf.sprintf "Compress %-22s %4d -> %4d (-%3d) cert_aot=%b total_aot=%b"
           c.target_name c.size_before c.size_after c.saved_nodes cert_ok tot_ok)
        (c.size_after <= c.size_before && c.prim_free && cert_ok && tot_ok))
    rep.compressions;
  check "Unoptimized combinator program strictly compressed by evolve"
    ((List.hd rep.compressions).saved_nodes > 0);

  (* 2. Alien Silicon 3.0 Discoveries + live AOT tree-kernel verification *)
  check (Printf.sprintf "Synthesized & proved all 7 Alien Silicon 3.0 circuits (%d/7)"
           (List.length rep.silicon_discoveries))
    (List.length rep.silicon_discoveries = 7);
  List.iter
    (fun (d : EV.silicon_discovery) ->
      let tot_ok = check_total_aot d.tree in
      let th0 = List.hd d.theorems in
      let aot_ok, aot_ms = check_kernel_aot th0.ctx th0.lhs th0.rhs th0.proof in
      let all_ref_ok =
        List.for_all
          (fun (th : TK.theorem) -> TK.check_proof th.ctx th.lhs th.rhs th.proof)
          d.theorems
      in
      check
        (Printf.sprintf "Silicon 3.0 %-18s size=%2d steps<=%2d s_free=%b proofs=%2d aot=%.1fms"
           d.spec_name d.size d.max_steps d.s_free (List.length d.theorems) aot_ms)
        (d.s_free && d.prim_free && tot_ok && all_ref_ok && aot_ok))
    rep.silicon_discoveries;

  (* 3. Autonomous Universal Rewrite-Rule Discovery + live AOT tree-kernel verification *)
  check (Printf.sprintf "Discovered & proved all 14 universal rewrite rules (%d/14)"
           (List.length rep.discovered_rules))
    (List.length rep.discovered_rules = 14);
  List.iter
    (fun (r : EV.discovered_rule) ->
      let ref_ok = TK.check_proof [] r.lhs r.rhs r.proof in
      let aot_ok, aot_ms = check_kernel_aot [] r.lhs r.rhs r.proof in
      check
        (Printf.sprintf "Rule %-24s saved=%2d expr_n  pf=%4dn  aot=%.1fms"
           r.rule_name r.expr_nodes_saved r.proof_nodes aot_ms)
        (r.expr_nodes_saved > 0 && ref_ok && aot_ok))
    rep.discovered_rules;

  (try Sys.remove cop_bin with _ -> ());
  (try Sys.remove tk_bin with _ -> ());
  (try Sys.remove tot_bin with _ -> ());
  Printf.printf "\n=== Summary: %d passed, %d failed ===\n%!" !pass_count !fail_count;
  if !fail_count > 0 then exit 1
