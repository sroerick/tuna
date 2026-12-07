#!/usr/bin/env bash
# verify.sh — compile and check all Rocq proofs in proofs/ (zero axioms).
set -euo pipefail
cd "$(dirname "$0")"

coqc -Q . TunaProofs TreeCalc.v
coqc -Q . TunaProofs ParaTotal.v
coqc -Q . TunaProofs BracketEquiv.v
coqc -Q . TunaProofs CostEquiv.v
coqc -Q . TunaProofs ProofCheck.v
coqc -Q . TunaProofs LevinOptimal.v
coqc -Q . TunaProofs Superopt.v
coqc -Q . TunaProofs Complexity.v
coqc -Q . TunaProofs ExtractEval.v
coqc -Q . TunaProofs Arbor.v
coqc -Q . TunaProofs TypedTotal.v
coqc -Q . TunaProofs Intensional.v
coqc -Q . TunaProofs DemandSharing.v
coqc -Q . TunaProofs EGraphSound.v
coqc -Q . TunaProofs BracketCompile.v
coqc -Q . TunaProofs StepBounds.v
coqc -Q . TunaProofs IntensionalAnalysis.v
coqc -Q . TunaProofs SecurityAndGas.v
coqc -Q . TunaProofs AlienSilicon2.v
coqc -Q . TunaProofs KernelSound.v

echo "=== Checking assumptions (must all be 'Closed under the global context') ==="
OUT=$(coqtop -Q . TunaProofs -q <<'EOF'
From TunaProofs Require Import TreeCalc ParaTotal BracketEquiv CostEquiv ProofCheck LevinOptimal Superopt Complexity ExtractEval Arbor TypedTotal Intensional DemandSharing EGraphSound BracketCompile StepBounds IntensionalAnalysis SecurityAndGas AlienSilicon2 KernelSound.
Print Assumptions Eval_det.
Print Assumptions para_run_total.
Print Assumptions eq_para_total_and_correct.
Print Assumptions omega_diverges.
Print Assumptions bracket_self_implies_host.
Print Assumptions bracket_self_eq_host.
Print Assumptions stage1_eq_stage2.
Print Assumptions EvalCost_det.
Print Assumptions EvalCost_iff_Eval.
Print Assumptions canon_bin_inj.
Print Assumptions cost_static_total_and_exact.
Print Assumptions cost_eval_exact.
Print Assumptions check_proof_sound.
Print Assumptions check_proof_complete.
Print Assumptions proof_checker_total_and_exact.
Print Assumptions proof_checker_sound.
Print Assumptions proof_checker_complete.
Print Assumptions eval_fuel_iff_EvalCost.
Print Assumptions eval_fuel_omega_none.
Print Assumptions trees_of_size_complete.
Print Assumptions trees_of_size_card_bound.
Print Assumptions levin_search_optimal.
Print Assumptions superopt_id_1step.
Print Assumptions superopt_and_fastest.
Print Assumptions superopt_and_smallest.
Print Assumptions superopt_or_fastest.
Print Assumptions superopt_or_smallest.
Print Assumptions superopt_second_exact.
Print Assumptions superopt_nat_pred_exact.
Print Assumptions superopt_swap_exact.
Print Assumptions superopt_xor_fastest.
Print Assumptions superopt_xor_smallest.
Print Assumptions superopt_nand_exact.
Print Assumptions superopt_nor_exact.
Print Assumptions superopt_iff_exact.
Print Assumptions superopt_mux_8nodes_2steps.
Print Assumptions superopt_if_alien.
Print Assumptions superopt_maj_3steps.
Print Assumptions superopt_xor3_exact.
Print Assumptions superopt_borrow3_3steps.
Print Assumptions superopt_cmp_bits_exact.
Print Assumptions superopt_full_adder_exact.
Print Assumptions superopt_full_sub_exact.
Print Assumptions superopt_defer_sound.
Print Assumptions superopt_auto_thunk_sound.
Print Assumptions time_hierarchy_diagonal.
Print Assumptions no_s_size_bound.
Print Assumptions no_s_step_bound.
Print Assumptions no_s_cannot_dup.
Print Assumptions superopt_bools_no_s.
Print Assumptions eval_apps_fuel_iff_EvalCost_apps.
Print Assumptions eval_steps_iff_EvalCost_apps.
Print Assumptions eval_steps_det.
Print Assumptions arbor_step_det.
Print Assumptions arbor_steps_iff_EvalCost.
Print Assumptions arbor_steps_det.
Print Assumptions arbor_run_iff_EvalCost.
Print Assumptions arbor_omega_never_halts.
Print Assumptions ho_loop_no_syntax_forbidden.
Print Assumptions ho_loop_diverges.
Print Assumptions typed_valid_spec_sound.
Print Assumptions opt_step_ext_equiv.
Print Assumptions opt_step_size_le.
Print Assumptions opt_tree_size_le.
Print Assumptions opt_tree_strict_shrink_ex.
Print Assumptions reverse_compose_correct.
Print Assumptions reverse_compose_involutive.
Print Assumptions extract_const_correct.
Print Assumptions v1_sound.
Print Assumptions v1_agrees_with_v0.
Print Assumptions v1_garden_sound.
Print Assumptions v1_no_false_loop.
Print Assumptions v1_complete_from_v0.
Print Assumptions egraph_rule7_triage_leaf.
Print Assumptions egraph_rule8_B_right_id.
Print Assumptions egraph_rule9_K_cancel_total.
Print Assumptions egraph_rule10_SK_total.
Print Assumptions egraph_rule11_B_assoc.
Print Assumptions safe_cong_ext_equiv.
Print Assumptions check_opt_cert_sound.
Print Assumptions star_abs_eliminates.
Print Assumptions star_abs_preserves_free.
Print Assumptions star_abs_sound.
Print Assumptions compile_lams_closes.
Print Assumptions bound_id_22000_exact.
Print Assumptions bound_id_21100_exact.
Print Assumptions bound_compose.
Print Assumptions bound_triage.
Print Assumptions static_bound_sound.
Print Assumptions bound_stdlib_combinators.
Print Assumptions para_linear_step_bound.
Print Assumptions is_prim_free_sound.
Print Assumptions is_pure_tk_eval_no_s.
Print Assumptions is_pure_tk_bounds.
Print Assumptions is_pure_tk_examples.
Print Assumptions exact_const_steps_sound.
Print Assumptions exact_const_steps_implies_uniform_bound.
Print Assumptions exact_const_steps_examples.
Print Assumptions specialize_step_sound.
Print Assumptions specialize_curried_equiv.
Print Assumptions certify_ni_sound.
Print Assumptions certify_ni_implies_timing_ni.
Print Assumptions certify_timing_ni_sound.
Print Assumptions ni_safe_fn_certified.
Print Assumptions const_time_secret_separation.
Print Assumptions timing_leak_refuted.
Print Assumptions linear_para_gas_cert.
Print Assumptions silicon2_bool_xnor_exact.
Print Assumptions silicon2_bool_implies_exact.
Print Assumptions silicon2_bool_lt_exact.
Print Assumptions silicon2_bool_gt_exact.
Print Assumptions silicon2_is_stem_leaf_universal.
Print Assumptions silicon2_is_k_form_universal.
Print Assumptions silicon2_all_pure_tk.
Print Assumptions kernel_sound.
Print Assumptions kernel_proves_K_universal.
Print Assumptions kernel_proves_B_universal.
Print Assumptions kernel_proves_id_universal.
EOF
)
echo "$OUT"
COUNT=$(echo "$OUT" | grep -c "Closed under the global context" || true)
if [ "$COUNT" -ne 118 ]; then
  echo "FAIL: expected 118 axiom-free theorems, got $COUNT" >&2
  exit 1
fi
echo "OK: all 118 Rocq theorems verified axiom-free (Closed under the global context)."
