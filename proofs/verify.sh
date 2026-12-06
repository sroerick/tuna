#!/usr/bin/env bash
# verify.sh — compile and check all Rocq proofs in proofs/ (zero axioms).
set -euo pipefail
cd "$(dirname "$0")"

coqc -Q . TunaProofs TreeCalc.v
coqc -Q . TunaProofs ParaTotal.v
coqc -Q . TunaProofs BracketEquiv.v
coqc -Q . TunaProofs CostEquiv.v
coqc -Q . TunaProofs ProofCheck.v

echo "=== Checking assumptions (must all be 'Closed under the global context') ==="
OUT=$(coqtop -Q . TunaProofs -q <<'EOF'
From TunaProofs Require Import TreeCalc ParaTotal BracketEquiv CostEquiv ProofCheck.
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
EOF
)
echo "$OUT"
COUNT=$(echo "$OUT" | grep -c "Closed under the global context" || true)
if [ "$COUNT" -ne 17 ]; then
  echo "FAIL: expected 17 axiom-free theorems, got $COUNT" >&2
  exit 1
fi
echo "OK: all 17 Rocq theorems verified axiom-free (Closed under the global context)."
