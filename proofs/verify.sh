#!/usr/bin/env bash
# verify.sh — compile and check all Rocq proofs in proofs/ (zero axioms).
set -euo pipefail
cd "$(dirname "$0")"

coqc -Q . TunaProofs TreeCalc.v
coqc -Q . TunaProofs ParaTotal.v
coqc -Q . TunaProofs BracketEquiv.v
coqc -Q . TunaProofs CostEquiv.v

echo "=== Checking assumptions (must all be 'Closed under the global context') ==="
OUT=$(coqtop -Q . TunaProofs -q <<'EOF'
From TunaProofs Require Import TreeCalc ParaTotal BracketEquiv CostEquiv.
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
EOF
)
echo "$OUT"
COUNT=$(echo "$OUT" | grep -c "Closed under the global context" || true)
if [ "$COUNT" -ne 12 ]; then
  echo "FAIL: expected 12 axiom-free theorems, got $COUNT" >&2
  exit 1
fi
echo "OK: all 12 Rocq theorems verified axiom-free (Closed under the global context)."
