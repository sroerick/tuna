#!/usr/bin/env bash
# verify.sh — compile and check all Rocq proofs in proofs/ (zero axioms).
set -euo pipefail
cd "$(dirname "$0")"

coqc -Q . TunaProofs TreeCalc.v
coqc -Q . TunaProofs ParaTotal.v
coqc -Q . TunaProofs BracketEquiv.v

echo "=== Checking assumptions (must all be 'Closed under the global context') ==="
OUT=$(coqtop -Q . TunaProofs -q <<'EOF'
From TunaProofs Require Import TreeCalc ParaTotal BracketEquiv.
Print Assumptions Eval_det.
Print Assumptions para_run_total.
Print Assumptions eq_para_total_and_correct.
Print Assumptions omega_diverges.
Print Assumptions bracket_self_implies_host.
Print Assumptions bracket_self_eq_host.
Print Assumptions stage1_eq_stage2.
EOF
)
echo "$OUT"
COUNT=$(echo "$OUT" | grep -c "Closed under the global context" || true)
if [ "$COUNT" -ne 7 ]; then
  echo "FAIL: expected 7 axiom-free theorems, got $COUNT" >&2
  exit 1
fi
echo "OK: all 7 Rocq theorems verified axiom-free (Closed under the global context)."
