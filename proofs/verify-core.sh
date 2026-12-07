#!/usr/bin/env bash
# verify-core.sh — Minimal 3-file Rocq trust anchor for native Tree-Calculus proofs.
# Compiles ONLY TreeCalc.v, ParaTotal.v, and KernelSound.v
# (instead of all 20 historical .v files) and verifies `kernel_sound` axiom-free.
# All combinator, circuit, E-Graph, AOT, and induction theorems live natively in
# Tree Calculus under proofs/tc/*.tpf (checked by proofs/verify-tc.sh).
set -euo pipefail
cd "$(dirname "$0")"

t0=$(date +%s%3N)
coqc -Q . TunaProofs TreeCalc.v
coqc -Q . TunaProofs ParaTotal.v
coqc -Q . TunaProofs KernelSound.v

OUT=$(coqtop -Q . TunaProofs -q <<'EOF'
From TunaProofs Require Import TreeCalc ParaTotal KernelSound.
Print Assumptions Eval_det.
Print Assumptions para_run_total.
Print Assumptions kernel_sound.
Print Assumptions kernel_proves_K_universal.
Print Assumptions kernel_proves_B_universal.
Print Assumptions kernel_proves_id_universal.
EOF
)
echo "$OUT"
COUNT=$(echo "$OUT" | grep -c "Closed under the global context" || true)
if [ "$COUNT" -ne 6 ]; then
  echo "FAIL: expected 6 core trust-anchor theorems axiom-free, got $COUNT" >&2
  exit 1
fi
t1=$(date +%s%3N)
echo "OK: minimal 3-file Rocq trust anchor verified axiom-free in $((t1 - t0))ms."
