#!/usr/bin/env bash
# verify-tc.sh — Verify the entire native Tree-Calculus proof library (proofs/tc/*.tpf)
# directly inside Tuna's tree-kernel (zero Rocq!).
# Pass --aot to run every emitted binary-tree proof object inside stdlib/v2's
# embedded tree-kernel AOT binary (cached in ~/.cache/tuna/aot).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

MODE_FLAG=""
if [ "${1:-}" = "--aot" ]; then
  MODE_FLAG="--aot"
fi

BIN="$ROOT/_build/default/cli/bin/main.exe"
if [ ! -x "$BIN" ]; then
  dune build --root "$ROOT" cli/bin/main.exe
fi

exec "$BIN" prove "$ROOT"/proofs/tc/*.tpf $MODE_FLAG
