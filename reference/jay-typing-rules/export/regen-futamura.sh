#!/usr/bin/env bash
# Regenerate reference/jay-typing-rules/fut-trees from Jay's v3.0 development
# (fut_mix.v / fut_projections.v @ ddbab88b), via export/ExportFutamura.v.
#
# Provenance only, not part of the build: the committed fut-trees file is the
# artifact used by tests/futamura_tests.ml.  Needs rocq (poohstack 9.1.1) and
# Jay's development pre-built at $JAY_SRC (tree.vo and typing.vo suffice;
# `make -f Makefile tree.vo typing.vo` in that tree).
#
# ExportFutamura.v imports only tree + typing, so it compiles in ~10s even
# though the full paper_ontology chain is unbuilt.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
SRC=${JAY_SRC:-$HOME/.cache/claude-jay-trp}
COMMIT=$(cat "$HERE/../COMMIT" 2>/dev/null || echo ddbab88b57cd1a010188dafd5666fd8f710671c2)
if [ ! -f "$SRC/tree.vo" ] || [ ! -f "$SRC/typing.vo" ]; then
  echo "need $SRC/tree.vo and $SRC/typing.vo (make -f Makefile tree.vo typing.vo)" >&2
  exit 1
fi
WORK=$(mktemp -d "${TMPDIR:-/tmp}/jay-fut.XXXX")
trap 'rm -rf "$WORK"' EXIT
cp "$HERE/ExportFutamura.v" "$WORK"/
(cd "$WORK" && rocq compile -Q "$SRC" BigStep -Q . TunaTy ExportFutamura.v >/dev/null 2>&1) || {
  echo "rocq failed on ExportFutamura.v" >&2; exit 1; }
# fut_trees.out is  Eval vm_compute in  of  map (fun p => name ++ " " ++ tern).
python3 -I - "$WORK/fut_trees.out" "$HERE/../fut-trees" "$COMMIT" <<'PY'
import re, sys
src, dst, commit = sys.argv[1], sys.argv[2], sys.argv[3]
lines = []
for m in re.findall(r'"([^"]*)"', open(src).read()):
    name, tern = m.split(" ", 1)
    assert re.fullmatch(r"[012]+", tern), (name, tern[:40])
    lines.append(f"{name} {tern}")
with open(dst, "w") as f:
    f.write(f"# Jay, typing-rules-as-programs @ {commit}\n")
    f.write(f"# fut_mix.v / fut_projections.v, transcribed in export/ExportFutamura.v\n")
    f.write("# name ternary (0 leaf, 1 stem, 2 fork)\n")
    f.write("".join(l + "\n" for l in lines))
print(f"{len(lines)} trees -> {dst}")
PY
