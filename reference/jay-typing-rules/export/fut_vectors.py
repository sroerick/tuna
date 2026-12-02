#!/usr/bin/env python3
"""Turn Rocq's printed list of "<name> <ternary>" strings into two files:

  fut-trees    one line per tree: "<name> <ternary>"
  fut-vectors  one line per vector: "<label> <program> <args,...>|<expected>"

The ternaries come from export/ExportFutamura.v (Eval vm_compute in programs
-> fut_trees.out).  Ids are 16 hex chars of sha256 of the ternary, exactly as
convert.py does for the vendored trees file.

Usage: fut-vectors.py OUTDIR fut_trees.out
"""
import hashlib, re, sys

out, src = sys.argv[1], sys.argv[2]
raw = open(src).read()

trees, order = {}, []
for line in re.findall(r'"([^"]*)"', raw):
    name, tern = line.split(" ", 1)
    assert re.fullmatch(r"[012]+", tern), (name, tern[:40])
    if name not in trees:
        trees[name] = tern
        order.append(name)

def tid(t):
    return hashlib.sha256(t.encode()).hexdigest()[:16]

with open(f"{out}/fut-trees", "w") as f:
    for n in order:
        f.write(f"{n} {trees[n]}\n")

# name -> id, for programs we also want as argument ids
ids = {n: tid(t) for n, t in trees.items()}

# Vectors: label | program-tree | arg-trees | expected-tree.
# Expected values are Jay's own stated results (fut_mix.v, fut_projections.v)
# or the projection equation's left/right side identity; see the .v comments.
V = [
    # fut_mix.v examples: mix does the waiting/redex work up front.
    ("mix_redex", "mix", "ex_redex", "ex_redex_out"),
    ("mix_wait", "mix", "ex_wait", "ex_wait_out"),
    # fut_projections.v: the interpreter computes the source, both inputs.
    ("interp_source_tru", "interp_source", "tru", "fls"),
    ("interp_source_fls", "interp_source", "fls", "fls"),
    ("interp_source2_tru", "interp_source2", "tru", "tru"),
    ("interp_source2_fls", "interp_source2", "fls", "tru"),
    # the second Futamura projection, by evaluation:
    #   compiler @ source_s ==> target_s           (compiler_source_s)
    #   target_s @ tru ==> tru, @ fls ==> fls      (target_s_tru/fls)
    ("target_s_tru", "target_s", "tru", "tru"),
    ("target_s_fls", "target_s", "fls", "fls"),
    # and target_s is concrete and has the shape Jay states
    ("target_s_shape", "target_s", "-", "target_s_shape"),
    # the third projection: cogen @ interp ==> compiler        (cogen_interp)
    ("cogen_interp", "cogen", "interp", "compiler"),
]

needed = set()
for _, p, a, w in V:
    needed.add(p); needed.add(w)
    if a != "-":
        needed.update(a.split(","))

# Programs whose normal form the test computes live (they are *applications*,
# and two of them would need Rocq's runp/vm_compute to normalise here).
programs = ["interp_source", "interp_source2", "target_s"]

extra = ["interp_source", "interp_source2", "target_s"]

with open(f"{out}/fut-vectors", "w") as f:
    for label, p, a, w in V:
        args = "-" if a == "-" else ",".join(ids[x] for x in a.split(","))
        f.write(f"{label} {ids[p]} {args} {ids[w]}\n")

missing = sorted(n for n in needed if n not in trees)
print(f"{len(trees)} trees, {len(V)} vectors; missing: {missing}")
