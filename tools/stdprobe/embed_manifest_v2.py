#!/usr/bin/env python3
"""stdlib/v2/manifest -> OCaml module (stdlib/lib/std_manifest_v2.ml via dune).
Usage: embed_manifest_v2.py <manifest>
"""
import sys

out = [
    "(* GENERATED from stdlib/v2/manifest by tools/stdprobe/embed_manifest_v2.py",
    "   via a dune rule - do not edit. *)",
    "",
    "type entry = {",
    "  name : string;",
    "  size : int;",
    "  hash : string;",
    "  tier : string;",
    "  total : bool;",
    "  prim_free : bool;",
    "  pure_tk : bool;",
    "  timing_ni : bool;",
    "  proof_hash : string;",
    "}",
    "",
    "let entries : entry list = [",
]
for line in open(sys.argv[1]):
    line = line.strip()
    if not line:
        continue
    name, size, h, tier, tot, pf, ptk, tni, pfh = line.split()
    out.append(
        '  { name = "%s"; size = %s; hash = "%s"; tier = "%s"; total = %s; prim_free = %s; pure_tk = %s; timing_ni = %s; proof_hash = "%s" };'
        % (name, size, h, tier, tot, pf, ptk, tni, pfh)
    )
out.append("]")
print("\n".join(out))
