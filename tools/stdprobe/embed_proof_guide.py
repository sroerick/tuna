#!/usr/bin/env python3
"""Embed docs/tree-calculus-proofs-from-rocq.md as a compiled OCaml string."""
import sys

def main():
    path = sys.argv[1]
    with open(path, "r", encoding="utf-8") as f:
        text = f.read()
    # Use a unique OCaml quoted-string delimiter that never appears in markdown.
    delim = "proof_guide_md"
    assert f"|{delim}}}" not in text, "delimiter collision"
    sys.stdout.write("(* Generated from docs/tree-calculus-proofs-from-rocq.md *)\n")
    sys.stdout.write(f"let markdown : string = {{{delim}|{text}|{delim}}}\n")

if __name__ == "__main__":
    main()
