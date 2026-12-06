#!/usr/bin/env bash
# fed-pull.sh - pull one value from a peer tuna instance (M12 FED1 value
# exchange, borg/federation.borg) and verify the rehash contract: the
# peer trusts nothing but the hash, so the payload must rehash to the
# address it was fetched under.
#
#   usage: fed-pull.sh <base-url> <bearer-token> <hash>
#
# kind tree carries the canonical ternary text (a program hash resolves
# as its own ternary); kind bytes carries base64.  Exits 0 iff the
# payload rehashes to <hash> (lowercased); a 404 or any mismatch is a
# nonzero exit, never an absorbed error.
set -e
base=$1
token=$2
hash=$(printf %s "$3" | tr 'A-F' 'a-f')
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
if ! curl -sf -m 30 -X GET "$base/api/fed/value/$hash" \
     -H "Authorization: Bearer $token" -o "$tmp" ; then
  echo "fed-pull: peer $base has no value $hash (or unreachable)" >&2
  exit 1
fi
python3 - "$tmp" "$hash" <<'PY'
import base64, hashlib, json, sys

def tpack_trits(s):
    if not s:
        raise ValueError("empty tree ternary")
    slots = 1
    acc = 0
    cnt = 0
    out = bytearray()
    for i, ch in enumerate(s):
        if slots == 0:
            raise ValueError(f"trailing characters after tree at offset {i}")
        if ch == "0":
            slots -= 1
            t = 0
        elif ch == "1":
            t = 1
        elif ch == "2":
            slots += 1
            t = 2
        else:
            raise ValueError(f"unexpected character {ch!r} at offset {i}")
        acc = acc * 3 + t
        cnt += 1
        if cnt == 5:
            out.append(acc)
            acc = 0
            cnt = 0
    if slots != 0:
        raise ValueError("incomplete tree ternary")
    if cnt > 0:
        while cnt < 5:
            acc *= 3
            cnt += 1
        out.append(acc)
    return bytes(out)

try:
    v = json.load(open(sys.argv[1]))
except Exception as e:
    print(f"fed-pull: unparseable response: {e}", file=sys.stderr)
    sys.exit(1)

want = sys.argv[2]
kind = v.get("kind")
payload = v.get("payload")
if not isinstance(kind, str) or not isinstance(payload, str):
    print("fed-pull: response missing kind or payload", file=sys.stderr)
    sys.exit(1)

try:
    if kind == "tree":
        raw = tpack_trits(payload)
    elif kind == "bytes":
        raw = base64.b64decode(payload, validate=True)
    else:
        print(f"fed-pull: unknown kind {kind}", file=sys.stderr)
        sys.exit(1)
except Exception as e:
    print(f"fed-pull: invalid {kind} payload: {e}", file=sys.stderr)
    sys.exit(1)

got = hashlib.sha256(raw).hexdigest()
if got == want:
    print(f"fed-pull: verified kind={kind} len={len(raw)} hash={want}")
else:
    print(f"fed-pull: REHASH MISMATCH got={got} want={want}", file=sys.stderr)
    sys.exit(1)
PY
