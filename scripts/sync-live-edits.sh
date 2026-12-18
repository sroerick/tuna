#!/usr/bin/env sh
# Export Midden-backed Live Edits from a running Tuna instance into the git repo.
#
# Usage:
#   TUNA_TOKEN=<bearer_token> sh tuna/scripts/sync-live-edits.sh <base_url> [repo_root]
#
# Example:
#   TUNA_TOKEN=... sh tuna/scripts/sync-live-edits.sh https://tomatothrower.com
set -eu

if [ "$#" -lt 1 ]; then
  echo "usage: TUNA_TOKEN=<token> sh $0 <base_url> [repo_root]" >&2
  exit 2
fi

BASE_URL=$(printf '%s' "$1" | sed 's|/*$||')
REPO_ROOT="${2:-$(git rev-parse --show-toplevel 2>/dev/null || pwd)}"
TOKEN="${TUNA_TOKEN:-}"

if [ -z "$TOKEN" ]; then
  echo "error: TUNA_TOKEN must be set to an authenticated bearer token" >&2
  exit 1
fi

TMP_JSON=$(mktemp)
trap 'rm -f "$TMP_JSON"' EXIT

curl -fsS -H "Authorization: Bearer $TOKEN" "$BASE_URL/api/live-edits/export" -o "$TMP_JSON"

python3 - "$TMP_JSON" "$REPO_ROOT" <<'PY'
import json
import os
import re
import sys

json_path, repo_root = sys.argv[1], os.path.realpath(sys.argv[2])
with open(json_path, "r", encoding="utf-8") as f:
    data = json.load(f)

edits = data.get("edits", [])
overrides_dir = os.path.join(repo_root, "tuna", "live-overrides")
os.makedirs(overrides_dir, exist_ok=True)
manifest_out = os.path.join(overrides_dir, "manifest.json")
with open(manifest_out, "w", encoding="utf-8") as mf:
    json.dump(data, mf, indent=2)
    mf.write("\n")

written = [manifest_out]
for ed in edits:
    slug = ed.get("slug", "")
    kind = ed.get("kind", "")
    target_path = (ed.get("target_path") or "").strip()
    content = ed.get("content", "")
    if not re.match(r"^[a-z0-9][a-z0-9._-]{0,79}$", slug):
        print(f"skip invalid slug: {slug!r}", file=sys.stderr)
        continue
    if kind == "patch" and target_path:
        if target_path.startswith("/") or "\\" in target_path or ".." in target_path.split("/"):
            print(f"skip unsafe target_path for {slug}: {target_path!r}", file=sys.stderr)
            continue
        dest = os.path.realpath(os.path.join(repo_root, target_path))
        if not (dest == repo_root or dest.startswith(repo_root + os.sep)):
            print(f"skip escaping target_path for {slug}: {target_path!r}", file=sys.stderr)
            continue
    else:
        ext = "css" if kind == "css" else ("js" if kind == "js" else "txt")
        dest = os.path.join(overrides_dir, f"{slug}.{ext}")
    os.makedirs(os.path.dirname(dest), exist_ok=True)
    with open(dest, "w", encoding="utf-8") as out:
        out.write(content)
    written.append(dest)
    print(f"synced {slug} ({kind} v{ed.get('version')}, enabled={ed.get('enabled')}) -> {os.path.relpath(dest, repo_root)}")

print(f"total files synced: {len(written)}")
PY

if git -C "$REPO_ROOT" rev-parse --git-dir >/dev/null 2>&1; then
  git -C "$REPO_ROOT" status --short
fi
