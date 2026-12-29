#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
VERSION="${1:-$(git -C "$ROOT" describe --tags --exact-match 2>/dev/null || echo "v0.3.0")}"
OUT_DIR="${OUT_DIR:-$ROOT/dist}"
ARCH="linux-x86_64"
TAR_NAME="tuna-${VERSION}-${ARCH}.tar.gz"

STAGE="$(mktemp -d "${TMPDIR:-/tmp}/tuna-release-XXXXXX")"
trap 'rm -rf "$STAGE"' EXIT

PKG="$STAGE/tuna"
mkdir -p "$PKG/bin" "$PKG/seed" "$PKG/libraries" "$PKG/native" "$PKG/examples" "$PKG/packages"

echo "==> Verifying seed checksums and VM parity..."
(cd "$ROOT" && sha256sum -c SEED.sha256)
cmp "$ROOT/seed/tcvm" "$ROOT/bin/tcvm"

echo "==> Staging Tuna ${VERSION} (${ARCH})..."
for f in \
  LICENSE README.md TUNA_STYLE.md AGENTS.md SEED.sha256 \
  MEMORY_INTERFACE.md MEMORY_SPEC.md MEMORY_STRATEGY.md \
  bootstrap compiler.sh graph.sh order.sh \
  libraries.manifest native.manifest install.sh
do
  [[ -f "$ROOT/$f" ]] && cp -a "$ROOT/$f" "$PKG/$f"
done

for t in "$ROOT"/test "$ROOT"/test-*; do
  [[ -f "$t" ]] && cp -a "$t" "$PKG/$(basename "$t")"
done

install -m 0755 "$ROOT/bin/tcvm" "$PKG/bin/tcvm"
install -m 0755 "$ROOT/bin/tuna" "$PKG/bin/tuna"
cp -a "$ROOT/seed/." "$PKG/seed/"
cp -a "$ROOT/libraries/." "$PKG/libraries/"
cp -a "$ROOT/native/." "$PKG/native/"
cp -a "$ROOT/examples/." "$PKG/examples/"
[[ -d "$ROOT/skills" ]] && cp -a "$ROOT/skills" "$PKG/skills"

# Include all packages referenced by native.manifest, libraries.manifest, and compiler.sh
# (plus tracked packages in git) so WIP untracked packages don't accidentally leak into releases.
if git -C "$ROOT" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
  git -C "$ROOT" ls-files packages/ | while IFS= read -r rel; do
    mkdir -p "$PKG/$(dirname "$rel")"
    cp -a "$ROOT/$rel" "$PKG/$rel"
  done
else
  cp -a "$ROOT/packages/." "$PKG/packages/"
fi

# Normalize permissions and strip any cache directories that may have been copied
rm -rf "$PKG/bin/.cache" "$PKG/.tuna-build"
chmod -R go-w "$STAGE"

mkdir -p "$OUT_DIR"
OUT_TAR="$OUT_DIR/$TAR_NAME"
tar --owner=0 --group=0 --numeric-owner -C "$STAGE" -czf "$OUT_TAR" tuna
(cd "$OUT_DIR" && sha256sum "$TAR_NAME" > "${TAR_NAME}.sha256")

echo "==> Built release artifact:"
ls -lh "$OUT_TAR" "${OUT_TAR}.sha256"
cat "${OUT_TAR}.sha256"
