#!/usr/bin/env sh
set -eu

REPO="${TUNA_REPO:-sroerick/tuna}"
VERSION="${TUNA_VERSION:-latest}"
INSTALL_DIR="${TUNA_HOME:-$HOME/.local/share/tuna}"
BIN_DIR="${TUNA_BIN_DIR:-$HOME/.local/bin}"
LOCAL_TARBALL=""

while [ "$#" -gt 0 ]; do
  case "$1" in
    --version) VERSION="$2"; shift 2 ;;
    --prefix|--dir) INSTALL_DIR="$2"; shift 2 ;;
    --bin-dir) BIN_DIR="$2"; shift 2 ;;
    --from-tarball) LOCAL_TARBALL="$2"; shift 2 ;;
    -h|--help)
      cat <<'EOF'
Install Tuna (Tree Calculus compiler & native x86-64 SDK).

Usage:
  curl -fsSL https://raw.githubusercontent.com/sroerick/tuna/main/install.sh | sh
  sh install.sh [--version v0.3.0] [--dir ~/.local/share/tuna] [--bin-dir ~/.local/bin] [--from-tarball PATH]
EOF
      exit 0
      ;;
    *) echo "Unknown option: $1" >&2; exit 2 ;;
  esac
done

OS="$(uname -s)"
ARCH="$(uname -m)"
if [ "$OS" != "Linux" ] || [ "$ARCH" != "x86_64" ]; then
  echo "Error: Tuna currently targets Linux x86_64 (detected ${OS} ${ARCH})." >&2
  echo "Tip: On macOS/Windows, run inside a Linux x86_64 container (e.g. docker run --platform linux/amd64 ...)." >&2
  exit 1
fi

TMP="$(mktemp -d "${TMPDIR:-/tmp}/tuna-install-XXXXXX")"
trap 'rm -rf "$TMP"' EXIT

if [ -n "$LOCAL_TARBALL" ]; then
  TARBALL="$LOCAL_TARBALL"
else
  if [ "$VERSION" = "latest" ]; then
    VERSION="$(curl -fsSL "https://api.github.com/repos/${REPO}/releases/latest" \
      | sed -n 's/.*"tag_name":[[:space:]]*"\([^"]*\)".*/\1/p' | head -n 1)"
    if [ -z "$VERSION" ]; then
      echo "Error: Could not resolve latest release tag from GitHub (${REPO})." >&2
      echo "Pass --version <tag> explicitly or check https://github.com/${REPO}/releases." >&2
      exit 1
    fi
  fi
  ASSET="tuna-${VERSION}-linux-x86_64.tar.gz"
  BASE_URL="https://github.com/${REPO}/releases/download/${VERSION}"
  TARBALL="$TMP/$ASSET"
  SUMFILE="$TMP/${ASSET}.sha256"

  echo "==> Downloading ${ASSET} from ${REPO} (${VERSION})..."
  curl -fsSL "${BASE_URL}/${ASSET}" -o "$TARBALL"
  if curl -fsSL "${BASE_URL}/${ASSET}.sha256" -o "$SUMFILE" 2>/dev/null; then
    echo "==> Verifying SHA-256 checksum..."
    (cd "$TMP" && sha256sum -c "${ASSET}.sha256")
  fi
fi

echo "==> Installing Tuna into ${INSTALL_DIR}..."
rm -rf "${INSTALL_DIR}.new"
mkdir -p "${INSTALL_DIR}.new" "$(dirname "$INSTALL_DIR")" "$BIN_DIR"
tar -xzf "$TARBALL" -C "${INSTALL_DIR}.new" --strip-components=1
rm -rf "$INSTALL_DIR"
mv "${INSTALL_DIR}.new" "$INSTALL_DIR"

ln -sf "$INSTALL_DIR/bin/tuna" "$BIN_DIR/tuna"
ln -sf "$INSTALL_DIR/bin/tcvm" "$BIN_DIR/tcvm"

echo ""
echo "Installed Tuna into ${INSTALL_DIR}"
echo "Symlinked:"
echo "  ${BIN_DIR}/tuna -> ${INSTALL_DIR}/bin/tuna"
echo "  ${BIN_DIR}/tcvm -> ${INSTALL_DIR}/bin/tcvm"

case ":${PATH}:" in
  *":${BIN_DIR}:"*) ;;
  *)
    echo ""
    echo "Add ${BIN_DIR} to your PATH:"
    echo "  export PATH=\"${BIN_DIR}:\$PATH\""
    ;;
esac

echo ""
echo "Try it out:"
echo "  tuna build \"${INSTALL_DIR}/examples/hello.tuna\" ./hello && ./hello world"
echo "  tuna prove \"${INSTALL_DIR}/examples/core_laws.tpf\""
