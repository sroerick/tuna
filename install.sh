#!/usr/bin/env sh
set -eu

REPO="${TUNA_REPO:-sroerick/tuna}"
VERSION="${TUNA_VERSION:-latest}"
INSTALL_DIR="${TUNA_HOME:-$HOME/.local/share/tuna}"
BIN_DIR="${TUNA_BIN_DIR:-$HOME/.local/bin}"
SKILL_DIR="${TUNA_SKILL_DIR:-$HOME/.agents/skills/tuna}"
INSTALL_SKILL="${TUNA_INSTALL_SKILL:-1}"
LOCAL_TARBALL=""

while [ "$#" -gt 0 ]; do
  case "$1" in
    --version) VERSION="$2"; shift 2 ;;
    --prefix|--dir) INSTALL_DIR="$2"; shift 2 ;;
    --bin-dir) BIN_DIR="$2"; shift 2 ;;
    --skill-dir) SKILL_DIR="$2"; shift 2 ;;
    --no-skill) INSTALL_SKILL=0; shift ;;
    --from-tarball) LOCAL_TARBALL="$2"; shift 2 ;;
    -h|--help)
      cat <<'EOF'
Install Tuna (Tree Calculus compiler & native x86-64 SDK).

Usage:
  curl -fsSL https://tuna.town/install.sh | sh
  sh install.sh [--version v0.3.0] [--dir ~/.local/share/tuna] [--bin-dir ~/.local/bin] [--no-skill] [--from-tarball PATH]

Notes:
  - Installs tuna & tcvm into ~/.local/bin and the SDK into ~/.local/share/tuna.
  - Also installs the Tuna coding-agent skill into ~/.agents/skills/tuna/SKILL.md (disable with --no-skill).
  - On macOS / Windows, run Tuna inside Docker (linux/amd64):
      docker run --rm -it --platform linux/amd64 -v "$PWD:/work" -w /work ghcr.io/sroerick/tuna:latest
EOF
      exit 0
      ;;
    *) echo "Unknown option: $1" >&2; exit 2 ;;
  esac
done

OS="$(uname -s)"
ARCH="$(uname -m)"
if [ "$OS" != "Linux" ] || [ "$ARCH" != "x86_64" ]; then
  echo "Error: Native Tuna binaries currently target Linux x86_64 (detected ${OS} ${ARCH})." >&2
  echo "" >&2
  echo "Run Tuna immediately on macOS (Rosetta) or Windows via Docker:" >&2
  echo "  docker run --rm -it --platform linux/amd64 -v \"\$PWD:/work\" -w /work ghcr.io/sroerick/tuna:latest" >&2
  echo "Or on Windows, install inside WSL2 (Ubuntu x86_64) using this same command." >&2
  exit 1
fi

# Validate INSTALL_DIR against unsafe targets before any destructive operations
CLEAN_INSTALL_DIR="${INSTALL_DIR%/}"
CLEAN_HOME="${HOME%/}"
case "$INSTALL_DIR" in
  ""|"/"|"$HOME"|"$HOME/")
    echo "Error: Refusing to install into unsafe directory '${INSTALL_DIR}'." >&2
    exit 1
    ;;
esac
if [ -z "$CLEAN_INSTALL_DIR" ] || [ "$CLEAN_INSTALL_DIR" = "/" ] || [ "$CLEAN_INSTALL_DIR" = "$CLEAN_HOME" ]; then
  echo "Error: Refusing to install into unsafe directory '${INSTALL_DIR}'." >&2
  exit 1
fi
INSTALL_DIR="$CLEAN_INSTALL_DIR"

TMP="$(mktemp -d "${TMPDIR:-/tmp}/tuna-install-XXXXXX")"
STAGE_DIR=""
trap 'rm -rf "$TMP" ${STAGE_DIR:+"$STAGE_DIR"}' EXIT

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
  echo "==> Downloading and verifying SHA-256 checksum..."
  if ! curl -fsSL "${BASE_URL}/${ASSET}.sha256" -o "$SUMFILE"; then
    echo "Error: Failed to download SHA-256 checksum (${BASE_URL}/${ASSET}.sha256); refusing unverified install." >&2
    exit 1
  fi
  (cd "$TMP" && sha256sum -c "${ASSET}.sha256")
fi

echo "==> Installing Tuna into ${INSTALL_DIR}..."
mkdir -p "$(dirname "$INSTALL_DIR")" "$BIN_DIR"
STAGE_DIR="$(mktemp -d "$(dirname "$INSTALL_DIR")/.tuna-install-new.XXXXXX")"
tar -xzf "$TARBALL" -C "$STAGE_DIR" --strip-components=1

BACKUP_DIR=""
if [ -e "$INSTALL_DIR" ]; then
  BACKUP_DIR="${INSTALL_DIR}.bak.$$"
  rm -rf "$BACKUP_DIR"
  mv "$INSTALL_DIR" "$BACKUP_DIR"
fi
if ! mv "$STAGE_DIR" "$INSTALL_DIR"; then
  if [ -n "$BACKUP_DIR" ] && [ -e "$BACKUP_DIR" ]; then
    mv "$BACKUP_DIR" "$INSTALL_DIR" || true
  fi
  echo "Error: Failed to swap new installation into ${INSTALL_DIR}." >&2
  exit 1
fi
STAGE_DIR=""
if [ -n "$BACKUP_DIR" ]; then
  rm -rf "$BACKUP_DIR"
fi

ln -sf "$INSTALL_DIR/bin/tuna" "$BIN_DIR/tuna"
ln -sf "$INSTALL_DIR/bin/tcvm" "$BIN_DIR/tcvm"

SKILL_INSTALLED=""
if [ "$INSTALL_SKILL" = "1" ] && [ -f "$INSTALL_DIR/skills/tuna/SKILL.md" ]; then
  mkdir -p "$SKILL_DIR"
  cp -f "$INSTALL_DIR/skills/tuna/SKILL.md" "$SKILL_DIR/SKILL.md"
  SKILL_INSTALLED="$SKILL_DIR/SKILL.md"
fi

echo ""
echo "Installed Tuna into ${INSTALL_DIR}"
echo "Symlinked:"
echo "  ${BIN_DIR}/tuna -> ${INSTALL_DIR}/bin/tuna"
echo "  ${BIN_DIR}/tcvm -> ${INSTALL_DIR}/bin/tcvm"
if [ -n "$SKILL_INSTALLED" ]; then
  echo "Agent skill installed:"
  echo "  ${SKILL_INSTALLED}"
fi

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
