#!/usr/bin/env bash
set -euo pipefail

LEAN_BIN="${LEAN_BIN:-$(command -v lean || true)}"
if [ -z "$LEAN_BIN" ] && [ -x "$HOME/.local/lean4-4.36.0/lean-4.36.0-darwin_aarch64/bin/lean" ]; then
  LEAN_BIN="$HOME/.local/lean4-4.36.0/lean-4.36.0-darwin_aarch64/bin/lean"
fi

if [ -z "$LEAN_BIN" ] || [ ! -x "$LEAN_BIN" ]; then
  echo "Error: Lean 4 compiler not found. Install Lean 4.36.0 (e.g. via elan) or set LEAN_BIN." >&2
  exit 1
fi

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
"$LEAN_BIN" --version
"$LEAN_BIN" "$SCRIPT_DIR/BusinessGravityField.lean"
echo "Verification succeeded cleanly (exit 0)."
