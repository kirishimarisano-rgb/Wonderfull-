#!/usr/bin/env bash
# Independent end-to-end verification script for compressed proofs of arxiv/2610.35990.
# Checks: clean upstream checkout -> patch application -> byte-identical declaration headers ->
# zero sorry/admit/native_decide -> full `lake build` (warningAsError=true) ->
# `lake exe axioms --root Papers` -> `lake exe module-system` -> `lake exe runLinter` -> `#print axioms`.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROJECT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
PAPER_DIR="${1:-}"
FINAL_JSON="${2:-$PROJECT_DIR/results/final_compressed.json}"

if [ -z "$PAPER_DIR" ] || [ ! -d "$PAPER_DIR" ]; then
  echo "Usage: $0 <path-to-clean-arxiv-2610.35990-dir> [final_compressed.json]"
  exit 1
fi

export PATH="$HOME/.elan/bin:$PATH"
OUT_AUDIT="${3:-$PROJECT_DIR/results/independent_audit.json}"
PATCH_DIR="$PROJECT_DIR/patches"
COMPRESSED_DIR="$PROJECT_DIR/compressed"

python3 -u "$PROJECT_DIR/src/apply_and_verify.py" \
  --paper-dir "$PAPER_DIR" \
  --final-json "$FINAL_JSON" \
  --patch-dir "$PATCH_DIR" \
  --compressed-dir "$COMPRESSED_DIR" \
  --audit-json "$OUT_AUDIT"
