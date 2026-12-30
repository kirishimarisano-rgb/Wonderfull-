#!/usr/bin/env bash
# One-click reproducible Colab Pro L4 bootstrap for Lean 4 Proof Compression Engine (MVP).
# Target: google-deepmind/formal-papers-2026 @ f9d1bd914e884d4f49573abc7aa3f2ba82fec413 (arxiv/2610.35990)
set -euo pipefail

WORK_ROOT="${WORK_ROOT:-/content/compressor}"
REPO_DIR="${REPO_DIR:-/content/fp2026}"
UPSTREAM_URL="https://github.com/google-deepmind/formal-papers-2026.git"
UPSTREAM_SHA="f9d1bd914e884d4f49573abc7aa3f2ba82fec413"
PAPER_SUBDIR="arxiv/2610.35990"
PAPERLIB_URL="https://github.com/google-deepmind/formal-papers.git"
PAPERLIB_REV="73c76b4ba5589d4214cc55baeacc7d3984d29c86"

t_start=$(date +%s)
echo "=== [1/6] Hardware & GPU Check ==="
nvidia-smi --query-gpu=name,memory.total,driver_version --format=csv,noheader || true
nproc
free -h

echo "=== [2/6] Install elan (Lean 4 toolchain manager) ==="
export PATH="$HOME/.elan/bin:$PATH"
if ! command -v elan >/dev/null 2>&1; then
  curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"
elan --version

echo "=== [3/6] Sparse Checkout Upstream Paper + 4s Sparse PaperLib Pre-Seed ==="
if [ ! -d "$REPO_DIR/$PAPER_SUBDIR" ]; then
  rm -rf "$REPO_DIR"
  git clone --filter=blob:none --sparse --no-checkout "$UPSTREAM_URL" "$REPO_DIR"
  cd "$REPO_DIR"
  git fetch --filter=blob:none origin "$UPSTREAM_SHA"
  git sparse-checkout set "$PAPER_SUBDIR"
  git checkout --detach "$UPSTREAM_SHA"
fi

PAPER_DIR="$REPO_DIR/$PAPER_SUBDIR"
cd "$PAPER_DIR"

# Pre-seed PaperLib with sparse `scripts`-only checkout (avoids fetching 171,605 unused files!)
if [ ! -d ".lake/packages/PaperLib/scripts" ]; then
  rm -rf .lake/packages/PaperLib
  mkdir -p .lake/packages
  git clone --filter=blob:none --sparse --no-checkout "$PAPERLIB_URL" .lake/packages/PaperLib
  cd .lake/packages/PaperLib
  git fetch --filter=blob:none origin "$PAPERLIB_REV"
  git sparse-checkout set scripts
  git checkout --detach "$PAPERLIB_REV"
  cd "$PAPER_DIR"
fi

echo "=== [4/6] Fetch Mathlib Prebuilt Cache & Baseline Build ==="
lake exe cache get --skip-tauceti --skip-formal-papers
lake build
lake exe axioms --root Papers

echo "=== [5/6] Compile Native Lean 4.36.0 Persistent Snapshot Verifier ==="
lake env lean -R "$WORK_ROOT/src" -c /tmp/lean_proof_worker.c "$WORK_ROOT/src/LeanProofWorker.lean"
lake env leanc -O2 -o "$WORK_ROOT/lean_proof_worker" /tmp/lean_proof_worker.c -lleanshared
ls -lh "$WORK_ROOT/lean_proof_worker"

echo "=== [6/6] Install vLLM for L4 GPU Batch Inference ==="
python3 -c "import vllm; print('vLLM already installed:', vllm.__version__)" 2>/dev/null || {
  pip install -q --upgrade pip
  pip install -q vllm transformers accelerate
}
python3 -c "import torch, vllm; print('PyTorch:', torch.__version__, 'CUDA:', torch.cuda.is_available(), 'GPU:', torch.cuda.get_device_name(0), 'vLLM:', vllm.__version__)"

t_end=$(date +%s)
echo "=== Bootstrap Complete in $((t_end - t_start))s ==="
