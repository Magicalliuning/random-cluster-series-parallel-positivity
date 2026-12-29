#!/usr/bin/env bash
# Lean 4.33.1 and built Mathlib. The one large source is pinned by SHA-256.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if [[ -n ${R2_PARENT:-} ]]; then
  cp "$R2_PARENT" "$out/parent.txt"
else
  curl -fsSL 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/0d6b8b3a04986ddcd470e84d5a2814847bc513d3/reductions/random-cluster-connectivity-positive-correlation.R2.lean' -o "$out/parent.txt"
fi
cd "$out"
python3 - <<'PY'
import hashlib
from pathlib import Path
p = Path("parent.txt").read_bytes()
if hashlib.sha256(p).hexdigest() != "a904edebcb50471b0ecc860c1bb7d15d495c7de1d44d704441db202811bc69e7":
    raise ValueError("Unexpected R2 source")
s = p.decode()
prefix = "OMA.S_random_cluster_connectivity_positive_correlation"
s = s.replace("import OMAStatements.S_random_cluster_connectivity_positive_correlation", "import Original", 1)
s = s.replace("type_of% @" + prefix + ".main", prefix + ".Target")
Path("TopParent.lean").write_text(s)
PY
cp "$src/../Original.lean" "$src/SparseReduction.lean" "$src/SparseAudit.lean" .
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS=1
lean --version
for f in Original TopParent SparseReduction SparseAudit; do
  lean -j1 -t0 -M10240 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
