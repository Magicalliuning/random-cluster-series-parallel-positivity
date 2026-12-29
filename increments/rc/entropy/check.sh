#!/usr/bin/env bash
# Invoke from a Lean 4.33.1 Mathlib environment, e.g. lake env bash /path/to/check.sh
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for f in Original Rank Gibbs Envelope Dual Graph Repair Two Fiber Reserve Cube Packing Mass Barrier Loss Pivotal Audit; do
  lean -j1 -t0 -M6144 -DwarningAsError=true -R "$src" -o "$out/$f.olean" "$src/$f.lean"
done
