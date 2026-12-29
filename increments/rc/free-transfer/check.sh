#!/usr/bin/env bash
# Run from a built Lean 4.33.1 Mathlib checkout via lake env bash /path/to/check.sh.
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for f in Original Rank MirrorCut MirrorState MirrorGraph MirrorLaw MirrorReduction MirrorQuartic MirrorTower MirrorCriterion Gibbs Envelope Dual Graph FreeTransfer Repair Two Fiber Reserve Cube Packing Mass FreeMass FreeAudit; do
  case "$f" in
    Mirror*) dir="$base/mirror";;
    Free*) dir="$base/free-transfer";;
    *) dir="$base/entropy";;
  esac
  lean -j1 -t0 -M6144 -DwarningAsError=true -R "$dir" -o "$out/$f.olean" "$dir/$f.lean"
done
