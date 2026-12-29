#!/usr/bin/env bash
set -euo pipefail
# Requires prebuilt HubCore..HubAll oleans on LEAN_PATH (from increments/rc/hub)
# and Lean 4.33.1 + Mathlib.
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
OUT="${1:-$SCRIPT_DIR/out}"
mkdir -p "$OUT"
export LEAN_NUM_THREADS=1
lean -j1 -DwarningAsError=true -R "$SCRIPT_DIR" -o "$OUT/HubBarrier.olean" "$SCRIPT_DIR/HubBarrier.lean"
LEAN_PATH="$OUT:${LEAN_PATH:-}" lean -j1 -DwarningAsError=true -R "$SCRIPT_DIR" "$SCRIPT_DIR/HubBarrierAudit.lean"
