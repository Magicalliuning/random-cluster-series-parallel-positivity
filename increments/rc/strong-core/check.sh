#!/usr/bin/env bash
# Lean 4.33.1 and built Mathlib (source env.sh or use matching Lean/Mathlib environment).
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
hub="$src/../four-arm"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS=1
lean --version
for f in Original HubCore HubData HubRadix HubLookup HubDecode HubReflect HubCertificate HubForms HubMinor HubMajor HubDual HubBackground HubIncident HubLaws HubPartition HubWire HubRows HubGraph HubMix HubFaces HubCopies HubAll HubExpand HubIsolate HubStarSum HubExtension HubCoreReduction; do
  lean -j1 -t0 -M10600 -R "$hub" -o "$out/$f.olean" "$hub/$f.lean"
done
lean -j1 -t0 -M10600 -DwarningAsError=true -R "$src" -o "$out/HubStrongCore.olean" "$src/HubStrongCore.lean"
lean -j1 -t0 -M10600 -DwarningAsError=true -R "$src" -o "$out/HubStrongAudit.olean" "$src/HubStrongAudit.lean"
