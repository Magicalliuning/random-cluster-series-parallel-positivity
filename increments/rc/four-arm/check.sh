#!/usr/bin/env bash
# Invoke from a Lean 4.33.1 Mathlib environment, e.g. lake env bash /path/to/check.sh
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for f in Original HubCore HubData HubRadix HubLookup HubDecode HubReflect HubCertificate HubForms HubMinor HubMajor HubDual HubBackground HubIncident HubLaws HubPartition HubWire HubRows HubGraph HubMix HubFaces HubCopies HubAll HubExpand HubIsolate HubStarSum HubExtension HubCoreReduction HubAudit; do
  lean -j1 -t0 -M6144 -DwarningAsError=true -R "$src" -o "$out/$f.olean" "$src/$f.lean"
done
