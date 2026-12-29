#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
HERE="$(cd "$(dirname "$0")" && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
mkdir -p "$TMP/out"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$TMP/out${LEAN_PATH:+:$LEAN_PATH}"
cp "$ROOT/four-arm"/*.lean "$TMP/"
cp "$ROOT/strong-core/HubStrongCore.lean" "$TMP/"
cp "$ROOT/ultra-core/HubUltraCore.lean" "$TMP/"
cp "$HERE/HubTwoSepPair.lean" "$HERE/HubTwoSepPairAudit.lean" "$TMP/"
cd "$TMP"
for f in Original HubCore HubData HubRadix HubLookup HubDecode HubReflect HubCertificate HubForms HubMinor HubMajor HubDual HubBackground HubIncident HubLaws HubPartition HubWire HubRows HubGraph HubMix HubFaces HubCopies HubAll HubExpand HubIsolate HubStarSum HubExtension HubCoreReduction; do
  lean -j1 -t0 -M10600 -R "$TMP" -o "$TMP/out/$f.olean" "$TMP/$f.lean"
done
for f in HubStrongCore HubUltraCore HubTwoSepPair HubTwoSepPairAudit; do
  lean -j1 -t0 -M10600 -DwarningAsError=true -R "$TMP" -o "$TMP/out/$f.olean" "$TMP/$f.lean"
done
