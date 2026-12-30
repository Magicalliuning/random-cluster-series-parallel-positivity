#!/usr/bin/env bash
# Run under a built Lean 4.33.1 Mathlib environment using lake env.
# With no arguments, all direct and transitive local imports are rebuilt.
# --reuse uses prebuilt external imports on LEAN_PATH for an incremental check.
set -euo pipefail
cd "$(dirname "$0")"
case "$#" in
  0) reuse=0 ;;
  1) test "$1" = --reuse; reuse=1 ;;
  *) exit 2 ;;
esac
if command -v sha256sum >/dev/null; then
  sha256sum -c SHA256SUMS
else
  shasum -a 256 -c SHA256SUMS
fi
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}" LEAN_NUM_THREADS=1
lean --version | grep 'version 4.33.1'
compile () {
  local src="$1"
  local base="${src##*/}"
  echo "Checking $base"
  lean -j1 -t0 -s65536 -M10240 -DmaxRecDepth=16384 -DwarningAsError=true \
    -R "$(dirname "$src")" -o "$build/${base%.lean}.olean" "$src"
}
if [ "$reuse" = 0 ]; then
  for f in \
    ../four-arm/Original.lean \
    ../four-arm/HubBackground.lean \
    ../four-arm/HubCore.lean \
    ../four-arm/HubData.lean \
    ../four-arm/HubForms.lean \
    ../four-arm/HubIncident.lean; do compile "$f"; done
fi
for f in HubRatioLocal.lean HubRatioMass.lean HubRatioField.lean HubRatioTop.lean HubRatioReserve.lean HubRatioBox.lean HubRatioPins.lean HubRatioCriterion.lean HubRatioAudit.lean; do compile "$f"; done
