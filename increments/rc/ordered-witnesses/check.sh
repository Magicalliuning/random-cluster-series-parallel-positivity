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
    ../mirror/Rank.lean \
    ../mirror/MirrorCut.lean \
    ../mirror/MirrorState.lean \
    ../mirror/MirrorGraph.lean \
    ../finite-bridges/HubBridgeCut.lean \
    ../finite-bridges/HubBridgeState.lean \
    ../finite-bridges/HubBridgeGraph.lean \
    ../mirror/MirrorLaw.lean \
    ../mirror/MirrorReduction.lean \
    ../finite-bridges/HubBridgeLaw.lean \
    ../relative-balance/HubRatioLocal.lean \
    ../four-arm/HubBackground.lean \
    ../four-arm/HubCore.lean \
    ../four-arm/HubData.lean \
    ../four-arm/HubForms.lean \
    ../four-arm/HubIncident.lean \
    ../relative-balance/HubRatioMass.lean \
    ../relative-balance/HubRatioField.lean \
    ../relative-balance/HubRatioTop.lean \
    ../relative-balance/HubRatioReserve.lean \
    ../relative-balance/HubRatioBox.lean \
    ../relative-balance/HubRatioPins.lean \
    ../upper-growth/HubAdverse.lean \
    ../four-arm/HubLaws.lean \
    ../four-arm/HubPartition.lean \
    ../four-arm/HubWire.lean \
    ../four-arm/HubRows.lean \
    ../four-arm/HubMinor.lean \
    ../four-arm/HubMajor.lean \
    ../four-arm/HubLookup.lean \
    ../four-arm/HubRadix.lean \
    ../four-arm/HubDecode.lean \
    ../four-arm/HubReflect.lean \
    ../four-arm/HubCertificate.lean \
    ../four-arm/HubDual.lean \
    ../four-arm/HubGraph.lean \
    ../four-arm/HubMix.lean \
    ../four-arm/HubFaces.lean \
    ../three-terminal/HubTriplePay.lean \
    ../three-terminal/HubTripleForm.lean \
    ../three-terminal-margin/HubMargin.lean \
    ../four-arm/HubIsolate.lean \
    ../three-terminal/HubTripleMarginal.lean \
    ../eligible-barrier/HubBarrier.lean \
    ../three-terminal/HubTripleGlue.lean \
    ../four-arm/HubCopies.lean \
    ../four-arm/HubAll.lean \
    ../four-arm/HubExpand.lean \
    ../four-arm/HubStarSum.lean \
    ../four-arm/HubExtension.lean \
    ../four-arm/HubCoreReduction.lean \
    ../strong-core/HubStrongCore.lean \
    ../three-terminal/HubTripleGraph.lean \
    ../three-terminal-margin/HubMarginGraph.lean \
    ../dumbbell/HubDumbbellReflect.lean \
    ../dumbbell/HubDumbbellSpecs.lean \
    ../dumbbell/HubDumbbellAtomHoms.lean \
    ../dumbbell/HubDumbbellOrbitsA.lean \
    ../dumbbell/HubDumbbellOrbitsB.lean \
    ../dumbbell/HubDumbbellOrbits.lean \
    ../dumbbell/HubDumbbellCertsA0.lean \
    ../dumbbell/HubDumbbellCertsA1.lean \
    ../dumbbell/HubDumbbellCertsA.lean \
    ../dumbbell/HubDumbbellCertsB0.lean \
    ../dumbbell/HubDumbbellCertsB1a.lean \
    ../dumbbell/HubDumbbellCertsB1b.lean \
    ../dumbbell/HubDumbbellCertsB1.lean \
    ../dumbbell/HubDumbbellCertsB.lean \
    ../dumbbell/HubDumbbellCross.lean \
    ../ultra-core/HubUltraCore.lean \
    ../dumbbell/HubDumbbellExt.lean \
    ../contact-core/HubTripleCore.lean \
    ../contact-core/HubTripleSelect.lean \
    ../three-terminal-margin/HubAllowance.lean \
    ../three-terminal-margin/HubLossCore.lean \
    ../balanced-mirrors/HubMirrorContact.lean \
    ../upper-growth/HubAdverseGraph.lean \
    ../mirror/MirrorQuartic.lean \
    ../upper-growth/HubTemper.lean \
    ../upper-growth/HubAdversePair.lean \
    ../upper-growth/HubAdverseTest.lean; do compile "$f"; done
fi
for f in HubOrdered.lean HubOrderedJoin.lean HubOrderedMass.lean HubOrderedBound.lean HubOrderedGrowth.lean HubOrderedTest.lean HubOrderedAudit.lean; do compile "$f"; done
