#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_PATH:?Set LEAN_PATH to include Mathlib + compiled S/R2/R2.H1.R1 oleans}"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
mkdir -p "$TMP/src/OMAReductions" "$TMP/out/OMAReductions"
cp "$(dirname "$0")/R2H1R1H1R2.lean" \
  "$TMP/src/OMAReductions/R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R2.lean"
export LEAN_PATH="$TMP/out:$LEAN_PATH"
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -R "$TMP/src" \
  -o "$TMP/out/OMAReductions/R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R2.olean" \
  "$TMP/src/OMAReductions/R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R2.lean"
cat > "$TMP/guard.lean" <<'LEAN'
import OMAReductions.R_random_cluster_connectivity_positive_correlation_R2_H1_R1
import OMAReductions.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R2

example :
    _root_.OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R2.H1 →
    _root_.OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R2.H2 →
    _root_.OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1.H1 :=
  _root_.OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R2.main

#print axioms _root_.OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R2.main
LEAN
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$TMP/guard.lean"
