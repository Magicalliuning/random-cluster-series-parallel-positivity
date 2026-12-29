# `R1.H1.R1`: Triangle-Free Core Reduction (`random-cluster-connectivity-positive-correlation.R1.H1`)

Lean 4.33.1 + Mathlib reduction of `OMA.R_random_cluster_connectivity_positive_correlation_R1.H1` (where the `ab`-contracted quotient `H_ab` is triangle-free).

## What is proved
- Eliminates all edges between the four marked terminals `{a, b, c, d}`, proper-subset (`≤ 3`-arm) unmarked centers, unmarked leaves, unmarked degree-2 vertices on triangles, and disconnected/external components via strictly edge-deleting operations (preserving `H_ab` triangle-freeness) and calling `R1.RC05.Yb.Yi` whenever either quotient loses all non-triangle cycles.
- Splits the remaining reduced core into:
  - `H1`: `H_cd` is also triangle-free (doubly triangle-free core);
  - `H2`: `H_cd` contains a triangle (asymmetric core).

## Verification (Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`)
- **File SHA-256**: `7f0e29c1728f92a0f8b5f70365b291f8967231617eb140d7585c36ad2993b115`
- **`tools/lint.py`**: `"ok": true, "errors": []`
- **Primary strict build (`k3s-compute`)**: `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` + guard PASS, axioms `[propext, Classical.choice, Quot.sound]`.
- **Independent clean cross-machine replay (`DESKTOP-3AICI8F`)**: `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` + guard PASS (`1394.54s`, MaxRSS `8.00 GB`), axioms `[propext, Classical.choice, Quot.sound]`.
