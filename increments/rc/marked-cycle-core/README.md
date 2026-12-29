# Marked-Cycle Core Reduction (`R2.H1.R1.H1.R1.H2.R1`)

Lean 4.33.1 + Mathlib reduction of `OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H1_R1.H2` (`random-cluster-connectivity-positive-correlation.R2.H1.R1.H1.R1.H2`).

## Main Structural Reductions Proved
- Eliminates all isolated vertices (`CC H = 1`, `H.card + 5 = 2 * n`, `8 ≤ n`), reducing the minimal marked-cycle graph to a connected bridgeless core where every vertex has degree `≥ 2`.
- Simplifies `T` to genuine spanning trees `A.card + 1 = n ∧ CC A = 1 ∧ F (K \ A)`.
- Proves guaranteed existence of an internal degree-3 vertex `v ∉ terminals` via exact handshaking (`∑ deg = 2 * |H| = 4n - 10`).
- Splits cleanly by terminal overlap into:
  - `H1`: connected 3-terminal marked-cycle core (`c = a`, adjacent marked non-edges `s(a, b), s(a, d)`),
  - `H2`: connected 4-terminal marked-cycle core (pairwise distinct `a, b, c, d`, disjoint marked non-edges `s(a, b), s(c, d)`).

## Independent Cross-Machine Verification (Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`)
- File SHA-256: `072e5a520849c024984fa41ee44e62fa09f2816297c700eb3ea29967a7dc0eed`
- Upstream `tools/lint.py`: `"ok": true, "errors": []`
- Machine 1 (`k3s-compute`, strict `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` + statement guard): PASS (`5.72s`, MaxRSS `1.88 GiB`)
- Machine 2 (`DESKTOP-3AICI8F`, independent clean replay + statement guard): PASS (`91.58s`, MaxRSS `1.91 GiB`)
- Axiom audit (`#print axioms`): `[propext, Classical.choice, Quot.sound]` only (zero `sorry`, zero custom axioms).
