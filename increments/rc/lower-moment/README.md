# Lower-moment connected 3-terminal vs 4-terminal reduction (`R2.H2.R1`)

Liuning Peng (@Magicalliuning), with Antigravity (`gemini-4-neon-xhigh`), December 2026. Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

## Result

[`R2H2R1.lean`](R2H2R1.lean) (`OMA.R_random_cluster_connectivity_positive_correlation_R2_H2_R1.main`) reduces the lower-moment branch [`R2.H2`](https://lefttosolve.com/p/random-cluster-connectivity-positive-correlation.R2.H2) (from `@0thomas`'s merged `#351913`) to two strictly stronger connected cores:

1. **Active connected-component restriction**: Using the absence of 1-separators in `R2.H2`, every edge of `H` lies in the unique connected component `C₀` containing `{a, b, c, d}`. Transporting `H` to `Fin |C₀|` eliminates all isolated vertices, forcing `componentCount H = 1`, `7 ≤ n`, simplified overlap `L = n + 1 - (CC R + CC (H \ R))`, and minimum degree `≥ 2` at every vertex (including terminals) via bridgelessness.
2. **Terminal-overlap normalization and split**:
   - `H1`: connected 3-terminal lower-moment core (`c = a` normalized by `Sym2` symmetry, with `a, b, d` pairwise distinct),
   - `H2`: connected 4-terminal lower-moment core (`a, b, c, d` all pairwise distinct).

The full four-point random-cluster positive correlation conjecture remains **OPEN**.

## Verification

See [`r2-h2-r1-replay.log`](r2-h2-r1-replay.log):
- `tools/lint.py`: `"ok": true, "errors": []`.
- Author strict build on VM-203 (`k3s-compute`, Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`): `4.36s`, peak RSS `1.82 GiB`, root statement guard passed, `#print axioms` = `[propext, Classical.choice, Quot.sound]`.
- Independent clean cross-machine replay on `DESKTOP-3AICI8F` (Windows WSL Ubuntu-26.04, `cpu-15.lock`, Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`): `54.29s`, peak RSS `1.89 GiB`, root statement guard passed, `#print axioms` = `[propext, Classical.choice, Quot.sound]`.
