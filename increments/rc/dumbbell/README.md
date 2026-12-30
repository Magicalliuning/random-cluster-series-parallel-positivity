# HubDumbbell: Unconditional 2-Vertex Unmarked Extension, Six-Vertex Correlation, and `UltraDumbbellCore` Reduction

## Summary

This increment proves the **2-vertex unmarked dumbbell extension theorem** (`RC.Hub.dumbbell_extension`) for the `0 < q < 1` random-cluster four-point connectivity correlation conjecture, and derives two unconditional consequences:

1. **`RC.Hub.six_vertex_correlation`**: For **every** finite simple graph `G` on `|V| ≤ 6` vertices, every `0 < q < 1`, every positive edge-weight function `z : Sym2 V → ℝ`, and every 4 distinct vertices `a, b, c, d`, the four-point connectivity positive correlation inequality `CorrelationInequality G q z a b c d` holds unconditionally.
2. **`RC.Hub.dumbbell_extension` & `RC.Hub.dumbbell_between`**: Attaching an arbitrary 2-vertex unmarked dumbbell (`u, v ∉ {a, b, c, d}` with edge `{u, v}` and arbitrary nonnegative arm weights to `{a, b, c, d}`) preserves nonnegative four-point covariance over any base graph `E` whose 4-terminal law is `Eligible`.
3. **`RC.Hub.ultra_dumbbell_core_witness` & `RC.Hub.ultra_dumbbell_core_iff`**: The full conjecture `Target` is equivalent to `UltraDumbbellCoreTarget`, restricting any minimal counterexample to **`|V| ≥ 7` vertices** with no unmarked degree-1 vertices, no unmarked 1-vertex or 2-vertex components (stars or dumbbells), no terminal-terminal edges, and no separating pairs.

## Proof Architecture (17 Lean 4.33.1 Modules)

- `HubDumbbellReflect.lean`, `HubDumbbellSpecs.lean`, `HubDumbbellAtomHoms.lean`: Exact symbolic `LawSpec` reflection layer, all 22 `Eligible` base atoms homogenized in `q = t / (1 + t)`, and `eval7` soundness.
- `HubDumbbellOrbitsA.lean`, `HubDumbbellOrbitsB.lean`, `HubDumbbellOrbits.lean`: Exact `D₄ × ℤ₂` orbit partition of all `3^8 = 6,561` arm-degree fibers into `549` canonical orbits.
- `HubDumbbellCertsA0.lean`, `HubDumbbellCertsA1.lean`, `HubDumbbellCertsA.lean`, `HubDumbbellCertsB0.lean`, `HubDumbbellCertsB1a.lean`, `HubDumbbellCertsB1b.lean`, `HubDumbbellCertsB1.lean`, `HubDumbbellCertsB.lean`: Exact kernel-checked conic certificates proving every one of the 549 canonical orbits lies in the nonnegative cone of the `D₄`-permuted `Eligible` atoms + monomials.
- `HubDumbbellCross.lean`: Symmetry closure to all 6,561 fibers and bilinear crossing inequality `dumbbell_crossing_nonneg`.
- `HubDumbbellExt.lean`: Graph-level lifting to `dumbbell_extension`, `dumbbell_between`, `six_vertex_correlation`, `ultra_dumbbell_core_witness`, and `ultra_dumbbell_core_iff`.
- `HubDumbbellAudit.lean`: Independent `#check` and `#print axioms` audit for all 9 headline theorems.

## Verification & Independent Cross-Machine Replay

- **Toolchain**: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)` + Mathlib, compiled with `-j1 -DwarningAsError=true`.
- **Author build (VM-203 `k3s-compute`)**: All 17 modules and `HubDumbbellAudit.lean` compiled cleanly with zero warnings, zero `sorry`, and standard axioms only.
- **Clean independent cross-machine replay (`DESKTOP-3AICI8F`, full log in `dumbbell-laptop-replay.log`)**:
  - Finished `2026-12-30T00:04:42Z` with `-M10240 -DwarningAsError=true`.
  - Every audited theorem (`extra_w05_w06`, `canonOrbit_nonneg`, `all_fiberCoeff_nonneg`, `dumbbell_crossing_nonneg`, `dumbbell_extension`, `dumbbell_between`, `six_vertex_correlation`, `ultra_dumbbell_core_witness`, `ultra_dumbbell_core_iff`) depends strictly on `[propext, Classical.choice, Quot.sound]`.
  - File hashes recorded in `SHA256SUMS.txt`.

## Scope Notice

This increment settles all graphs on `≤ 6` vertices and eliminates all 2-vertex unmarked dumbbell components in minimal counterexamples; the full general-graph conjecture on `|V| ≥ 7` vertices remains open.
