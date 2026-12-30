# R1.H2.R1: Triangled-`Hab` Core Reduction for `random-cluster-connectivity-positive-correlation.R1.H2`

## Summary

Self-contained Lean 4.33.1 reduction of `OMA.R_random_cluster_connectivity_positive_correlation_R1.H2` (the triangled-`Hab` branch of the `0 < q < 1` random-cluster four-point connectivity positive correlation conjecture) into two sharper sub-hypotheses (`H1` and `H2`) by:

1. Eliminating all 6 terminal-terminal edges (`¬ G.Adj a b`, `¬ G.Adj a c`, `¬ G.Adj a d`, `¬ G.Adj b c`, `¬ G.Adj b d`, `¬ G.Adj c d`) via the embedded `HubCore` / `Eligible` four-arm machinery.
2. Eliminating every degree-1 unmarked vertex (`∀ v ∉ {a,b,c,d}, ∀ u, G.Adj v u → ∃ w ≠ u, G.Adj v w`).
3. Eliminating every non-4-arm isolated unmarked vertex (`∀ v ∉ {a,b,c,d}, active → (adjacent to all 4 terminals) ∨ (adjacent to another unmarked vertex)`).
4. Establishing terminal reachability (`G.Reachable a b`, `G.Reachable c d`, `G.Reachable a c`).
5. Splitting cleanly on whether `G` contains an unmarked triangle (`H1`: no triangle among unmarked vertices; `H2`: contains an unmarked triangle `u-v-w`).

## Verification

- **File SHA-256**: `dfde48099e4dde3c183de73fbdd739b66a46aaf8856976a01ecc4821c579154b`
- **Toolchain**: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)` + Mathlib
- **Static linter (`tools/lint.py`)**: `{"ok": true, "errors": []}`
- **Author build (VM-203 `k3s-compute`)**: strict compilation (`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`) + statement guard + `#print axioms` passed.
- **Clean independent cross-machine replay (`DESKTOP-3AICI8F`, full log in `laptop-replay.log`)**:
  - Finished `2026-12-30T00:29:18Z` (`R1H2R1_ELAPSED=3695.20s`, `MAXRSS=7373632KB` under high host concurrency).
  - Exact guard against upstream `R1.H2` passed with axioms `[propext, Classical.choice, Quot.sound]` only and zero `sorry`.
