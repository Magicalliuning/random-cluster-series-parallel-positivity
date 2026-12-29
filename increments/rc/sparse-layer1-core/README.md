# Sparse Layer-1 Forest-Pair Core Reduction (`R2.H1.R1.H1.R2`)

Formal Lean 4.33.1 reduction of `random-cluster-connectivity-positive-correlation.R2.H1.R1.H1` (the layer-1 forest-pair positivity branch $|E| + 5 = 2n$ with submodular sparsity $|P| + 2 + 2\operatorname{CC}(P) \le 2n$ for $|P| \ge 2$).

## Summary

Using deficit-invariant strong induction (`2 * CC I ≤ K.card + 2 * CC (I ∪ K) + 3`) together with:
1. Active connected-component restriction (`CC H = 1`, `8 ≤ n`),
2. Elimination of loops, bridges, 1-separators, query-preserving 2-separators, and unmarked degree-2 vertices while preserving the deficit bound,
3. Full elimination of unmarked degree-3 vertices adjacent to at least one terminal from each pair `{a, b}` and `{c, d}` via a self-contained matroidal `SwitchStar` inequality (`star_bound`),
4. Tight-moment (`tight_moment`), 7-edge (`seven_edge_moment`), and triple-excess (`triple_forest`) base cases,

this reduction splits `R2.H1.R1.H1` cleanly into two stronger connected, `SwitchStar`-free subproblems:
- **`H1`**: `H` admits a non-trivial query-splitting 2-separator (`∃ P ⊂ H, 2 ≤ |P| ∧ 2 ≤ |H \ P| ∧ CC(P) + CC(H \ P) + 1 = n + 1`).
- **`H2`**: `H` is 3-connected (`∀ P ⊂ H, 2 ≤ |P| → 2 ≤ |H \ P| → CC(P) + CC(H \ P) + 1 < n + 1`).

## Verification

- **Lean / Mathlib**: `Lean 4.33.1` (`commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`.
- **SHA-256 (`R2H1R1H1R2.lean`)**: `a691d88730ebbbdb20e08c467e824be6cba6c534c58c8068321684c6f23fe659`.
- **Axioms**: `[propext, Classical.choice, Quot.sound]` only (zero `sorry`).
- **Author build (`k3s-compute`)**: `16.93s`, MaxRSS `2.46 GiB`.
- **Clean independent replay (`DESKTOP-3AICI8F`)**: `321.94s`, MaxRSS `2.53 GiB`.
