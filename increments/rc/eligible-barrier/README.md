# Exact 4-Terminal Parallel Gluing & Sharp `Eligible` Barrier (`HubBarrier`)

Formal Lean 4.33.1 + Mathlib verification of two structural results for the 15-state 4-terminal random-cluster background formalism (`RC.Hub`):

1. **Exact 4-terminal parallel gluing identity (`RC.Hub.masses_disjoint_union_eq_glue4`)**:
   For any finite graph split into two edge-disjoint subgraphs `E₁, E₂` whose active vertices intersect only inside an injective 4-terminal set `a : Fin 4 → V`,
   $$q^{|V|} \cdot \operatorname{masses}(E_1 \cup E_2, z, q, a)(k) = \operatorname{glue}_4(q, \operatorname{masses}(E_1, z, q, a), \operatorname{masses}(E_2, z, q, a))(k)$$
   for all `k < 15`.

2. **Sharp barrier for `Eligible` (`RC.Hub.eligible_not_closed_under_glue4`)**:
   At `q = 1/2`, the explicit nonnegative integer 15-vector
   `z1Barrier = [243, 59, 47, 0, 144, 47, 0, 1, 0, 59, 59, 12, 1, 144, 185]`
   and its `sw23` reflection `z2Barrier = permute sw23 z1Barrier` both satisfy `RC.Hub.Eligible (1/2)` (`z1Barrier_eligible`, `z2Barrier_eligible`), yet their 4-terminal parallel gluing has strictly negative covariance:
   `(w00 (1/2) (glue4 (1/2) z1Barrier z2Barrier)).cov = -1418551051 / 4 < 0` (`glue4_barrier_cov`).
   Consequently, the 1-vertex-star-closure predicate `Eligible q` alone cannot prove general 4-terminal parallel gluing (and hence cannot close 4-separated / 3-vertex unmarked components without strictly stronger background invariants).

## Verification & Independent Cross-Machine Replay

- **File SHA-256 (`HubBarrier.lean`)**: `f1135c683c3358f1af1de8f5799fa2a8529bf7de31d54954f167ec786f9ba094`
- **Lean toolchain**: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)` with `-DwarningAsError=true`
- **Author build (`k3s-compute`)**: PASSED (`76.15s`, MaxRSS `2.70 GiB`)
- **Independent clean cross-machine replay (`DESKTOP-3AICI8F`)**: PASSED (`1246.80s`, MaxRSS `2.69 GiB`, see `hub-barrier-laptop-replay.log`)
- **Axiom audit (`HubBarrierAudit.lean`)**: All 5 exported theorems depend ONLY on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero custom axioms).

## Honest Scope Statement

This increment proves an exact graph-level 4-terminal gluing identity and a formal negative barrier theorem showing that `Eligible q` is not closed under `glue4`. It does **not** resolve the full `0 < q < 1` random-cluster four-point correlation conjecture.
