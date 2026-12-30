# A four-contact core for random-cluster connections

Liuning Peng [@Magicalliuning](https://github.com/Magicalliuning), with OpenAI Codex (GPT-6) assisting with research, Lean formalization and verification. December 2026. Apache-2.0.

**Prior work.** The underlying sign-preserving attachment theorem was already proved in Lean by [@0thomas in R2](https://github.com/lefttosolve2/open-math-agents/blob/6b7e216c9d265b6ce3ea7f5725f55e6253f9546e/reductions/random-cluster-connectivity-positive-correlation.R2.lean#L6622-L6702). [Liuning Peng's 12 December note](https://gist.github.com/Magicalliuning/c77dc85412d5c822276663fd6b92236f) discusses the simultaneous deletion principle for strengthened margins. The present formalization gives an idempotent subgraph operation, its fixed-activity witness theorem and the combination with the ultra-dumbbell restrictions.

## What can be deleted

Fix a finite simple graph with four distinct marks, positive edge activities and $0<q<1$. Ignore the marks while finding the components of the remaining induced graph. For each such component, count the distinct marks adjacent to its vertices in the original graph. Delete every edge incident to a component that touches **fewer than four marks**. Leave the vertices in place as isolates and keep all edges between marks.

[HubTripleSelect.lean](HubTripleSelect.lean) proves that this operation is idempotent. Any negative instance remains negative on exactly this subgraph, with unchanged $q$, retained activities and marks. Conversely, nonnegative covariance on the reduced graph suffices for the input and every intermediate edge set between them. No sign implication from a nonnegative input to an arbitrary subgraph is needed.

The Lean predicate `Piece` describes any set of unmarked vertices closed under unmarked neighbours, including unions of components. A piece is avoidable if some mark has no neighbour in it. `FourContact` says that every avoidable piece has no incident edge. [fixed_witness](HubTripleSelect.lean) uses only this local criterion and the [arbitrary three-terminal attachment theorem](../three-terminal/HubTripleGraph.lean).

## Equivalence

[HubTripleCore.lean](HubTripleCore.lean) combines the new deletion rule with the previous [dumbbell core](../dumbbell/HubDumbbellExt.lean). The theorem `RC.Hub.Triple.original_iff` is an equivalence between the [original conjecture](https://arxiv.org/html/2610.00549v1#S6) and its restriction to graphs satisfying both core predicates, with at least seven vertices.

The combined descent uses strictly fewer edges each time a piece is removed. It preserves $q$ and the ambient vertex type. Other steps of the previous core argument can change the marks and activities. The reverse direction uses the inclusion of the restricted class in the original one. The conjecture for the remaining cores is open here.

## Verification

The [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/597b54b044a3ce0be34fb7a8b2670a4e74845080/statements/random-cluster-connectivity-positive-correlation.lean) was proposed by @rpinho and formalized by @rongou following @ajghergich. [Original.lean](../four-arm/Original.lean) retains its exact proposition without assuming it. Earlier dependencies by Liuning Peng used Codex and Antigravity assistance, drawing on [Lijia Liu's reports](https://zenodo.org/records/25419275) and @0thomas's R2. See the [pinned dependency tree](https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/6ca8b83d736980969e422d66f45b0e6599143d50/increments/rc).

From a built Mathlib checkout for Lean 4.33.1 run `lake env bash /path/to/contact-core/check.sh`. The default verifies the hashes and compiles the entire local dependency chain. The author check rebuilt the new modules in an empty output directory against precompiled dependencies. Use `--reuse` with these dependencies on LEAN_PATH for this variant. [checks.txt](checks.txt) records the types and axiom checks, with only `propext`, `Classical.choice`, `Quot.sound`. No platform acceptance is implied.
