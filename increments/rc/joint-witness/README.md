# Simultaneous graph, coefficient and stationary reductions

Liuning Peng [@Magicalliuning](https://github.com/Magicalliuning), December 2026. OpenAI Codex (GPT-6) assisted research, Lean formalization and verification. Apache-2.0.

## The equivalence

[RC.Hub.Joint.original_iff](HubJointWitness.lean) reduces the exact [four-point conjecture](https://arxiv.org/html/2610.00549v1#S6) to one class of tests with all the following requirements at once.

1. Start from a finite graph with four distinct marks, no direct mark edges, all marks incident to unmarked vertices, and all active unmarked components touching all four marks.
2. Take two copies of this graph. Join the two copies of the third mark, and the two copies of the fourth mark, by two new edges. The queries are the first pair in each half. On the resulting graph the unmarked interior has only one active connected component and retains four contacts.
3. The resulting graph admits a **negative integer prefix** on at least one pair of disjoint edge sets, the common and single-use edges of a two-copy colouring. This check depends only on the graph and its marked vertices.
4. Test only interior choices of $q$ and positive activities where the [damped joint polynomial](../joint-stationarity) has zero first derivative and nonnegative second derivative in every log-odds direction.

Here is the reverse implication. From a negative input, first delete the inessential pieces and direct edges. The finite-link mirror with new edge activity $q$ is still negative. Apply the joint variational reduction on this fixed graph. Extract the [negative prefix](../prefix-witness) from the resulting instance, using a relabeling to finite ordinals. This gives a negative instance of the restricted test. In the forward direction all the restricted instances have the original form and satisfy the original hypotheses.

The graph is symmetric by construction. The optimization may change the cluster weight and all activities, so equal weights in the two halves or equal marginal masses are **not** required at the final point. A negative prefix alone does not certify a counterexample. The sign on this restricted class remains open.

## Dependencies and reproduction

The argument combines [balanced mirrors](../balanced-mirrors), [pruning](../support-pruning), [integer prefixes](../prefix-witness) and [joint stationarity](../joint-stationarity). See [the dependency snapshot](https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/a20949edc95d08575592ed74852114681a55e0a2/increments/rc). Earlier contributors include @0thomas for [R2](https://github.com/lefttosolve2/open-math-agents/blob/6b7e216c9d265b6ce3ea7f5725f55e6253f9546e/reductions/random-cluster-connectivity-positive-correlation.R2.lean), @TheBeems for [R4](https://github.com/lefttosolve2/open-math-agents/blob/767287990183dc706f8ccaf97b60740256564099/reductions/random-cluster-connectivity-positive-correlation.R4.lean) and [Lijia Liu](https://zenodo.org/records/25419275) for the split-root and two-port arguments. [Original.lean](../four-arm/Original.lean) uses the Left to Solve statement proposed by @rpinho and formalized by @rongou after @ajghergich, with the original target as a proposition.

In a built Lean 4.33.1 Mathlib environment run `lake env bash /path/to/joint-witness/check.sh`. This verifies the manifest and compiles all local dependencies. With them on LEAN_PATH, `--reuse` compiles the increment in a fresh output directory, as in the recorded author check. [checks.txt](checks.txt) records the declarations and audit. The reported axioms are contained in `propext`, `Classical.choice`, `Quot.sound`.
