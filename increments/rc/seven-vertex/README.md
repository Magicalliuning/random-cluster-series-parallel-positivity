# Seven-vertex random-cluster connection inequality in Lean

Liuning Peng [@Magicalliuning](https://github.com/Magicalliuning), December 2026. This AI-assisted project uses an initial graded-count and finite-verifier development with Antigravity, continued and completed with OpenAI Codex (GPT-6), including the legality and coverage proofs, graph transfer, and pruning results. Apache-2.0.

## Scope and prior work

[seven_vertex_correlation](HubSevenVertex.lean) proves the [original four-point inequality](https://arxiv.org/html/2610.00549v1#S6) on **every finite simple graph with at most seven vertices**, for all $0<q<1$, all positive edge activities and all four distinct marks. The input need not be connected and may have edges between marks.

**Lijia Liu already proved the order-seven case on paper**, as a consequence of a stronger three-neighbour theorem. See Theorem A in the first report at [Zenodo 25419275](https://zenodo.org/records/25419275). This is an alternative formal proof. We do not claim priority for the mathematical size bound and do not prove the entire three-neighbour theorem here. The unrestricted conjecture remains open in this work.

## Proof

* The [graded expansion](../graded-quotient/HubSevenBase.lean) groups two configurations by their common edges, their single-use edges and the sum of their component counts. It retains the full vertex set. The new proof uses signed integer sums on complementary colourings after the common edges are contracted.
* [C_list_allowed_nonneg](HubSevenLists.lean) uses strong induction and exact identities for loops, parallel edges, unmarked vertices of small degree and disconnected tests. [Allowed](HubSevenReduce.lean) states precisely which edge lists are admitted. In particular the order-seven list is simple and has no edges between marks. At order six the four terminals must be distinct and no nonloop edge joining two of them may be repeated. Orders at most five allow arbitrary lists.
* [HubSevenKernel.lean](HubSevenKernel.lean) contains the two finite verifiers. [HubSevenArithmetic.lean](HubSevenArithmetic.lean), [HubSevenLeaf.lean](HubSevenLeaf.lean), [HubSevenDfs3.lean](HubSevenDfs3.lean) and [HubSevenDfs4.lean](HubSevenDfs4.lean) prove the updates, pruning, component labels and extraction of the signed counts from packed integer lanes. Fixing the first colour leaves at most 14 free binary choices.
* The checked lists have 59 representatives for the five-vertex three-terminal family, 835 for six vertices with four terminals, and 265 for seven vertices with the terminal edges removed. The scans cover every mask passing the stated degree, reachability and canonicality filters. [HubSevenIndex.lean](HubSevenIndex.lean) and the three canonical-mask proofs connect the scans to the integer sign. These are kernel computations with proved soundness. No sampled activities enter the proof.
* [HubSevenVertex.lean](HubSevenVertex.lean) treats the doubled edges and returns to the original partition sums. It uses the [earlier six-vertex and core results](../dumbbell) to remove terminal edges before the seven-vertex calculation.

## Larger inputs

[HubSevenLift.lean](HubSevenLift.lean) applies this bound after [contact deletion](../contact-core) and [pruning](../support-pruning) on graphs of arbitrary order. In particular, count the vertices in unmarked components that touch all four marks and have at least three vertices. A total of at most three suffices. A total of four also suffices when one mark has at most one neighbour among those vertices. The other components are unrestricted subject to this counting rule. Arbitrary edges between marks are allowed.

The fixed-budget equivalence retains the given $q$ and upper bounds on numbers of vertices and edges. Its residual graphs have at least eight vertices, satisfy the prior ultra-dumbbell restrictions and the four-contact property, and have every unmarked vertex on an internal two-edge path. The descent may change activities and marks. This leaves a genuine open sign problem.

## Reproduction

The [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/767287990183dc706f8ccaf97b60740256564099/statements/random-cluster-connectivity-positive-correlation.lean) was proposed by @rpinho and formalized by @rongou following @ajghergich. [@0thomas's R2](https://github.com/lefttosolve2/open-math-agents/blob/6b7e216c9d265b6ce3ea7f5725f55e6253f9546e/reductions/random-cluster-connectivity-positive-correlation.R2.lean) contains earlier two-copy colouring, contraction, three-terminal attachment and low-rank arguments. See the [pinned prior source tree](https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/c3997c14330330cd4187237a52514ce00635ad19/increments/rc) for the local dependencies, including [Original.lean](../four-arm/Original.lean) without an assumed solution.

From a built matching Mathlib environment for Lean 4.33.1 run `lake env bash /path/to/seven-vertex/check.sh`. The script verifies the SHA-256 manifest and builds the full local chain in an empty output directory. With the exact earlier dependencies on LEAN_PATH the `--reuse` option rebuilds just this directory. The recorded author checks compiled the listed new modules in successive fresh output directories and reused already verified imports. [checks.txt](checks.txt) collates the successful module checks for these exact source hashes, including [the graph audit](HubSevenAudit.lean) and [the pruning audit](HubLiftAudit.lean). Reported axioms are contained in `propext`, `Classical.choice`, `Quot.sound`. No platform acceptance is implied.
