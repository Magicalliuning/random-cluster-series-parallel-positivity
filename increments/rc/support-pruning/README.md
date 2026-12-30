# Vertex and edge budgets after pruning random-cluster instances

Liuning Peng [@Magicalliuning](https://github.com/Magicalliuning), assisted by OpenAI Codex (GPT-6) in research, formalization and verification. December 2026. Apache-2.0.

## A test independent of the original graph order

Fix $0<q<1$ and positive edge activities. Start with a finite simple graph and four distinct marks.

1. In the graph induced by the unmarked vertices, keep vertices on a two-edge path of three distinct vertices, allowing either endpoint or the middle vertex. These are precisely the vertices of the unmarked components of order at least three. Restore all four marks and take the induced graph on this vertex set.
2. Remove the edges directly joining two marks.
3. Take any number $r\ge0$ of rounds of deleting edges incident to vertices with fewer than two distinct neighbours. Let $N$ count the vertices with at least two distinct neighbours at that point and let $M$ count the remaining edges.

[by_width](HubWindow.lean) proves that checking the sign for graphs on at most $N$ vertices and at most $M$ edges at the **same** $q$, with arbitrary positive activities and arbitrary distinct marks, suffices for the original instance. In particular [six_width](HubWindow.lean) proves the desired inequality unconditionally if $N\le6$, even on arbitrarily large input graphs. This uses the [earlier six-vertex result](../dumbbell/HubDumbbellExt.lean).

If a mark has at most one neighbour among the retained unmarked vertices, [save_one](HubWindow.lean) removes at least one more vertex from the initial budget. Edges among the original marks do not affect this test.

## Witnesses and equivalence

[HubSupport.lean](HubSupport.lean) compares component counts and masses under every injection of finite vertex types. [HubResidual.lean](HubResidual.lean) and [HubCompress.lean](HubCompress.lean) lift the sign from the induced graph in step 1. [HubPeel.lean](HubPeel.lean) shows that a negative instance gives one bad subgraph surviving **all** peeling rounds. Marks can move when a leaf is removed. Its retained edges have their original activities.

[bounded_iff](HubActiveCore.lean) is an equivalence for each fixed $q,N,M$. One need test only the earlier ultra-dumbbell cores where every unmarked vertex is on such an internal path, so isolated padding is excluded. [active_witness](HubActiveCore.lean) bounds the reduced order by four plus the original number of active interior vertices. This additional core descent may also change the activities. The sign on unrestricted remaining cores is open.

## Verification

The [original conjecture](https://arxiv.org/html/2610.00549v1#S6) is formalized in [Left to Solve](https://github.com/lefttosolve2/open-math-agents/blob/597b54b044a3ce0be34fb7a8b2670a4e74845080/statements/random-cluster-connectivity-positive-correlation.lean) by @rongou following @ajghergich, proposed by @rpinho. The local [Original.lean](../four-arm/Original.lean) states the proposition without assuming it. The proof uses the [four-arm](../four-arm), [strong core](../strong-core), [ultra core](../ultra-core) and [dumbbell](../dumbbell) libraries by Liuning Peng with Codex and Antigravity assistance. These build on @0thomas's R2 and [Lijia Liu's reports](https://zenodo.org/records/25419275). See the [prior source tree](https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/f2ecc4624a3cdbee612b8dc1f7a44a677ebf7d9e/increments/rc).

From a built Lean 4.33.1 Mathlib environment run `lake env bash /path/to/support-pruning/check.sh`. This verifies hashes and rebuilds the local import chain. With those earlier modules already on LEAN_PATH use `--reuse` to compile just this increment in a clean directory, as in the author check. [checks.txt](checks.txt) gives the type and axiom audit. Reported axioms are contained in `propext`, `Classical.choice`, `Quot.sound`. No platform acceptance is implied.
