# Equal marginal masses, one active interior component and a fixed palette

Liuning Peng [@Magicalliuning](https://github.com/Magicalliuning), with OpenAI Codex (GPT-6) assisting research and formal verification. December 2026. Apache-2.0.

## Two equivalent tests for the original problem

For a finite simple graph with four distinct marks, let $P,S$ be the two connectivity masses, $L$ the joint mass, $Z$ the total mass and $J$ the combined mass of the two exact crossing partitions. Use the unnormalized random-cluster weights. Put $D=JZ-(1-q)(LZ-PS)$.

[HubSingleTest.lean](HubSingleTest.lean) proves two equivalences. In both tests fix $0<q<1$ and a finite set of allowed positive activities. Only the following graphs are tested.

* No edge joins two marks. Each mark has an unmarked neighbour.
* All unmarked vertices incident with any edge lie in a single connected component after deleting the marks. Isolates are allowed. See [one_active](HubSingleTest.lean).
* The two marginal masses agree exactly, $P=S$.

The original conjecture is equivalent to each of the following statements.

1. For every fixed $q$ and palette there exists a finite $C\ge1$ such that $D\le C JZ$ on the indicated class of **all** orders.
2. For each such $q$ and palette and every $r>1$, all sufficiently large indicated graphs satisfy $D\le r^{|V|}JZ$.

The bounds on this class remain open. Both tests are meaningful at $J=0$.

## Why these restrictions can be combined

A hypothetical failure can first be stripped of direct mark edges and of all unmarked components missing any mark. This keeps its marks, activities and $q$. [HubSingleGraph.lean](HubSingleGraph.lean) proves that joining two copies at the second pair by two finite links makes the unmarked interior connected on its active vertices. Every surviving piece meets both link endpoints, the two copies have matching terminal laws, and the same construction is available again. Any positive link weight already in a nonempty palette may be used. The [finite-link mirror identities](../mirror) propagate an exponential violation on arbitrarily large graphs with that same palette. No limiting link or division by a crossing probability is used.

[HubMirrorContact.lean](HubMirrorContact.lean) gives the companion test without the one-component or equal-mass constraints. It also connects the quantitative crossing allowance to the transfer variable.

## Sources and verification

The mirror argument continues the [finite-link proof](../mirror/README.md), including the two-port method of LTS note 2245902 and [Lijia Liu's reports](https://zenodo.org/records/25419275). For sign preservation under three-terminal attachments see [@0thomas's R2](https://github.com/lefttosolve2/open-math-agents/blob/6b7e216c9d265b6ce3ea7f5725f55e6253f9546e/reductions/random-cluster-connectivity-positive-correlation.R2.lean#L6622-L6702) and [Peng's prior notes](https://gist.github.com/Magicalliuning/c77dc85412d5c822276663fd6b92236f). The [original conjecture](https://arxiv.org/html/2610.00549v1#S6) is stated as a proposition in [Original.lean](../four-arm/Original.lean) using the Left to Solve definitions by @rongou following @ajghergich, proposed by @rpinho. Dependencies are pinned in SHA256SUMS. See [the earlier source tree](https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/d053a5f54e143eeafc81e2163a489c9b0cb013a2/increments/rc).

In a built Mathlib environment for Lean 4.33.1 run `lake env bash /path/to/balanced-mirrors/check.sh`. The script checks hashes and rebuilds the full local dependency chain. The author check used earlier imports and two fresh output directories, with the structural graph lemma built before the remaining modules. [checks.txt](checks.txt) gives all audited types and axioms. Reported axioms are contained in `propext`, `Classical.choice`, `Quot.sound`. This is a partial result.
