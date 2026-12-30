# A sufficient ordered disjoint-occurrence inequality for random-cluster connectivity

Liuning Peng [@Magicalliuning](https://github.com/Magicalliuning), 30 December 2026. OpenAI Codex (GPT-6) assisted with research, formalization and verification. Apache-2.0.

## What the reduction proves

Fix $0<q<1$, a finite simple graph with positive activities, and four distinct marks. Write $X,Y$ for the two connectivity events. Fix a strict total order on the vertices **before** sampling. Let $A$ be the event that for some prefix the first pair connects inside that prefix, and the second pair connects inside the complementary suffix. The cut can depend on the configuration.

[RC.Ordered.sufficient](HubOrderedTest.lean) shows that it would suffice to prove

$$\Pr(A)\le\Pr(X)\Pr(Y)$$

for all such graphs and vertex orders with **equal marginal probabilities** $\Pr(X)=\Pr(Y)$. This is a restricted disjoint-occurrence question. The proof does not use a product-measure disjoint-occurrence theorem for the dependent measure. This sufficient inequality is open here.

There is also an exact equivalence. Write $B=(X\cap Y)\setminus A$ and let $J$ denote the event that adding the first query edge newly connects the second pair. By [fixed_iff and original_iff](HubOrderedTest.lean), the original lower bound at this $q$ is equivalent to the following upper test. For each fixed finite set of allowed activities there is a finite $K>0$ such that, for all orders and all graph sizes with equal marginal probabilities,

$$\operatorname{Cov}(1_X,1_Y)\le K\big(\Pr(J)+\Pr(B)\big).$$

The original lower bound itself has no equal-marginal or finite-palette restriction. It implies the upper test with $K=2/(1-q)$ by [the earlier upper bound](../upper-growth). The ordered disjoint-occurrence inequality implies the upper test with $K=1$ by subtracting the product from $\Pr(X\cap Y)=\Pr(A)+\Pr(B)$. Only the upper test with a freely chosen constant is claimed equivalent.

## How the order behaves under a join

[HubOrdered](HubOrdered.lean) expresses $A$ using two subgraphs. Every vertex supporting the first, including its endpoints, must precede every vertex supporting the second. This is the prefix condition because one can take the cut immediately after the last supporting vertex of the first witness. Other edges in the sampled configuration are unrestricted.

Take two graphs and add two links, each of activity $q$, between corresponding endpoints of their second pairs. The resulting queries are the two first pairs. Order the left vertices first and the right vertices last, reversing the internal order on the right. A joint connection with neither local query needing the links has ordered witnesses. Otherwise [obstruction](HubOrderedJoin.lean) shows that failure of ordered witnesses requires both links and one of two possibilities. One graph is pivotal and the other has its own joint connection without ordered witnesses. The local witnesses on the other side could otherwise be extended across the links in order.

Write $N$ and $J$ now for the unnormalized masses of $B$ and the pivotal event. [missing_network](HubOrderedMass.lean) and [read_connect](../finite-bridges/HubBridgeLaw.lean) give

$$N'\le N_1J_2+J_1N_2,\qquad J'=J_1J_2.$$

This works at zero masses too. The proof partitions the actual edge subsets into four link states. It does not treat boundary marginals as independent.

## Amplification

With $Z$ the total mass, put $C=Z^2\operatorname{Cov}(1_X,1_Y)$, $M=JZ$, $H=(J+N)Z$ and $D=M-(1-q)C$. Under joining a panel to its copy,

$$D'=4D^2,\qquad M'\le4M^2,\qquad H'\le8MH.$$

A negative instance gives a genuine panel with $D>2M$ by [finite-link amplification](../mirror). [large_squared](HubOrderedGrowth.lean) proves that once $D^2>kMH$ holds, another copy allows $k$ to double while retaining $D>2M$. The starting $k$ can be any sufficiently small positive number. No positive lower bound on $M$ is required.

The [earlier negative-transfer construction](../upper-growth/HubAdverseGraph.lean) also supplies a fixed middle panel $v$ with $D_v<0$, made balanced by [four extra leaves](../upper-growth/HubTemper.lean). Put it between identical copies of the amplified panel $p$. The result has equal marginal masses, $D'=16D_p^2D_v$, and [flank_bill](HubOrderedBound.lean) gives $H'\le48M_p H_p H_v$. Hence [ordered_excess](HubOrderedGrowth.lean) violates every proposed constant in the upper test using one fixed finite set of activities.

## References and replay

The starting point is [Çiçeksiz and Ravichandran, Conjecture 6.3](https://arxiv.org/html/2610.00549v1#S6). For background, see [Lijia Liu's reports](https://zenodo.org/records/25419275), including the use of Reimer's inequality for the product measure in a bounded-cycle-rank comparison. The argument here uses the [finite two-link identities](../finite-bridges) and the [previous source snapshot](https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/cd7c4a9240150f59693afeff2cc15ba7d4648fd7/increments/rc). The [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/767287990183dc706f8ccaf97b60740256564099/statements/random-cluster-connectivity-positive-correlation.lean) is by @rongou after @ajghergich, proposed by @rpinho. No priority claim or platform acceptance is implied.

In a built Mathlib environment for Lean 4.33.1 run `lake env bash /path/to/ordered-witnesses/check.sh`. This verifies SHA-256 hashes and rebuilds the import chain. With precompiled external dependencies on LEAN_PATH add `--reuse` for the author check, which builds the seven new files in a fresh output directory. See the [type and axiom audit](HubOrderedAudit.lean) and [checks.txt](checks.txt). Printed axioms are contained in `propext`, `Classical.choice`, `Quot.sound`.
