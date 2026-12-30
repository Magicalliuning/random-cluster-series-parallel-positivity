# An upper bound alone is equivalent to the four-point lower bound

Liuning Peng [@Magicalliuning](https://github.com/Magicalliuning), 30 December 2026. OpenAI Codex (GPT-6) assisted with the research, Lean proofs and checking. Apache-2.0.

## Equivalent tests

Fix any $0<q<1$. Use the unnormalized random-cluster masses $P,S,L,Z$ of the two connectivity events, their intersection and the whole space. Let $J$ be the mass where inserting the first query edge newly connects the second pair. Write

$$C=LZ-PS,\qquad M=JZ,\qquad D=M-(1-q)C.$$

[fixed_iff, growth_iff and original_iff](HubAdverseTest.lean) show that the following are equivalent at the **same q**. All graphs are finite and simple, the activities on actual edges are positive, and the four marks are distinct.

1. Every graph satisfies $C\ge0$.
2. For every finite set of allowed activities there is a finite $B>0$ such that $C\le B M$ on all graphs using that set with $P=S$.
3. For every such finite set and every $r>1$, all sufficiently large graphs using that set with $P=S$ satisfy $-D\le r^{|V|}M$.

Neither upper test assumes a lower sign. There is no division by $J$. In normalized terms, the second comparison bounds the covariance by a constant times the probability of the pivotal event. Only the equivalence is proved here. The bound itself remains open.

## Two directions

If $(1-q)C>2M$, joining the graph to its own copy by two edges of activity $q$ gives a negative covariance, by [mirror_failure](HubAdverseTest.lean). Consequently the first assertion implies the second with $B=2/(1-q)$, and the second implies the third.

For the converse, suppose the first assertion fails.

* [descend and unpin](HubAdverse.lean) expose an edge incident to the current forced component of the first root. If both conditional covariances are nonnegative, the response to wiring that edge must be strictly negative for the second connection, by the incident response inequality for the first. Otherwise descend into a negative branch. A quadratic leading-coefficient argument restores all forced edges at finite positive activities. [proper_subgraph](HubAdverseGraph.lean) gives a proper subgraph with $D<0$, keeping the second query, with the first query now an omitted edge of the original graph. The incident inequality excludes any coincidence between the new query pairs.
* [balance_negative](HubTemper.lean) makes this a fixed middle graph $v$ with $P_v=S_v$ and $D_v<0$. Replace the second pair by fresh leaves, with activities $q,qt$, and put that new pair first. Up to a common positive factor, this replaces $(Z,P,S,L,J)$ by $(2(1+t)Z,tS,2(1+t)P,tL,tJ)$. Two applications with $t=P/S$ and then $t=S/P$ suffice. Both masses are strictly positive since $D<0$.
* The [mirror construction](../mirror/MirrorReduction.lean) applied to the original negative graph gives arbitrarily large panels $p$ with $D_p>r^{|V_p|}M_p$ for one fixed $r>1$. [flank](HubAdversePair.lean) puts the fixed graph $v$ between two identical such panels. The four new links have physical activity $q$. By the [heterogeneous finite-link identities](../finite-bridges), the resulting panel $w$ satisfies

$$
P_w=S_w,\quad |V_w|=2|V_p|+|V_v|,\quad
D_w=16D_p^2D_v,\qquad M_w\le16M_p^2M_v .
$$

The middle graph has fixed size and strictly negative transfer. For any $1<s<r$, large enough panels thus have $-D_w>s^{|V_w|}M_w$. All use a single finite set of activities, possibly larger than that of the input. This is [exponential_upper](HubAdverseTest.lean). Such panels violate the third assertion. A single observation of $D<0$ alone would be insufficient for a counterexample.

## Context and verification

See [Çiçeksiz and Ravichandran, Conjecture 6.3](https://arxiv.org/html/2610.00549v1#S6), [Lijia Liu's reports](https://zenodo.org/records/25419275) on opposite responses and two-port products, and [the earlier reductions](https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/8b620a3f040d320d0fa2bc5387aaf89f0973a63c/increments/rc). The exposure argument reuses @0thomas's incident and mixture lemmas from [R2](https://github.com/lefttosolve2/open-math-agents/pull/351913). The Left to Solve [statement](https://github.com/lefttosolve2/open-math-agents/blob/767287990183dc706f8ccaf97b60740256564099/statements/random-cluster-connectivity-positive-correlation.lean) was proposed by @rpinho and formalized by @rongou after @ajghergich. No claim of priority or upstream acceptance.

Run `lake env bash /path/to/upper-growth/check.sh` from a built Mathlib environment for Lean 4.33.1. The script checks the hashes and rebuilds the full local import chain. With prebuilt external imports on LEAN_PATH, pass `--reuse` for the author check, which compiled all six new files in an empty output directory. [HubAdverseAudit](HubAdverseAudit.lean) checks the target by definitional equality. [checks.txt](checks.txt) records types, definitions of the tests and the axiom audit. The reported axioms are contained in `propext`, `Classical.choice`, `Quot.sound`.
