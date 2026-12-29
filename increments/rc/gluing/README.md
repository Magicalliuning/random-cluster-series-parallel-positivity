# Entropy and boundary data for random-cluster connections

Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6) in research, formalization and verification. December 2026. Apache-2.0. See [NOTICE](NOTICE).

## A test for proposed gluing rules

Use a star on vertices $0,1,2,3,4$ with center 4. The tests are $01,23$. The left piece contains the arm to 2 and optionally the arm to 0, controlled by a fair bit $t$. The right piece contains the arm to 1 and optionally the arm to 3. Compare two trial laws. In the first the right optional arm is controlled by $t$, and in the second by $1-t$.

[GridStar.lean](GridStar.lean) proves the following statements against the actual reachability and component-count definitions.

* Each piece has the same marginal law under the two choices. Every edge mean is unchanged. Both expected component counts are 2.
* The input bit is recoverable. For **every** input mass function the two choices have identical successive conditional entropy charges.
* For the fair bit the connection covariances are respectively $1/4$ and $-1/4$.
* Pair the two opposite input values in random order. Even the ordered pair of restrictions to either piece has the same distribution in the two schemes. Every edge total and the sum of the two component counts agree pointwise. The successive charges still agree. The product of differences of connection indicators is always $+1$ in the first scheme and $-1$ in the second.

These trial laws need not be random-cluster laws. The observation tests what statistics determine the result of gluing. It gives **no counterexample** to the positive-correlation conjecture. It shows why preserving just the local marginal laws and conditional entropy charges is insufficient. The joint distribution of boundary states can distinguish the two schemes.

## Scope and verification

[GridProtocol.lean](GridProtocol.lean) adapts OpenAI's [Protocol.charge](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean) definitions. The test uses invariance of the prefix equality classes under an output inversion. No application of the [Full grid inequality](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L33634-L33682) or its arithmetic hypotheses is claimed. The logarithms here are natural.

The entropy-transfer base is [the earlier Lean package](../entropy). Its original graph definitions come from the [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/0d6b8b3a04986ddcd470e84d5a2814847bc513d3/statements/random-cluster-connectivity-positive-correlation.lean) by @rongou after @ajghergich, proposed by @rpinho. Rank lemmas adapt [@0thomas's R2](https://github.com/lefttosolve2/open-math-agents/pull/351913). Reproduce with Lean 4.33.1 and matching built Mathlib, via `lake env bash /absolute/path/to/gluing/check.sh`. See [types and axioms](checks.txt).

## Exact gluing over a shared observation

Suppose a joint sample space lists each compatible pair $(x,y)$ exactly once. Compatibility means $f(x)=g(y)$. The finite marginal laws $u,v$ can be glued precisely when $f_*u=g_*v=m$. Among such gluings the exact maximum entropy is

$$H(u)+H(v)-H(m).$$

[Pull.optimal](GlueEntropy.lean) proves both directions for any required entropy floor. The attaining law places mass $u(x)v(y)/m(f(x))$ on a compatible pair, with zero on zero-mass fibers. The proof keeps arbitrary zero masses and covers empty sample spaces. This is the finite separator calculation underlying junction trees. Compare [Wainwright and Jordan, §2.5 and Proposition 1](https://people.eecs.berkeley.edu/~jordan/sail/readings/wainwright-jordan-fnt.pdf#page=39). No novelty is claimed for that entropy identity.

[GluePlan.lean](GluePlan.lean) applies it to the two resources in the random-cluster transfer criterion. Each plan specifies a boundary distribution, a full vector of edge means, an additive gain and an attainable entropy. Exactness requires that every law be representable at identical boundary and resource values with at least its entropy, and that each valid plan have a realizing law with precisely its stated entropy.

* `Plan.Exact.attach` composes exact plans along any deterministic maps of their boundary states. The joint use and gain are additive. The entropy subtracts the shared observation once. Repeated attachments may use different observations of the retained state.
* `Plan.Preserves.attach` composes comparisons that preserve their entire boundary laws. This is sufficient for using a comparison inside a larger system.
* `Plan.transfer_iff` gives equivalence to the original family transfer at the outermost level. There the output boundary distribution can change.

The construction keeps the full distribution on the separator, even if the two subproblems use different internal state spaces. These abstract results by themselves do not supply the desired transfer on a general graph.

## An equivalent criterion on a graph cut

Fix any partition of the edge set into two disjoint parts. Take a left and a right vertex set supporting them. Include the four marks in both sets. Let $D$ be their intersection. All component counts below are on the original vertex set, including isolated vertices.

For each local edge set keep its partition of $D$ by reachability. Represent it by the set of connected pairs in $D$. For left and right configurations $A,B$ write these pair sets as $U,W$. [boundary_formula](GlueBoundary.lean) proves that connectivity on $D$ after gluing is precisely reachability in $U\cup W$. Also

$$-k(A\cup B)=-k(A)-k(B)+k(U)+k(W)-k(U\cup W).$$

The component argument adapts the exterior-replacement lemma of [@0thomas, R2](https://github.com/lefttosolve2/open-math-agents/blob/0d6b8b3a04986ddcd470e84d5a2814847bc513d3/reductions/random-cluster-connectivity-positive-correlation.R2.lean#L6125).

For a cell $10,01,11$ or $00$ of the two tested connections take just three distributions.

1. A law $u$ on subsets of the left edges.
2. A law $v$ on subsets of the right edges.
3. A joint law $m$ on pairs $(U,W)$ yielding the required cell. Its two marginals must be exactly those induced by $u$ and $v$.

The use vector adds the two local edge-use means. The gain adds the two mean negative component counts and the expected boundary correction in the display. The entropy to use is

$$H(u)+H(v)+H(m)-H(m_U)-H(m_W).$$

This accounts for the mutual information of the two boundary states. [table_exact](GlueTable.lean) and [Cut.exact_plan](GlueGraph.lean) give both directions. Every law on a cell yields such data with at least its entropy. Every admissible triple lifts to a law with precisely those resources and entropy. For the two separate replicas one can add the two entropies, by the product case of the gluing theorem.

[Cut.marked_iff](GlueCriterion.lean) proves that the correlation inequality on the given graph and marks at **all** allowed parameters is equivalent to the following comparison of triples. For every choice of triples for $10$ and $01$, there must be triples for $11$ and $00$ preserving the summed use vector, with both summed gain and summed entropy at least as large. No boundary marginal is required to be identical from input to output. The matching conditions apply inside each triple. Failure of this universal comparison implies a negative instance on that very graph by `Cut.adverse`.

Finally `balanced_iff` proves equivalence to the original conjecture when just one cut of sizes $\lfloor |E|/2\rfloor,\lceil |E|/2\rceil$ is sought for each marked graph. The local distributions range over half-size edge sets. The joint table ranges over attainable boundary partitions, which can still be large. The comparison of triples itself remains open.
