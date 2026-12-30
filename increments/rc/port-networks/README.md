# One quartic per generator for heterogeneous two-link networks

Liuning Peng (@Magicalliuning), 30 December 2026. OpenAI Codex (GPT-6) assisted with the mathematics, Lean formalization and verification. Apache-2.0.

**Status.** This is a reduction of [four-point connectivity for the random-cluster model](https://lefttosolve.com/physics/p/random-cluster-connectivity-positive-correlation) at $0<q<1$. The remaining inequality for indecomposable graph laws is open. No claim of priority or platform acceptance.

## Result on actual graphs

Fix $q$ and a collection of finite simple graphs, each with its own positive activities and four distinct marked vertices grouped into an exterior pair and an interface pair. A join takes disjoint copies of two such graphs, adds two edges of activities $qx,qy$ between corresponding interface vertices, and retains the two exterior pairs as the new ports. The order matters. One can repeat this step along any finite binary tree. The two children need not agree in size, graph, activities or depth.

Write $Z,P,S,L,J$ for total mass, first and second marginal connection masses, joint mass, and the mass where inserting the first pair newly connects the second. Put $h=1-q$ and $C=LZ-PS$. Define

$$Q_s=2JZC-hC^2-sJ^2(P^2+S^2+s(2JL-hL^2)).$$

* [network_iff](PortNetwork.lean). Fix $t>0$ and $s=t^2/(1+t)^2$. Every tree assembled with $xy/((1+x)(1+y))\le s$ at every join has nonnegative covariance **if and only if** each generator has $Q_s\ge0$. The cap constrains the product. A large link may be paired with a small one.
* [network_mirrors_iff and negative_leaf](PortNetwork.lean). It suffices to test equal-link mirror towers of individual generators. A negative assembled graph forces a genuine negative finite tower over one generator. This implication permits restricting the family to the leaves used.
* [unbounded_network_iff and catalogue_iff](PortUnbounded.lean). With arbitrary positive finite links the exact test is $Q_1\ge0$ on every generator. For a finite list of fixed weighted generators this is just one scalar inequality per entry, for the specified $q$. There is no uniform finite list for the full conjecture here.

## Reduction of the original conjecture

[PortCore.lean](PortCore.lean) defines a graph panel to be atomic at $q$ if its five masses cannot be built from the laws of strictly smaller panels at the same $q$ by reversal, positive scaling and the algebraic splice below with $0\le m\le1$. The intermediate records need not themselves be realized by graphs. Atomicity concerns the masses and does not assert any graph connectivity classification.

The theorem `target_iff_atomic` states that the original conjecture is equivalent to $Q_1\ge0$ on these atomic panels for every $q$. A negative quartic on a decomposable panel implies a negative quartic on a strictly smaller panel. This yields the reverse implication by well-founded induction. In particular, `not_atomic_connect` excludes every actual two-link join described above from a minimum-order negative **quartic** witness. The minimum is taken for the quartic, not for the covariance. A negative quartic can require a larger graph to exhibit a negative covariance.

## Composable certificate

The normalized [splice](PortJoin.lean) at strength $m$ uses the second port of the left input and the **first** port of the right input. Reverse the second input to match the graph join. The output is then scaled by $(1+x)(1+y)$, with $m=xy/((1+x)(1+y))$. See [as_splice](PortNetwork.lean).

For positive budgets $l,r$ write

$$Q_{l,r}=2JZC-hC^2-J^2(lP^2+rS^2+lr(2JL-hL^2)).$$

For a law $A$ define $H_l(X,Y)=X^2-hlY^2$ and
$$T_r(A)(X,Y)=(ZX-hrSY,\ PX+r(J-hL)Y).$$
The certificate is nonnegativity of
$$G_{l,r}(A;v)=H_l(T_r(A)v)-lrJ^2 H_r(v)$$
for every real pair $v$. Its symmetric two-by-two determinant is $h^2lr^2 Q_{l,r}$. [PortForm.lean](PortForm.lean) gives the equivalence on panels for $l\le1$, $lr<1$. The endpoint $(1,1)$ is handled separately, including degeneracy, in [safe_one](PortCore.lean).

The polynomial identity [glue_identity](PortJoin.lean) combines certificates with budgets $(l,b)$ and $(c,r)$ when $m^2\le bc$. It expresses the resulting gap, multiplied by $b^2c$, as two nonnegative multiples of input gaps plus $lb^2 J_A^2(bc-m^2)$ times a square. [graded_connect](PortNetwork.lean) instantiates this identity on actual graphs with the appropriate reversal. No division by a pivotal mass is used. [PortMass.lean](PortMass.lean) separately certifies that all five disjoint event masses stay nonnegative under this algebra.

## Provenance and verification

The two-port product, Lorentz perspective and endpoint quartic build on [Lijia Liu's two-port report, especially sections 2 and 3](https://zenodo.org/records/25149280/files/report_two_port.md), [later reports](https://zenodo.org/records/25419275) and [earlier two-vertex calculations](https://gist.github.com/Magicalliuning/2412fa142b27e27f355875c6e261ff3c). The formalization uses our [finite-link mirror criterion](../mirror) and [heterogeneous graph construction](../finite-bridges), pinned to [this upstream snapshot](https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/b2ac222d33a7d92fff2eeb2861e097bd5298fd4d/increments/rc). The underlying question is [Çiçeksiz and Ravichandran, Conjecture 6.3](https://arxiv.org/html/2610.00549v1#S6). The Left to Solve problem was proposed by @rpinho and formalized by @rongou following @ajghergich.

From a built Lean 4.33.1 and matching Mathlib environment run `lake env bash /path/to/port-networks/check.sh`. Keep the sibling directories in place. The checker rebuilds the 14 project dependencies and eight files here into a fresh temporary directory. [PortAudit.lean](PortAudit.lean) checks the original quantified predicate, the final implication and 73 declarations. See [checks.txt](checks.txt). The audit is author-side and assumes the installed Mathlib build.
