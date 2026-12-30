# A fixed-q growth test with equal marginal masses at the stationary point

Liuning Peng [@Magicalliuning](https://github.com/Magicalliuning), December 2026. OpenAI Codex (GPT-6) assisted research, Lean formalization and verification. Apache-2.0.

## Equivalence

Fix $0<q<1$. Let $Z,P,S,L,J$ be the total, first, second, joint and crossing masses. The crossing event is that adding the first test edge newly connects the other pair. Put $C=LZ-PS$ and $D=JZ-(1-q)C$.

[RC.Symmetric.fixed_iff](HubTieTest.lean) proves that for **any** finite $s\ge0$ and order cutoff $N$, the original sign for every graph at this fixed $q$ is equivalent to $C+sJZ\ge0$ on the following class.

* An input $H$ of order at least $N$ has no direct mark edges and each active unmarked component touches every mark. The four marks are distinct and each is incident to an unmarked vertex.
* Form two copies, linking corresponding third and fourth marks. Test the first pair in each copy. There is one active unmarked component. The graph admits a negative integer prefix as in [the joint-witness proof](../joint-witness).
* Corresponding edges have equal activities. Both links use one common positive activity. At this same weighted graph $P=S$ exactly.
* The damped polynomial for $C+sJZ$ is stationary and has nonnegative curvature along every direction of the constrained log-odds coordinates described below.

The universal statement [original_iff](HubTieTest.lean) permits choosing one $s,N$ after $q$. In [growth_iff](HubTieTest.lean) the allowance is instead $s=(r^{2|V(H)|}-1)/(1-q)$, with an order cutoff allowed for each $r>1$. This is exactly the bound $D\le r^{2|V(H)|}JZ$. Its validity for all these stationary graphs is unresolved.

## Why symmetry survives

[HubBoxPenalty.lean](HubBoxPenalty.lean) expands the numerator including the crossing allowance. The factor is the positive [joint-stationarity multiplier](../joint-stationarity) on the interior. Each term vanishes on every face. A negative graph at the given $q$ first gives arbitrarily large exponential violations by the [finite-link construction](../balanced-mirrors). On the last mirror, minimize on the closed subset of the cube defined by the paired-coordinate equalities and fixed $q$. A negative minimum is interior. Both the minimizer and all flows used for its first and second derivatives preserve these equalities. [balanced_at](HubTieMirror.lean) recovers actual mirrored activities and proves equality of the two marginal masses there.

Only directions with zero cluster coordinate, equal changes on corresponding edges and equal changes on the two links are tested. The variations are independent between different base edges. The proof does not assert curvature in directions breaking a tie or moving $q$. Activities may leave the initial palette during minimization. It makes no inference that the two earlier unconstrained optimizations select the same point.

## Reproduction

The [original conjecture](https://arxiv.org/html/2610.00549v1#S6) is formalized by @rongou following @ajghergich, proposed at [Left to Solve](https://lefttosolve.com/p/random-cluster-connectivity-positive-correlation) by @rpinho. Sources include @SimonkingCat's cubic reduction, @TheBeems's one-variable damping, [@0thomas's R2](https://github.com/lefttosolve2/open-math-agents/blob/6b7e216c9d265b6ce3ea7f5725f55e6253f9546e/reductions/random-cluster-connectivity-positive-correlation.R2.lean), [Lijia Liu's reports](https://zenodo.org/records/25419275) and [earlier two-port work](../mirror). The [prior dependency tree](https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/4fe6c1b7815e54f5e0ab07b1dc0ad36152d20869/increments/rc) includes those credits and prior AI-assisted formalizations.

In a matching built Lean 4.33.1 Mathlib environment run `lake env bash /path/to/balanced-variation/check.sh`. The script verifies hashes and compiles all local dependencies. The author check compiled the five new modules in two successive clean output directories with earlier imports reused. [checks.txt](checks.txt) gives types and axioms. The reported axioms are contained in `propext`, `Classical.choice`, `Quot.sound`. No upstream verdict is implied.
