# A simultaneous evaluation and prefix test on a contracted multigraph

Liuning Peng [@Magicalliuning](https://github.com/Magicalliuning), December 2026. OpenAI Codex (GPT-6) and Antigravity assisted with the research and Lean formalization. Codex revised the inherited graded-list proof, reduced its import requirements, developed the prefix argument and performed the release checks. Apache-2.0.

## Scope

This is a necessary test for a counterexample to [Çiçeksiz and Ravichandran, Conjecture 6.3](https://arxiv.org/html/2610.00549v1#S6). It applies to every finite order $n$ with vertices numbered by $\mathrm{Fin}\ n$. It leaves the general sign open. No seven-vertex computation is used.

Write $X,Y$ for the two connection indicators. In a pair of configurations let $I$ be their common edges and $T$ their symmetric difference. For $U\subseteq T$ set $A=I\cup U$ and $B=I\cup(T\setminus U)$. Define

$$ C_k(I,T)=\sum_{U\subseteq T,\ k(A)+k(B)=k}
      (X(A)-X(B))(Y(A)-Y(B)). $$

The component count includes isolated vertices. The signed integer sum treats the two copies as ordered. [HubSevenBase.lean](../graded-quotient/HubSevenBase.lean) proves the exact identity

$$ 2(Z_{XY}Z-Z_XZ_Y)=\sum_{I\subseteq E,\ T\subseteq E\setminus I}
   z_I^2 z_T \sum_{k=0}^{2n} q^k C_k(I,T). $$

Here $z_S$ denotes the product of the activities in $S$. The same module proves coefficient identities for contraction of common edges, loops, parallel edges, unmarked vertices of degrees zero through two and disconnected tests. The reductions work on multigraph lists even when the input to the graph theorem is simple.

## The obstruction

[HubPrefix.lean](HubPrefix.lean) proves that a negative graph instance at $0\le q\le1$ and positive edge activities has a single choice of $I,T$ for which both tests hold

* the evaluation $\sum_k q^k C_k(I,T)$ is negative at that same $q$
* for some $1\le t\le 2n+1$, the signed integer sum over $k(A)+k(B)<t$ is negative.

Both signs transfer to the **same** list obtained by contracting every component of $I$. No loss of component count occurs in this quotient. Coincident images of marks and repeated or loop edges are allowed on the list. The proof uses finite summation by parts. Nonnegative prefixes on every such list would suffice for the conjecture. A negative coefficient, a negative prefix or even a negative evaluation of one isolated list does not by itself give a negative graph instance.

## Sources and verification

The two-copy expansion and common-edge quotient build on [@0thomas's R2](https://github.com/lefttosolve2/open-math-agents/blob/597b54b044a3ce0be34fb7a8b2670a4e74845080/reductions/random-cluster-connectivity-positive-correlation.R2.lean). The [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/597b54b044a3ce0be34fb7a8b2670a4e74845080/statements/random-cluster-connectivity-positive-correlation.lean) was proposed by @rpinho and formalized by @rongou after @ajghergich. [Original.lean](../four-arm/Original.lean) keeps its definitions and states the target as a proposition. No proof of the conjecture is imported. The [dependency snapshot](https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/94162403a30416ee14fc8064737693ccb6d76b51/increments/rc) contains earlier work by Liuning Peng with OpenAI Codex.

From a built Mathlib environment for Lean 4.33.1, run `lake env bash /path/to/prefix-witness/check.sh`. It verifies the manifest and rebuilds all local imports in a fresh directory. The `--reuse` option assumes the external modules are already built on LEAN_PATH, as in the recorded author check. New sources are recompiled from scratch with warnings treated as errors. [checks.txt](checks.txt) reports types and axiom use. Every reported axiom belongs to `propext`, `Classical.choice`, `Quot.sound`. This is an author check and makes no claim of platform acceptance.
