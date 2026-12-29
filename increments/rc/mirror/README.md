# Finite-link mirror amplification for four-point connectivity

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6) for research, formalization and testing. December 2026. Apache-2.0. See [NOTICE](NOTICE).

**Partial result.** [RC.Mirror.mirror_iff](MirrorReduction.lean) proves a reduction in both directions for the [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/0d6b8b3a04986ddcd470e84d5a2814847bc513d3/statements/random-cluster-connectivity-positive-correlation.lean) of [Çiçeksiz–Ravichandran, Conjecture 6.3](https://arxiv.org/html/2610.00549v1#S6). It leaves the mirror bound open.

## The test

Take any finite simple graph with four distinct marks $a,b,c,d$ and positive edge weights. Use unnormalized weights $q^{k(A)}z_A$ with isolated vertices counted. Write $Z$ for total mass, $P,S$ for the masses of $a\sim b$ and $c\sim d$, and $L$ for their joint mass. Let $J$ be the mass where $c,d$ are disconnected but become connected on inserting the edge $ab$. Define

$$C=LZ-PS,\qquad D=JZ-(1-q)C.$$

For each $0<q<1$, choose one $t>0$. For every finite set $K$ of allowed activities containing $qt$, and every real $r>1$, take sufficiently large $n$ depending on $q,t,K,r$. Start with **any** such marked graph on $n$ vertices using weights in $K$. Make two disjoint copies and join the two copies of $c$ and the two copies of $d$ by two edges, each of weight $qt$. Test $a\sim b$ in the left copy and in the right copy, using paths in the whole joined graph. The required bound on its masses is

$$D'\le r^{2n} J'Z'.$$

The original conjecture on all graphs is equivalent to the existence of these choices. No division by $J$ is necessary. In particular, the bound permits a negative covariance numerator of size $(r^{2n}-1)J'Z'/(1-q)$.

## Why the reduction works

[MirrorCut.lean](MirrorCut.lean) counts the components with zero, one or two links, and [MirrorState.lean](MirrorState.lean) computes the changed connections by counting components after inserting test edges. [MirrorGraph.lean](MirrorGraph.lean) enumerates the actual edge subsets of the new simple graph. The [five mass formulas](MirrorLaw.lean) include

$$Z'=(1+t)^2 Z^2-t^2(1-q)S^2,\qquad J'=t^2J^2,\qquad D'=(1+t)^2t^2D^2.$$

A counterexample has $D>JZ$. By continuity it has $D>r^nJZ$ for some $r>1$. The formulas preserve this strict inequality with $n$ replaced by $2n$. Every subsequent mirror uses the initial weight set plus $qt$. [Panel.witnesses](MirrorReduction.lean) iterates this for every fixed positive link scale. Conversely, nonnegative covariance on all graphs bounds $D'$ by $J'Z'$.

The transfer argument builds on the two-port method in [LTS board #2245902](https://lefttosolve.com/api/desk/board?problem=random-cluster-connectivity-positive-correlation&since=2245901) and our earlier two-vertex composition notes. This proof uses finite positive links throughout. The macroscale statement allows a separate threshold for each finite weight set. [Original.lean](Original.lean) adapts @rongou's statement after @ajghergich (proposal by @rpinho) by keeping its type only. [Rank.lean](Rank.lean) adapts component lemmas from [@0thomas, R2](https://github.com/lefttosolve2/open-math-agents/pull/351913).

## Rebuild

From a built Mathlib checkout for Lean 4.33.1 run `lake env bash /absolute/path/to/mirror/check.sh`. The local rebuild compiles these files in order from an empty output directory. [MirrorAudit.lean](MirrorAudit.lean) compares the original statement type by definitional equality, checks theorem types and prints axioms. [Check output](checks.txt) reports only propext, Classical.choice and Quot.sound.

## Uniform activities and the R3.H3 split

[RC.Mirror.uniform_mirror](MirrorUniform.lean) proves the exact H1 proposition in the [proposed R3.H3.R1 reduction](https://github.com/lefttosolve2/open-math-agents/pull/399736/files). It identifies all three adjacency cases for the new simple graph. With physical activity $qt$ on every edge, including both links, it gives the two transfer relations and equality of the outer marginal masses. The H1 declaration has been compared textually against the reduction. This is a standalone proof with no dependence on the conditional main theorem or H2.

In that split the unproved part is a growth bound for repeated cubic bipartite blocks, with a single activity parameter for all blocks and markings. A verified proof of H1 by itself does not settle R3.H3.
