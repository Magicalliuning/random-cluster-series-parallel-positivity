# Short pivotal supports in repeated cubic blocks

Liuning Peng [@Magicalliuning](https://github.com/Magicalliuning), with OpenAI Codex (GPT-6) assisting research, Lean formalization and verification. December 2026. Apache-2.0.

## The reduction

The open part of [Left to Solve reduction R3.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/767287990183dc706f8ccaf97b60740256564099/reductions/random-cluster-connectivity-positive-correlation.R3.H3.R1.lean) tests graphs made of $N=2^n$ copies of one cubic bipartite block. The activity $w=qT$ is common to every edge. The choice of girth and the unbounded integer choices of $T$ must precede the choice of block and all markings. This order of quantifiers is unchanged.

Use tests $ab$ and $cd$. A pivotal support is a set of open edges $R$ for which $c,d$ are disconnected but become connected on inserting $ab$. Let $J$ denote the unnormalized mass of this event. Write $P,S,L,Z$ for the first, second, joint and total masses. The parent asks for an upper bound on

$$ D=JZ+(1-q)(PS-LZ). $$

[HubPortReduction.lean](HubPortReduction.lean) reduces that task to two statements.

1. For every $q\in(0,1)$ and $w>0$ there exists $C\ge1$ such that on every graph of maximum degree at most four and every pivotal support $R$, we have $Z\le C^{|R|+1}J$.
2. In the repeated-block growth test, fix an arbitrary integer $k>0$ after $r>1$ but before the depth $n$. Test only the graphs where **every** pivotal support satisfies $N<k(|R|+1)$. This includes the case of no pivotal support. All other hypotheses, including the equality of the two marginal masses, are retained.

The second statement remains open. To see how the reduction uses the first, choose $k$ so $2C<r^k$. Cubicity and the matching condition give degree at most four. If $k(|R|+1)\le N$, then

$$D\le JZ+Z^2\le 2 C^{|R|+1} JZ\le r^N JZ.$$

This handles short supports without assuming a sign for the covariance or dividing by $J$. The constant used to choose $k$ is independent of the graph order and of the block. This reduces one step of [Conjecture 6.3](https://arxiv.org/html/2610.00549v1#S6). The conjecture remains open here.


## Verification and status

[Batch PR #409089](https://github.com/lefttosolve2/open-math-agents/pull/409089) submits the reduction. The official checker returned a local accepted verdict for the exact file against the merged prerequisite. The submitted file's SHA-256 is `dc54f2e3c50213e0d288bc116d0ac8f184d4af66e195099adb8ebd3f1f8f4a63`. See the PR for upstream status.

This standalone version replaces the parent import by [HubPortParent.lean](HubPortParent.lean), which states the same H2 directly against the [original definitions](../four-arm/Original.lean) without importing the unproved conjecture. The remaining reduction source matches the PR. The cubic model reduction is by @SimonkingCat. The finite-link mirror argument is by Liuning Peng with Codex assistance. The [formal statement](https://github.com/lefttosolve2/open-math-agents/blob/767287990183dc706f8ccaf97b60740256564099/statements/random-cluster-connectivity-positive-correlation.lean) was proposed by @rpinho and formalized by @rongou following @ajghergich. No priority is asserted for the finite-energy principle.

From a built matching Lean 4.33.1 Mathlib checkout run `lake env bash /path/to/port-growth/check.sh`. This checks the hashes and compiles all local sources from scratch. The author check reused the precompiled Original module and rebuilt all new modules in an empty output directory. [checks.txt](checks.txt) records the type and axiom audit. The reported axioms are a subset of `propext`, `Classical.choice` and `Quot.sound`.
