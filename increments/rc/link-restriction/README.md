# A strict lower bound on the physical link activities at a symmetric violation

Liuning Peng [@Magicalliuning](https://github.com/Magicalliuning), with OpenAI Codex (GPT-6) assistance on research, formalization and verification. December 2026. Apache-2.0.

## Result and scope

Use the [paired stationary test](../balanced-variation) at fixed $0<q<1$, with allowance $s\ge0$. The two copies have identical activities. Their two joining edges have one common **physical** activity $qt$ with $t>0$.

[link_strict](HubLinkRestriction.lean) proves that every negative stationary test has $qt>2$. More precisely, [link_barrier](HubLinkScalar.lean) gives $2+3t\le qt(t+2)$. Thus [original_heavy](HubLinkTest.lean) reduces the full conjecture to the paired stationary class with both physical links strictly above two. The sign on that class remains open.

The numerical restriction uses the particular positive damping factor in the variational test. It does not assert that every conceivable negative graph has such an edge or that every mirror with smaller links has nonnegative covariance.

## Derivation

Write $D=JZ-(1-q)C$ for the transfer on one half. Here $J$ is the crossing mass, $Z$ the total mass, $S$ the second connection mass and $C$ the covariance numerator. Put

$$A=(1+(1-q)s)(JZ)^2-D^2,\qquad B=(1+(1-q)s)(1-q)(JS)^2,\qquad U=(1+t)^2 A-t^2 B.$$

For the doubled graph the objective $C'+sJ'Z'$ times $1-q$ equals $t^2 U$. Varying the two links together along a log-odds flow replaces $t$ by $t e^r$. The two damping factors supply a further $q^2 t^2/(1+qt)^8$. The remaining coordinates do not change. Thus, up to constant positive factors, the scalar objective is $t^4 U/(1+qt)^8$.

Differentiating and setting the derivative to zero gives

$$[2+3t-qt(t+2)]\, U=(1+qt)t^2 B.$$

Since $U<0$ and $B\ge0$, the bracket is nonpositive. Using $q<1$ rules out $qt\le2$. [HubLinkPath.lean](HubLinkPath.lean) verifies that the scalar variation is an admissible direction for the actual graph, including the auxiliary coordinates of the compactification.

## Sources and checks

The [two-port identity](../mirror/MirrorLaw.lean) and [symmetric optimization](../balanced-variation/HubTieTest.lean) are from the [prior dependency snapshot](https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/c1e7217565771a8ef21f20b9ead233821622f37f/increments/rc). See those directories for attribution to earlier contributors, including Lijia Liu, @0thomas and @TheBeems. The [original conjecture](https://arxiv.org/html/2610.00549v1#S6) uses the Left to Solve definition by @rongou following @ajghergich and proposed by @rpinho.

Run `lake env bash /path/to/link-restriction/check.sh` from a built matching Mathlib checkout for Lean 4.33.1. The script checks hashes and compiles all local sources. With the precompiled dependencies on LEAN_PATH use `--reuse` to rebuild only this increment from scratch, as in the author check. [checks.txt](checks.txt) gives the types and axiom audit. Reported axioms are contained in `propext`, `Classical.choice`, `Quot.sound`. No platform acceptance is claimed.
