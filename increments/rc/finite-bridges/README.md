# Two different random-cluster networks with independent finite links

Liuning Peng [@Magicalliuning](https://github.com/Magicalliuning), December 2026. OpenAI Codex (GPT-6) assisted research, Lean formalization and checks. Apache-2.0.

## Statement

Take two arbitrary finite simple graphs, on possibly different vertex types, with arbitrary positive internal activities. Use a common $0<q<1$. In each graph mark a first pair for its exterior event and a second pair for its interface event. Write $Z,P,S,L,J$ for total, first, second, joint and pivotal masses. The pivotal indicator is one if inserting the first pair as a new edge changes the second connection from false to true.

Join the corresponding interface vertices of the disjoint graphs by two distinct edges with activities $qx,qy$ where $x,y>0$. The output tests are the two exterior pairs. Put $a=(1+x)(1+y)$, $b=xy$, $h=1-q$. [law_network and read_connect](HubBridgeLaw.lean) prove the following exact identity for the original graph sums, without dividing by a mass.

$$
\begin{aligned}
Z'&=a Z_1Z_2-bhS_1S_2,\\
P'&=a P_1Z_2+b(J_1-hL_1)S_2,\\
S'&=a Z_1P_2+bS_1(J_2-hL_2),\\
L'&=a P_1P_2+b(J_1L_2+L_1J_2-hL_1L_2),\\
J'&=bJ_1J_2.
\end{aligned}
$$

For $C=LZ-PS$ and $D=JZ-hC$, [transfer and covariance](HubBridgeLaw.lean) give

$$
D'=ab D_1D_2,\qquad C'=ab(J_1Z_1C_2+J_2Z_2C_1-h C_1C_2)-b^2J_1J_2S_1S_2.
$$

The correction in the covariance can have the adverse sign. These equations alone do not prove positivity. A negative output covariance on actual input panels with admissible activities gives a finite graph counterexample. Substituting arbitrary numbers for the five masses does not establish realizability.

## Proof and context

[HubBridgeCut](HubBridgeCut.lean) and [HubBridgeState](HubBridgeState.lean) use component counts. Two present links cost an extra factor of $q$ exactly when both interface events hold. A local exterior indicator can change only on a local pivotal configuration with the other side connected and both links present. [HubBridgeGraph](HubBridgeGraph.lean) proves the disjoint four-state partition and activity factors. The specialization to identical networks with equal links agrees exactly with the [mirror formula](../mirror/MirrorLaw.lean).

The two-port product method appears in [Lijia Liu's reports](https://zenodo.org/records/25419275), in particular the section on composition across two vertices. Compare the [previous separator proof](../two-sep-pair), [mirror proof and credits](../mirror), and [prior source snapshot](https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/883938d55cb3f3ec031bdea2b7dc21305baa3837/increments/rc). The contribution here is an explicit Lean realization with distinct vertex types and finite, independently weighted links. No priority is claimed for the transfer method.

The [original conjecture](https://arxiv.org/html/2610.00549v1#S6) remains open in this work. The problem was proposed for Left to Solve by @rpinho and formalized by @rongou after @ajghergich. The [type audit](HubBridgeAudit.lean) compares the full predicate to that [statement](https://github.com/lefttosolve2/open-math-agents/blob/767287990183dc706f8ccaf97b60740256564099/statements/random-cluster-connectivity-positive-correlation.lean).

## Replay

In a matching built Mathlib environment for Lean 4.33.1 run `lake env bash /path/to/finite-bridges/check.sh`. The script verifies SHA-256 hashes and rebuilds the import chain. With already compiled external imports on LEAN_PATH, pass `--reuse` for the author check, which compiled all five files here in an empty output directory. See [checks.txt](checks.txt) for theorem types and the axiom audit. The reported axioms are contained in `propext`, `Classical.choice`, `Quot.sound`. No upstream verdict is implied.
