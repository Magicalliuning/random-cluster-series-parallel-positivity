# Attaching an arbitrary network on three of four marks

Liuning Peng [@Magicalliuning](https://github.com/Magicalliuning), December 2026. OpenAI Codex (GPT-6) assisted with research, formalization and verification. Apache-2.0.

**Prior work, clarified 30 December 2026.** The sign-preserving three-mark attachment is already formalized by @0thomas in [R2, `piece_sign` and `correlation_three_piece`](https://github.com/lefttosolve2/open-math-agents/blob/6b7e216c9d265b6ce3ea7f5725f55e6253f9546e/reductions/random-cluster-connectivity-positive-correlation.R2.lean#L6622-L6702), merged in [#351913](https://github.com/lefttosolve2/open-math-agents/pull/351913) on 24 December. The same source uses the [two-product bounds for the boundary masses](https://github.com/lefttosolve2/open-math-agents/blob/6b7e216c9d265b6ce3ea7f5725f55e6253f9546e/reductions/random-cluster-connectivity-positive-correlation.R2.lean#L5687-L5713). See also [Liuning Peng's notes of 12 December](https://gist.github.com/Magicalliuning/c77dc85412d5c822276663fd6b92236f), which give written proofs for stronger margins and credit earlier desk work. This directory gives a separate proof using a joint estimate for three polarized coefficients. No priority is claimed for the attachment theorem or its first Lean verification.

## Result

Let $a,b,c,d$ be distinct vertices of a finite simple graph. Put activity $z_e>0$ on each edge and fix $0<q<1$. Write $E$ for an old edge set and $F$ for a disjoint set of added edges. Assume that any vertex incident with edges of both sets is a mark, and at least one of the four marks is incident with **no** edge in $F$.

If the events $a\leftrightarrow b$ and $c\leftrightarrow d$ have nonnegative covariance on $E$, they have nonnegative covariance on $E\cup F$. There is no bound on the order, cycle rank or internal geometry of either graph. The implication can be applied successively with different omitted marks. Its contrapositive deletes such a piece from a negative instance without changing $q$, the other activities or the four marks.

The graph theorem is [RC.Hub.Triple.attach_graph](HubTripleGraph.lean). The edge-set theorem [attach](HubTripleGraph.lean) allows zero activities as well. This is partial progress on [Çiçeksiz and Ravichandran, Conjecture 6.3](https://arxiv.org/html/2610.00549v1#S6). The unrestricted conjecture, including networks that touch all four marks, remains open in this work.

## Five masses

By symmetry suppose $F$ misses $b$. Write $n,x,y,k,t$ for the five unnormalized partition masses of $F$ on $a,c,d$, in the order separate, only $ac$, only $ad$, only $cd$, all together. All isolated vertices are included in the component count. The incident inequalities give

$$
 nt\ \ge\ \max\{xy+xk,\ xy+yk,\ xk+yk\}.
$$

[HubTripleMarginal.lean](HubTripleMarginal.lean) proves these bounds on the actual network. The proof does not need $nt\ge xy+xk+yk$. The latter sufficient condition is Proposition 5 in the extremal-sign report of [Lijia Liu](https://zenodo.org/records/25419275), whose four-mark polarization and incident inequalities are the starting point here.

For the old network let $A,B,C,K,T$ denote the tables for no wiring, $ac$, $ad$, $cd$, and $acd$. Wirings include the multiplier $q$ per redundant identification. By the [exact four-mark gluing law](../eligible-barrier/HubBarrier.lean) the new table, scaled by $q^{|V|}$, is

$$n A+x B+y C+k K+t T.$$

[HubTripleGlue.lean](HubTripleGlue.lean) checks the five columns against the partition join, using a kernel check on just four labels.

## The mixed terms

For a table $L=(D,U,V,W,J)$, the first four coordinates are the masses of the outcomes $00,10,01,11$ of the tests. $J$ is the mass of $ac|bd$ and $ad|bc$. Write $Q(L)=DW-UV$, $Z_L=D+U+V+W$, $N_L=D+U$ and $X_L=U+W$. Let $\Phi$ be the polarization of $Q$, with $\Phi(L,L)=2Q(L)$, and put $d_x(L,M)=Z_LX_M-X_LZ_M$. Wiring $cd$ acts by

$$R(L)=(0,0,D-J+qV,U+J+qW,0).$$

In particular $K=R(A)$ and $T=R(B)=R(C)$. Set $P=\Phi(A,T)$. The two identities in [HubTriplePay.lean](HubTriplePay.lean) give, for $L=B,C$,

$$
 \Phi(L,K)+P=q\Phi(A,L)+N_LJ_A+N_AJ_L,\qquad
 d_x(L,T)=Z_LJ_L-(1-q)Q(L).
$$

Thus $Z_L(\Phi(L,K)+P)\ge N_A d_x(L,T)$. All required signs on the right follow from the [four-arm comparisons](../four-arm/HubFaces.lean). The existing difference identity gives $d_y(B,C)=u Z_T$ with $|u|\le N_A$, where $d_y$ uses the second test. Polarization bounds

$$
 Z_BZ_C[\Phi(B,C)+\Phi(B,K)+\Phi(C,K)+2P]
 \ge (N_A+u)d_x(B,T) Z_C+(N_A-u)d_x(C,T) Z_B\ge0.
$$

This joint estimate saves one copy of $P$. With $m=\min(xy,xk,yk)$, apply it with weight $m$, and use the separate bounds $\Phi(B,C)+P,\Phi(B,K)+P,\Phi(C,K)+P\ge0$ with weights $xy-m,xk-m,yk-m$. The unused coefficient of $P$ is $nt-xy-xk-yk+m\ge0$. Every other term has its own nonnegative sign. See [HubTripleForm.lean](HubTripleForm.lean).

## Verification and attribution

The proof uses the [Left to Solve formulation](https://github.com/lefttosolve2/open-math-agents/blob/597b54b044a3ce0be34fb7a8b2670a4e74845080/statements/random-cluster-connectivity-positive-correlation.lean), proposed by @rpinho and formalized by @rongou following @ajghergich. The statement definitions in [Original.lean](../four-arm/Original.lean) retain the proposition without assuming the conjecture. The incident proof in [HubIncident.lean](../four-arm/HubIncident.lean) draws on Liu and @0thomas's R2. Earlier modules by Liuning Peng used OpenAI Codex and Antigravity assistance. Source versions for these imports are pinned in SHA256SUMS and available at [the dependency snapshot](https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/f2ecc4624a3cdbee612b8dc1f7a44a677ebf7d9e/increments/rc).

From a built Mathlib environment matching Lean 4.33.1, run `lake env bash /path/to/three-terminal/check.sh`. It verifies the hashes and rebuilds the complete listed dependency chain in a fresh directory. With the exact dependency oleans already on LEAN_PATH, `check.sh --reuse` rebuilds only this increment. The recorded author check used the latter arrangement. [checks.txt](checks.txt) gives the statement and axiom audit. Every reported dependency on axioms is a subset of `propext`, `Classical.choice`, `Quot.sound`. This is an author-side formal verification. No platform acceptance is implied.
