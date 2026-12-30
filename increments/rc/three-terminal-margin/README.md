# Quantitative three-terminal attachment and reduction of a crossing bound

Liuning Peng [@Magicalliuning](https://github.com/Magicalliuning), December 2026. OpenAI Codex (GPT-6) assisted research, formalization and verification. Apache-2.0.

## Transfer with a possibly negative input

Let $a,b,c,d$ be distinct marks in a finite graph. Fix $0<q<1$ and positive edge activities. Use unnormalized masses with isolated vertices included. Write $C=LZ-PS$ for the covariance numerator, with joint, total, first and second masses $L,Z,P,S$. Let $J$ count the two crossing partitions $ac|bd$ and $ad|bc$, with the same weights.

Split the edges as $E\sqcup F$. The two pieces may have common incident vertices only among the marks, and $F$ must miss at least one mark. Write $G=E\cup F$. For **any** $s\ge0$ the verified implication [allowance](HubAllowance.lean) is

$$ C_E+sJ_E Z_E\ge0\quad\Longrightarrow\quad C_G+sJ_G Z_G\ge0. $$

This permits $C_E<0$. It is a statement about bounds, with no assertion that negative examples exist. It does not divide by $J$. In terms of the two-port response $D=JZ-(1-q)C$, the allowed factor in $D\le (1+(1-q)s)JZ$ stays unchanged.

The quantitative ingredient [margin_graph](HubMarginGraph.lean) is written in the orientation where $F$ misses $b$. Let $n$ be the mass on $F$ where all four marks are separate. For **any real** $r$ satisfying $r Z_E\le C_E$ and $(1-q)r\le J_E$,

$$ n r Z_G\le q^{|V|} C_G,\qquad n J_E\le q^{|V|}J_G. $$

The second inequality is [jump_graph](HubAllowance.lean). Use $r=-s J_E$ and the symmetries of the two tests for the displayed implication. All activities in the edge-set version may be nonnegative.

[HubMargin.lean](HubMargin.lean) subtracts $rZ_B$ from each mixed coefficient $\Phi(A,B)$ between the old table $A$ and a wiring $B$. The two nonnegative input quantities are $C_A-rZ_A$ and $J_A-(1-q)r$. The proof uses the joint three-term estimate and the incident comparisons on the actual graph. It requires no upper comparison for two disjoint tests.

## Consequence for violations

[loss_graph](HubLossCore.lean) deletes edges until no direct mark edges remain and each active component of the unmarked graph touches all four marks. A violation of the same bound persists, at exactly the same $q,s$, marks and activities on the remaining edges. The original vertex type is unchanged. The sign on the resulting general cores remains open.

## Sources and verification

The $s=0$ sign-preserving attachment was already formalized by [@0thomas in R2](https://github.com/lefttosolve2/open-math-agents/blob/6b7e216c9d265b6ce3ea7f5725f55e6253f9546e/reductions/random-cluster-connectivity-positive-correlation.R2.lean#L6622-L6702). See [Peng's 12 December notes](https://gist.github.com/Magicalliuning/c77dc85412d5c822276663fd6b92236f) for the transfer of two different strengthened margins and their negative branches, and [Lijia Liu's reports](https://zenodo.org/records/25419275) for the polarization and incident inequalities. No priority claim is made. This proof uses the [three-terminal](../three-terminal) and [contact-core](../contact-core) modules with the [published dependency snapshot](https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/936abc7aa7380d2cddba4aff3ff41066d86e976f/increments/rc). Earlier modules used Codex and Antigravity assistance. The [original conjecture](https://arxiv.org/html/2610.00549v1#S6) is formalized in [Left to Solve](https://github.com/lefttosolve2/open-math-agents/blob/767287990183dc706f8ccaf97b60740256564099/statements/random-cluster-connectivity-positive-correlation.lean) by @rongou following @ajghergich, proposed by @rpinho.

Run `lake env bash /path/to/three-terminal-margin/check.sh` with Lean 4.33.1 and a built matching Mathlib. The default checks hashes and rebuilds all local imports. Use `--reuse` for the recorded author setup with prebuilt dependency modules on LEAN_PATH and a fresh output directory for the increment. [checks.txt](checks.txt) records types and the axiom audit. Only `propext`, `Classical.choice`, `Quot.sound` are reported. This is an author check.
