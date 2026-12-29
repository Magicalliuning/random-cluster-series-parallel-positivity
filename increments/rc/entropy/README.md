# Four-point connectivity via entropy transfer

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6) for research, implementation and verification. December 2026. This directory is licensed under Apache-2.0. See [NOTICE](NOTICE) for upstream credits.

**Partial progress.** The unrestricted sign in [Çiçeksiz and Ravichandran, Conjecture 6.3](https://arxiv.org/html/2610.00549v1#S6) remains open here. This package gives an exact reduction for the [finite simple graph statement](https://github.com/lefttosolve2/open-math-agents/blob/0d6b8b3a04986ddcd470e84d5a2814847bc513d3/statements/random-cluster-connectivity-positive-correlation.lean) and a pointwise repair lemma.

## What is equivalent

Fix a finite graph and marks. Write $X$ and $Y$ for the two connection indicators. Each configuration is a subset of the actual edges, with isolated vertices counted in $k$. Write $ij$ for configurations with $(X,Y)=(i,j)$. Use ordered pairs from

$$S=10\times01,\qquad T=11\times00.$$

For a pair $(A,B)$ let $m_e=1_{e\in A}+1_{e\in B}$ and $K=k(A)+k(B)$. [RC.graph_iff](Graph.lean) says the following are equivalent.

* The correlation inequality holds for every $0<q<1$ and every choice of positive edge activities.
* For **every** law $p$ on $S$ there exists a law $r$ on $T$ with $E_r m_e=E_p m_e$ for every edge, $E_r K\le E_p K$ and $H(r)\ge H(p)$. Here $H$ is Shannon entropy in nats with $0\log 0=0$. The two configurations may be dependent.

[RC.original_iff](Graph.lean) quantifies over all finite vertex types with the original distinctness assumptions. No parameter remains in the second condition. Failure for one law gives a counterexample on the same marked graph by contraposition. This existence proof does not compute explicit weights.

The determinant reduces to $Z_{11}Z_{00}-Z_{10}Z_{01}$. The log of each product is the variational maximum of $H+\langle\log z,E m\rangle- b E K$ with $b=-\log q>0$, when its support is nonempty. [Gibbs.lean](Gibbs.lean) handles empty supports too. The achievable set with downward slack on entropy and on $-E K$ is closed and convex. A separating functional has nonnegative coefficients on these two coordinates. The closed projection argument in [Dual.lean](Dual.lean) extends the test from strictly positive coefficients to the boundary. Thus if all tests at allowed parameters hold, separation is impossible.

## What is proved unconditionally

[RC.repair](Repair.lean) takes any $A$ missing the second connection and $B$ realizing it. It enlarges $A$ inside $A\cup B$ and shrinks $B$, reversing that connection, preserving each $m_e$ exactly and never increasing $K$. For an input in $S$, monotonicity keeps the first connection in the enlarged set and absent in the other. This proves the point-mass case mathematically. The cut construction first retains all blue edges redundant in red, extends to a maximal blue nonconnection and moves the cut to red. The blue component count increases by one, paid for by a red merge. Further transfers always merge red components.

The outstanding issue is entropy for general laws. Several inputs may have the same repaired output. Choosing one repair per input does not control the entropy loss.

## Reproduction and sources

Use Lean 4.33.1 and its matching built Mathlib. From the Mathlib project run `lake env bash /absolute/path/to/check.sh`. Only this directory and Mathlib are needed. [Audit.lean](Audit.lean) checks the type by definitional equality and prints the axioms. The clean rebuild passed with warnings treated as errors. [Selected check output](checks.txt) lists only `propext`, `Classical.choice`, and `Quot.sound`.

[Original.lean](Original.lean) adapts @rongou's statement (after @ajghergich, problem proposed by @rpinho). The statement theorem is replaced by its type. [Rank.lean](Rank.lean) adapts the component lemmas of [@0thomas, R2](https://github.com/lefttosolve2/open-math-agents/pull/351913). The cut proof develops an earlier one-way recoloring argument in our research notes. This work is separate from the stationary reduction [R4](https://github.com/lefttosolve2/open-math-agents/pull/389294) and its [derivative calculation](https://github.com/lefttosolve2/open-math-agents/pull/390230). No upstream acceptance is claimed.

## Two choices in a non-singleton fiber

[RC.two_choices](Two.lean) proves that if two distinct source pairs have the same edge multiplicities, then the first has at least two distinct targets with those exact multiplicities. Each target has total component count at most that of the first input. No component comparison to the second input is needed.

Apply the cut repair in both directions. A collision forces the common output to be the union and intersection. An edge assigned differently in the second source can then move from the union to the intersection. The two inputs witness both connections after deletion and both nonconnections after insertion. Submodularity of graphic rank gives the component bound. This addresses the first collision, leaving the cost of many overlapping choices open.

## Necessary entropy bound for a negative instance

[RC.negative_witness](Fiber.lean) starts with an actual violation at fixed $q,z$. Group the ordered pairs by the edge multiplicity vector $m$. In at least one group, the sum of $q^K$ on the source exceeds its sum on the target. In that same group:

* There are at least three source pairs.
* Every source pair accounts for **strictly less than half** the source weight.
* The source law proportional to $q^K$ has Shannon entropy **strictly greater than** $\log 2$.

Indeed a singleton can be repaired, and otherwise the two choices dominate twice the contribution of any individual input. The direction of implication matters. A bad group alone does not produce negative covariance at positive activities.

## A quantitative bound from disagreement between sources

Fix two source pairs $x=(A,B)$ and $x'=(C,D)$ with identical edge multiplicities $m$. Set $d=|A\setminus C|$. By [RC.reserve_bound](Cube.lean),

$$\sum_{y\in T_m} q^{K(y)}\ \ge\ q(1+q)^d q^{K(x)}.$$

To see this, keep $A\cap D$ in the configuration that will miss both tests. It misses the first test because it lies in $D$. The recipient can realize the first test without it since $C\subseteq B\cup(A\setminus(A\cap D))$. [RC.protected_repair](Reserve.lean) first merges recipient components and, if necessary, then cuts the donor. The extra cost is at most one component. Every edge of $A\setminus C$ is now in the donor only. Moving any subset of these $d$ edges back gives distinct targets with a cost at most one component per moved edge. The binomial sum gives the displayed bound.

[RC.negative_spread](Cube.lean) proves that a violation of the original inequality forces one bad multiplicity class where, simultaneously for every ordered pair $x,x'$ of sources, the source share of $x$ is strictly below $1/\max(2,q(1+q)^d)$. The bound can be exponentially smaller than one half even for a fixed $q$. The construction separates subsets for fixed $x,x'$. It does not bound collisions between different input pairs.

## A simultaneous power-sum estimate

[RC.fiber_power](Mass.lean) works in every multiplicity class, even when the sets of possible outputs overlap. For every real $r\ge1$ with $(1+q)^r\ge 2$,

$$\sum_{x\in S_m}(q\,q^{K(x)})^r\ \le\ \left(\sum_{y\in T_m}q^{K(y)}\right)^r.$$

Write $A_x$ for the first source edge set and $B_y$ for the edges in the second target configuration only. These labels each determine their pair at fixed multiplicities. For every subfamily of sources, each shattered set is contained in some $A_x\setminus A_{x'}$ from the subfamily. Pajor's version of Sauer–Shelah and Hall's theorem assign distinct labels $L_x\subseteq A_x\setminus A_{x'}$ to all sources. The protected repair puts each label inside some $B_y$ with $q^{K(y)}\ge q\,q^{K(x)}$.

The final step is [RC.packing](Packing.lean). For a nonnegative set function $f$ satisfying $f(S-e)\ge q f(S)$, the sum of the $r$th powers of its superset maxima is at most $(\sum f)^r$. Split one coordinate into $f_0,f_1$. Apply induction to $\max(f_0,f_1)$ and $f_1$ and use $a^r+b^r\le(a+qb)^r$ for $a\ge b\ge0$. This condition on $r$ is sharp for this abstract lemma by the example $f(\varnothing)=q$, $f(\{e\})=1$. In the graph application $f$ is the target weight extended by zero and the single-edge estimate follows by moving a blue-only edge. The exponent and the factor $q$ still leave a gap to the desired first-moment comparison.

## Sharp obstruction for the abstract repair method

[Barrier.lean](Barrier.lean) and [Loss.lean](Loss.lean) study two **abstract monotone Boolean tests** on complementary subsets. This construction is outside the random-cluster problem. There is no claim that the cost and the tests come from the same graph.

Arrange $3n$ bits in three rows with two additional guard bits. Let $H,K,D$ mean that all bits in the respective row are set. The tests are $g_0\land(H\lor(K\land D))$ and $g_1\land(K\lor(H\land D))$. Give a state weight $q^j$, where $j$ is the number of columns with all three bits equal. A source specifies the first configuration. A target specifies the second, nonconnecting configuration.

All sources have the first row full, second empty, last arbitrary, and guards $(1,0)$. They have weight one. Each target is supported within one row and every such subset is allowed. The two whole first or second rows give distinct opposite-direction repairs for $n>0$. The entire third row covers every directed difference of source sets at full input weight. Removing any bit from a target multiplies its weight by $q$.

The total input weight is $2^n$. The total output weight is at most $3(1+q)^n$. [RC.Barrier.obstruction](Loss.lean) shows that for $q>0$, $r\ge1$ and $(1+q)^r<2$, **every** fixed input factor $k>0$ fails at some $n$ in the power comparison with $k$ replacing the factor $q$. Thus the threshold for simultaneous control cannot be reduced from these abstract assumptions alone, even with full-weight covers and opposite repairs. The missing structure is compatibility of the tests and the weights on a single graph.

## The obstruction cannot be realized by single-edge exchanges

[RC.Barrier.no_realization](Pivotal.lean) rules out a simultaneous realization for $n\ge2$ and $0<q<1$, even for the first test alone. Allow arbitrary maps into pairs of edge sets on a common finite vertex set. Require that deleting each set bit removes one edge from the first configuration and inserts that same edge in the second, and that $X$ is a connection in the first. Then the abstract weights cannot be any common positive multiple of $q^K$.

Indeed, breaking a connection increases the first component count by at least one. Insertion lowers the second count by at most one. The abstract instance has a deletion breaking $X$ that increases weight from $q$ to $1$. The result concerns this specific exchange rule. It does not address arbitrary encodings by gadgets.
