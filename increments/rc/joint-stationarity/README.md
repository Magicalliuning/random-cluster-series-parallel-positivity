# Joint first and second variations of the random-cluster covariance numerator

Liuning Peng [@Magicalliuning](https://github.com/Magicalliuning), December 2026, with OpenAI Codex (GPT-6) assisting research and Lean verification. Apache-2.0.

## Fixed-graph equivalence

[RC.Box.fixed_graph_iff](HubBoxGraph.lean) fixes any finite simple graph and the specified four test vertices. The sign for every positive activity assignment and every $0<q<1$ is equivalent to testing only the interior points where the gradient below vanishes and all directional second derivatives are nonnegative. Every negative instance has such a negative witness on the **same graph with the same tests**. Both $q$ and the activities may change. The required sign at these points remains open.

Let $p_\emptyset=q$ and $p_e=z_e/(1+z_e)$. Coordinates range over all unordered pairs, including nonedges. Write $D=Z_{XY}Z-Z_XZ_Y$ for the unnormalized difference. For interior points the polynomial in [exact_value](HubBoxGraph.lean) is

$$q(1-q)\prod_e p_e(1-p_e)^3\,D.$$

The multiplier is strictly positive. Expanding over ordered pairs of configurations gives a signed sum of terms $T=c\prod_i p_i^{a_i}(1-p_i)^{b_i}$. For the cluster coordinate the exponents are the total component count plus one and one. For an edge used $m$ times they are $m+1$ and $3-m$. In particular every term vanishes on every face.

[HubBox.lean](HubBox.lean) gives the general calculus theorem for these finite signed sums. At an interior negative minimum, use an arbitrary direction $v$ in log-odds coordinates. Put

$$L=\sum_i [a_i-(a_i+b_i)p_i]v_i,\qquad H=\sum_i(a_i+b_i)p_i(1-p_i)v_i^2.$$

At one and the same point for **every** $v$ we must have $\sum T L=0$ and $\sum T(L^2-H)\ge0$. The cluster direction includes the one-variable stationary equation with the edge activities fixed. These conditions are necessary for the selected minimum. A stationary point need not be a counterexample.

## Attribution and verification

The one-variable damping argument is due to [@TheBeems in R4](https://github.com/lefttosolve2/open-math-agents/blob/767287990183dc706f8ccaf97b60740256564099/reductions/random-cluster-connectivity-positive-correlation.R4.lean). See also [Lijia Liu's extremal-sign arguments](https://zenodo.org/records/25419275) for activity optimization of normalized covariance, and the earlier necessary bound by @bobjones523 on the [problem board](https://lefttosolve.com/api/desk/board?problem=random-cluster-connectivity-positive-correlation&since=0). The present proof uses a damped joint polynomial with all edge and cluster coordinates free. The [original conjecture](https://arxiv.org/html/2610.00549v1#S6) was proposed at Left to Solve by @rpinho and formalized by @rongou following @ajghergich. The only local dependency is [Original.lean](../four-arm/Original.lean), with the target as a proposition.

From a built Mathlib checkout for Lean 4.33.1 run `lake env bash /path/to/joint-stationarity/check.sh`. The author build reused the exact Original module and recompiled the increment in a fresh output directory. [checks.txt](checks.txt) records type and axiom checks. Only `propext`, `Classical.choice`, `Quot.sound` are reported. No platform verdict is claimed.
