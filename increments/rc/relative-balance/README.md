# Exact balance at fixed cluster weight

Liuning Peng [@Magicalliuning](https://github.com/Magicalliuning), December 2026. OpenAI Codex (GPT-6) assisted with research, Lean proofs and verification. Apache-2.0.

## The reduction

Fix $0<q<1$, a finite simple graph and two connectivity events $X,Y$. [fixed_iff](HubRatioCriterion.lean) is an equivalence for this ambient graph and the **same q**, allowing all edge deletions and positive activities. [original_iff](HubRatioCriterion.lean) applies it to the original [four-point conjecture](https://arxiv.org/html/2610.00549v1#S6).

Let $E$ be the remaining free edges and $I$ a disjoint set of edges conditioned open. The weight of a subset $A\subseteq E$ is $q^{k(A\cup I)}z_A$. Use $\mu$ for unnormalized masses, and consider

$$R=\frac{\mu(X\cap Y)\mu(1)}{\mu(X)\mu(Y)}.$$

At a candidate instance all four masses are positive. For each free edge use $\alpha,\beta,\gamma,\eta$ for its opening probabilities conditioned on $X\cap Y$, unconditionally, conditioned on $X$, and conditioned on $Y$, respectively. It suffices to check the sign just when **all** of the following hold.

* The all-open configuration realizes both events, even after deleting any one free edge.
* At the current activities both the deletion and the open conditioning of each individual edge have nonnegative covariance.
* Every edge obeys the exact identity $\alpha+\beta=\gamma+\eta$.
* Every edge has strictly opposite responses, $(\gamma-\beta)(\eta-\beta)<0$.

The four distributions in the identity can overlap. Each edge is tested at the same vector of activities. The conclusion on this restricted class is open. [return_pins](HubRatioPins.lean) shows how failure of a pinned comparison gives failure on an ordinary subgraph with finite positive activities, keeping the cluster parameter and test vertices.

## Avoiding the singular boundary

The ratio can be undefined at the boundary of the activity domain. The proof first minimizes the number of free edges among violations on faces. At that stage every proper one-edge face satisfies the sign at all positive activities. A mandatory edge would be a bridge, and the comparison after conditioning it open would already suffice.

Start with relative deficit at least $\delta>0$. Put $m=|E|$, $N=2^m$, $b=q\delta/N$. [bounded_balance](HubRatioBox.lean) finds a balanced instance with no larger ratio, using only activities in

$$ \frac{q b^m}{N}\le z_e\le\frac{2}{\delta}. $$

First minimize the ratio on a compact positive box containing the input and extending strictly beyond these limits. The open-conditioning comparison excludes every upper wall. The one-sided slope and the deletion comparison then force $q\delta(1-\alpha)\le z_e$ on every edge. Choose a most probable configuration of the joint event. Every edge absent there has activity at least $b$. Opening those edges bounds the all-open conditional probability below by $b^m/N$. Deleting one edge from that state gives the uniform lower activity bound. Thus the minimum is interior and the exact balance equations follow.

[response_product](HubRatioLocal.lean) additionally bounds the product of responses by

$$-(\gamma-\beta)(\eta-\beta)\ge(1-R)\max\{\alpha\beta,(1-\alpha)(1-\beta)\}.$$

## References and checks

For earlier extremal arguments using normalized covariance see [Lijia Liu's reports](https://zenodo.org/records/25419275) and @bobjones523 on the [Left to Solve board](https://lefttosolve.com/api/desk/board?problem=random-cluster-connectivity-positive-correlation&since=0). The variational quantity here is the **relative joint mass** $R$. The [statement](https://github.com/lefttosolve2/open-math-agents/blob/767287990183dc706f8ccaf97b60740256564099/statements/random-cluster-connectivity-positive-correlation.lean) was proposed by @rpinho and formalized by @rongou following @ajghergich. The [four-arm dependencies](../four-arm) include component and pinning results adapted from @0thomas's R2. No priority claim is made.

In a built matching Mathlib checkout for Lean 4.33.1 run `lake env bash /path/to/relative-balance/check.sh`. This verifies the source hashes and rebuilds the full import chain. The author checks used prebuilt dependencies with three fresh output directories for the successive groups. [checks.txt](checks.txt) records statement and axiom checks. Each reported axiom is among `propext`, `Classical.choice`, `Quot.sound`. No platform verdict is implied.
