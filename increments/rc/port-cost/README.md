# A uniform bound from one pivotal support

Liuning Peng [@Magicalliuning](https://github.com/Magicalliuning), December 2026. OpenAI Codex (GPT-6) assisted research, formalization and verification. Apache-2.0.

[RC.PivotalSize.small_support](HubPortFinite.lean) proves exactly H1 of the [pivotal-support reduction](../port-growth/HubPortReduction.lean) submitted in [#409089](https://github.com/lefttosolve2/open-math-agents/pull/409089). This is a standalone Lean proof. Check the parent PR and subsequent upstream files separately for platform status.

Let $G$ be any finite simple graph of maximum degree at most four, with $0<q<1$ and a **common** positive activity $w$. If an edge subset $R$ keeps $c,d$ separate but makes them connected on inserting $ab$, then

$$Z\le C^{|R|+1} J,\qquad C=(1+1/w)(1+w/q)^8.$$

Here $J$ is the total mass of configurations with that pivotal property. No distance, irreducibility, girth or distinctness of marks is required. This rules out short pivotal supports as an obstruction to the growth test at large order. The branch with no short pivotal support is open.

Force $R$ open. Close all other edges incident to $c$ or to any endpoint of $R$. These two prescriptions are compatible. The second involves at most $4(2|R|+1)$ edges. Every prescribed configuration still separates $c,d$ before the insertion and connects them after it. Opening costs at most $1+1/w$ per edge, closing at most $1+w/q$ since erasing one edge creates at most one additional component.

## Source and checks

[HubPortPin.lean](HubPortPin.lean) reproduces @SimonkingCat's two opening lemmas from [R3](https://github.com/lefttosolve2/open-math-agents/blob/767287990183dc706f8ccaf97b60740256564099/reductions/random-cluster-connectivity-positive-correlation.R3.lean#L88-L157), under Apache-2.0. The other imported files use [this dependency version](https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/c7d266616423ab5712ff7d12f5df614860d5a6dd/increments/rc). The [original problem](https://arxiv.org/html/2610.00549v1#S6) was proposed at Left to Solve by @rpinho and formalized by @rongou after @ajghergich.

In a built Mathlib environment matching Lean 4.33.1 run `lake env bash /path/to/port-cost/check.sh`. For the author setup with the earlier modules on LEAN_PATH, add `--reuse`. The author check compiled the pin lemmas first, then used them as an import for the new H1 proof and its audit in a second clean directory. The public script rebuilds all three files together. See [checks.txt](checks.txt). Reported axioms are contained in `propext`, `Classical.choice`, `Quot.sound`.
