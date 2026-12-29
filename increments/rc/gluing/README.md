# Entropy and boundary data for random-cluster connections

Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6) in research, formalization and verification. December 2026. Apache-2.0. See [NOTICE](NOTICE).

## A test for proposed gluing rules

Use a star on vertices $0,1,2,3,4$ with center 4. The tests are $01,23$. The left piece contains the arm to 2 and optionally the arm to 0, controlled by a fair bit $t$. The right piece contains the arm to 1 and optionally the arm to 3. Compare two trial laws. In the first the right optional arm is controlled by $t$, and in the second by $1-t$.

[GridStar.lean](GridStar.lean) proves the following statements against the actual reachability and component-count definitions.

* Each piece has the same marginal law under the two choices. Every edge mean is unchanged. Both expected component counts are 2.
* The input bit is recoverable. For **every** input mass function the two choices have identical successive conditional entropy charges.
* For the fair bit the connection covariances are respectively $1/4$ and $-1/4$.
* Pair the two opposite input values in random order. Even the ordered pair of restrictions to either piece has the same distribution in the two schemes. Every edge total and the sum of the two component counts agree pointwise. The successive charges still agree. The product of differences of connection indicators is always $+1$ in the first scheme and $-1$ in the second.

These trial laws need not be random-cluster laws. The observation tests what statistics determine the result of gluing. It gives **no counterexample** to the positive-correlation conjecture. It shows why preserving just the local marginal laws and conditional entropy charges is insufficient. The joint distribution of boundary states can distinguish the two schemes.

## Scope and verification

[GridProtocol.lean](GridProtocol.lean) adapts OpenAI's [Protocol.charge](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean) definitions. The test uses invariance of the prefix equality classes under an output inversion. No application of the [Full grid inequality](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L33634-L33682) or its arithmetic hypotheses is claimed. The logarithms here are natural.

The entropy-transfer base is [the earlier Lean package](../entropy). Its original graph definitions come from the [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/0d6b8b3a04986ddcd470e84d5a2814847bc513d3/statements/random-cluster-connectivity-positive-correlation.lean) by @rongou after @ajghergich, proposed by @rpinho. Rank lemmas adapt [@0thomas's R2](https://github.com/lefttosolve2/open-math-agents/pull/351913). Reproduce with Lean 4.33.1 and matching built Mathlib, via `lake env bash /absolute/path/to/gluing/check.sh`. See [types and axioms](checks.txt).
