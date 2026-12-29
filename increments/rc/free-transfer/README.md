# Entropy transfer without crossing configurations

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6) for research, implementation and checks. December 2026. Apache-2.0, see [NOTICE](NOTICE).

[RC.free_iff](FreeTransfer.lean) gives a strictly more restrictive output rule for the [entropy formulation](../entropy/README.md). The new all-graphs statement is equivalent to [the original four-point problem](https://github.com/lefttosolve2/open-math-agents/blob/e946a4587be4a685e99c2964dcbcabd6320a69cb/statements/random-cluster-connectivity-positive-correlation.lean). It remains open.

Let $X$ and $Y$ test two disjoint pairs $ab,cd$ for connectivity. The source family is $10\times01$ as before. The first output configuration must realize both connections. In the second output, **inserting $ab$ and then $cd$ must decrease the component count by two**. This omits the crossing cases where the two probes would join the same two distinct components.

For every input law require an output law with the same total expected number of uses of each edge, no greater expected total component count and no smaller Shannon entropy. No graph activities or cluster parameter appear in this condition.

* On a single marked graph the condition is equivalent to $C\ge LJ$ for every admissible parameter choice. Here $C=LZ-PS$ is the covariance numerator, $J$ is the crossing mass and $Z,P,S,L$ denote total, first, second and joint masses. This follows from [Gibbs duality](../entropy/Dual.lean) and splitting off the crossings.
* The universal converse uses the [mirror criterion](../mirror/README.md). Its endpoint quartic is $(C-LJ)[2J(Z+J)-(1-q)(C+JL)]-J^2(P-S)^2$. When $C<LJ$ the bracket is positive, so the quartic is negative. Some finite mirror construction then violates the original sign. This implication can change the graph.
* [RC.free_repair](FreeMass.lean) proves the point-mass assertion. The donor misses one query even after the other has already been satisfied. Passing to a subset that fails both therefore cannot leave a crossing.
* [RC.free_fiber_power](FreeMass.lean) proves the same simultaneous power bound as before with the smaller target family. The generalized [RC.fiber_power_with](../entropy/Mass.lean) uses closure under deletion and the donor restriction. Its exponent and factor still leave a gap.

Keep the sibling directories `entropy` and `mirror` from the same commit. From a built Mathlib checkout for Lean 4.33.1, run `lake env bash /absolute/path/to/free-transfer/check.sh`. [FreeAudit.lean](FreeAudit.lean) checks the statement type and axioms. See [check output](checks.txt). Upstream credits including @rongou, @ajghergich, @0thomas and the two-port work are recorded in the sibling packages.
