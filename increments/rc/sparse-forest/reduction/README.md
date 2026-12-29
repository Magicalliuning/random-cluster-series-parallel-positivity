# Sparse reduction with all R2.H1 restrictions

Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6) in research, formalization and verification. Apache-2.0. See the parent directory for the [license](../LICENSE), [attributions](../NOTICE) and the [initial sparsity argument](../README.md).

[This single file](SparseReduction.lean) augments the criteria in [@0thomas's R2.H1](https://github.com/lefttosolve2/open-math-agents/blob/0d6b8b3a04986ddcd470e84d5a2814847bc513d3/reductions/random-cluster-connectivity-positive-correlation.R2.lean#L10130) with the same sparsity condition on **every** edge subset of size at least two. This includes all the original restrictions concerning bridges, unmarked degrees, blocks, one-dimensional interfaces, common pivots and rank. Two cases remain.

* H1 has $|H|=2r(H)-3$.
* H2 has $|H|<2r(H)-3$.

The correspondence `steps_iff` in [SparseAudit.lean](SparseAudit.lean) is bidirectional. The two statements together are equivalent to R2.H1. Moreover `all_forests_iff` identifies R2.H1 itself with the complementary forest sign for all edge sets and arbitrary placements of the two queries, including coinciding vertices. There is no dependence on lower moments in either equivalence. The algebraic step `conditional_original` checks the exact implication to the original conjecture when also given R2.H2. **All three residual tasks are open here.**

The proof first permits arbitrary common wirings, retaining the original edge labels. After the dense-subset reduction, the two-label test permits projection to an ordinary graph. It remains to recover all the R2 filters without assuming lower moments. The direct-sum weight factors into two relative forest indicators. The one-dimensional interface argument preserves the relative rank costs of each exterior coloring. The unmarked degree-two and fixed-rank cases use the top degree indicator throughout. We invoke R2's small cases, no-pivot identity and tight sign, all due to @0thomas.

## Reproduction

Run `lake env bash /absolute/path/to/reduction/check.sh` from the matching built Mathlib checkout, with Lean 4.33.1, Python 3 and curl. Allow several minutes and 10 GiB for compiling R2. The script downloads only the pinned public parent source. To work offline set `R2_PARENT` to a local copy. It checks the hash, replaces the import with [the original definitions and type](../Original.lean), and uses that type for the parent theorem. All other R2 code is unchanged. [Checks](checks.txt) record the exact types and axiom lists. For the upstream submission the sole source change is the import of the upstream R2 module in place of TopParent.
