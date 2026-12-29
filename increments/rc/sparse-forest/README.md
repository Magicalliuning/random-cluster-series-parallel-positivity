# A sparsity reduction for complementary forest coefficients

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6) assisting research, formalization and verification. December 2026. Apache-2.0, see [NOTICE](NOTICE).

## Result

Write $r(P)=n-k(P)$, with isolated vertices included in the component count $k$. For two arbitrary connectivity indicators $X,Y$ on $n$ vertices, let

$$ C(H)=\sum_{R\sqcup B=H\,;\ R,B\ {\rm forests}}(X(R)-X(B))(Y(R)-Y(B)). $$

[TopSparse.lean](TopSparse.lean), theorem `sparse_iff`, proves **equivalence** between universal nonnegativity of $C$ and nonnegativity on graphs satisfying

$$|P|+2\le 2r(P)\quad\text{for every }P\subseteq H\text{ with }|P|\ge 2.$$

The condition applies to every part, even if it contains tested vertices or meets many other vertices. In particular it excludes triangles. The order, component count, and placements of the tested pairs are unrestricted. [TopAudit.lean](TopAudit.lean) includes a corollary for the exact upstream R2.H1. The universal coefficient assertion is a sufficient part of one route to the random-cluster conjecture. A negative coefficient alone would not refute that conjecture.

## Proof

Work with free labels and an arbitrary common wiring $I$. For a pair of wirings $I,J$ count only assignments with total rank gain equal to the number of assigned labels. This imposes independence separately after each wiring. Take a violating part $P$ with at least two labels and $|P|\ge 2r_I(P)-1$. Here $r_I(P)=k(I)-k(I\cup P)$. Condition on a coloring of $P$. A surviving split has total rank deficit at most one in the two copies of $P$. One color spans $P$ over $I$. The other spans it or needs a single extra edge.

In the first case the exterior sees a common wiring. In the second, use the smaller span as common wiring and retain one label of $P$ closing the missing rank. Summing over the two colors of that label counts twice the required conditional sum by symmetry. Both operations decrease the number of free labels. This proves [dense_reduction](TopDense.lean). At a sparse leaf, the two-label condition guarantees that projection through the common wiring does not identify distinct free labels. The proof returns to the ordinary, unlabelled edge set by numbering the wired components.

## Verification and provenance

Run `lake env bash /absolute/path/to/sparse-forest/check.sh` from a Lean 4.33.1 checkout of the matching built Mathlib. The script uses a fresh output directory. [Checks](checks.txt) include types and axiom reports. The package uses definitions from the [original statement](https://github.com/lefttosolve2/open-math-agents/blob/0d6b8b3a04986ddcd470e84d5a2814847bc513d3/statements/random-cluster-connectivity-positive-correlation.lean) by @rongou after @ajghergich, proposed by @rpinho. [TopSupport.lean](TopSupport.lean) includes component, contraction and sum lemmas and the hypotheses from [@0thomas's R2](https://github.com/lefttosolve2/open-math-agents/pull/351913), with imports adapted. Its one-dimensional interface argument motivated the one-extra-edge construction. Compare also [Schubr, fifth edition, Lemma 3.4](https://zenodo.org/records/25645273), on parallel copies and local forest reductions. No priority claim.
