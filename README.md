# All-Coefficient Positive Association of the Random-Cluster Model on Series-Parallel Multigraphs

Author: **Liuning Peng** ([ORCID 0009-0004-2819-1782](https://orcid.org/0009-0004-2819-1782))

## Summary

We prove **all-coefficient $(q, \mathbf{z})$ positive association** for the random-cluster connectivity difference polynomial $D(H; a, b; c, d)(q, \mathbf{z}) \in \mathbb{Z}_{\ge 0}[q, \mathbf{z}]$ on **every finite series-parallel multigraph** ($K_4$-minor-free, $\mathrm{tw}(H) \le 2$, allowing parallel edges, self-loops, disconnected graphs, disjoint 4-terminal tuples $(a,b;c,d)$, and common-endpoint 3-terminal tuples $(a,b;a,d)$). In particular, positive correlation holds for all $q > 0$ and all nonnegative edge weights (extending beyond the classical $q \ge 1$ FKG regime), and specializes to the arboreal gas limit.

We also document a **sharp treewidth transition at $\mathrm{tw} = 3$**: the explicit 6-vertex, 12-edge graph `L[2,2,2,2]` has $q$-polynomial coefficients `[1, 10, 31, 22, -20, 16]` (negative coefficient $d_4 = -20$), whereas deleting any single edge restores all-coefficient nonnegativity (`[1, 7, 12, 0, 4]`). *(The general pointwise conjecture for arbitrary $\mathrm{tw} \ge 3$ graphs at $0 < q < 1$ remains OPEN.)*

Key algebraic ingredient: the quadratic form $Q(a,b,g,d) = a^2 + b^2 - g^2 - d^2$ is strictly **copositive-bilinear** on $\mathcal{K} = \{a,b,g,d \ge 0 : g \le a,\, d \le a,\, g+d \le a+b\}$ (yet lies outside $\mathrm{Cone}(\mathcal{K}^* \otimes \mathcal{K}^*)$), yielding a one-line exact $91 \times 91$ proof of $K_{\mathrm{PLP}} - K_P \succeq 0$ (`0/8,281` residual). Combined with exact SPQR terminal reduction and 8 zero-float JSON certificates (`409,412` B total, including the diagonal cross-pair certificates `SS_diag` and `SPS_diag`), the entire proof verifies in under 10 seconds with zero floating-point arithmetic.

## Contents

- `paper/main.pdf`, `paper/main.tex` — Complete manuscript (21 pages)
- `code/` — Pure-integer verifier `verify_conjecture_b_certificate.py`, 11 helper modules, `certs/` (7 original JSON certificates, `407,294` B), `certs_supp/ss_diag_certs.json` (`2,118` B, closing the diagonal `(S,S)` cross-pair orientation), `ast_zero_float_audit.py`, `audit_supplements.py`, and `CORE_SHA256SUMS.txt`
- `reproduce.sh` — Fail-closed one-command zero-float reproduction script (`~7 s`, `< 60 MB` RAM)

## Reproduction

```bash
./reproduce.sh
```

Verifies `CORE_SHA256SUMS.txt`, runs the strict AST/JSON zero-float audit, executes all `10/10` certificate suites (`16/16` tamper tests caught), and runs supplemental checks `S1`–`S8` (`2/2` extra tamper tests caught), printing `REPRODUCE_ALL_OK`.

## AI-Assistance Disclosure

AI assistants were used during exploration, certificate discovery, LaTeX drafting, and independent cold-start adversarial review (which caught and closed the missing diagonal `(S,S)` cross-pair orientation `SS_diag`/`SPS_diag`). All mathematical claims are backed by analytic proofs and zero-float exact integer/rational verification. No AI system is credited as an author.

## License

MIT License — see `LICENSE`.

## 2026-12-27 Progress Update: `R3.H3` Positive-Correlation Checks (`r3h3_progress_20261227/`)

Parent subproblem `random-cluster-connectivity-positive-correlation.R3.H3` remains **OPEN** (no negative-covariance counterexample found; `R1` was previously merged in OMA PR `#349549`). Added reports, source code, and `SHA256SUMS` (large data tables `> 45 MB` omitted from Git):
- 61 deduplicated graphs, 43,723,533 distinct endpoint pairs, 781 rational grid points (13.33 billion strictly positive terms; 20.82 billion undecided);
- 57 graphs (including Tutte–Coxeter) verified all-coefficient non-negative ($q \ge 0, t > 0$);
- Gray, Harries, Foster, and the 126-vertex generalized hexagon incidence graph strictly positive on $0 \le q \le 1,\; 0 < t \le 0.205334$.

The [results](r3h3_progress_20261227/docs/RESULT.md) distinguish coefficient certificates, interval bounds and individual grid evaluations. A graph count or a finite grid does not settle the uniform quantifiers in R3.H3. The [2,103-entry manifest](r3h3_progress_20261227/SHA256SUMS) records the complete offline dataset, including tables and logs omitted from Git.

Check the files distributed in this update with `(cd r3h3_progress_20261227 && shasum -a 256 -c SHA256SUMS.txt)`.
