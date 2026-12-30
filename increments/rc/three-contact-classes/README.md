# Two unrestricted-order classes and an eight-vertex test

Liuning Peng [@Magicalliuning](https://github.com/Magicalliuning), with OpenAI Codex (GPT-6) assisting research, Lean formalization and verification. December 2026. Apache-2.0.

**Prior work.** [Liuning Peng's 12 December note, Corollary 2](https://gist.github.com/Magicalliuning/c77dc85412d5c822276663fd6b92236f) treats the case where every unmarked component misses a mark, with a stronger bound and attribution to earlier desk work. [@0thomas in R2](https://github.com/lefttosolve2/open-math-agents/blob/6b7e216c9d265b6ce3ea7f5725f55e6253f9546e/reductions/random-cluster-connectivity-positive-correlation.R2.lean#L6682-L6702) already formalized the sign-preserving attachment in Lean. The first class here also permits components of order one or two that hit all four marks. The proof uses the existing dumbbell extension for those components.

## Theorems

All statements concern finite simple graphs, arbitrary positive activities on the actual edges, four distinct marks, and $0<q<1$. The events are $a\leftrightarrow b$ and $c\leftrightarrow d$.

* [sparse_interior_correlation](HubTripleSparse.lean) proves positive correlation in the weak sense whenever every component of the unmarked graph with at least three vertices misses at least one mark. A different mark may be missing for each component. Arbitrarily many components of order one or two touching all four marks are allowed. The proof first removes the pieces missing a mark, then uses the existing star and dumbbell comparisons.
* [apex](HubApex.lean) allows the fourth mark $d$ to have at most one neighbour $v$ outside the marks, with $v$ itself unmarked. First remove the edges among the marks and then those incident with $d$. It suffices to satisfy the first condition with marks $a,b,c,v$. In particular [apex_cover](HubApex.lean) applies when every edge between two unmarked vertices has $v$ as an endpoint.
* [guo_connections](HubApex.lean) applies this last criterion to the eight-vertex, seventeen-edge topology of [Heng Guo's Hexagon submission, (1.4) and Theorem 1.1](https://hexagonmath.org/2611.01368v1). Use vertex order $u_1,u_2,u_3,w_1,w_2,w_3,x,y$. For **every subgraph** on these vertices with edges from that list, the two vertex connections $u_1\leftrightarrow u_2$ and $x\leftrightarrow y$ have nonnegative covariance. Both tested edges may be present or absent. Here $v=u_3$ and $d=x$. The source studies the probability of the two edges being open. Its counterexample to edge negative correlation is compatible with the result proved here.

These results leave unrestricted [Conjecture 6.3](https://arxiv.org/html/2610.00549v1#S6) open. They do not settle all choices of four marks on every eight-vertex graph.

## Reproduction

The [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/597b54b044a3ce0be34fb7a8b2670a4e74845080/statements/random-cluster-connectivity-positive-correlation.lean) was proposed by @rpinho and formalized by @rongou following @ajghergich. [Original.lean](../four-arm/Original.lean) keeps the exact proposition without assuming the conclusion. The proof uses the [four-contact deletion theorem](../contact-core), [pruning lemmas](../support-pruning) and their dependencies by Liuning Peng with Codex and Antigravity assistance, including adaptations of @0thomas's R2 and arguments in [Lijia Liu's reports](https://zenodo.org/records/25419275). See [dependency snapshot](https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/91934badb4f88e1577a682bdc008693855cf37fb/increments/rc).

In a built matching Mathlib environment for Lean 4.33.1 run `lake env bash /path/to/three-contact-classes/check.sh`. The default verifies the hashes and rebuilds the entire local import chain. The recorded author check rebuilt the new files in a fresh directory using precompiled dependencies, corresponding to `--reuse` with those modules on LEAN_PATH. [checks.txt](checks.txt) contains type and axiom checks. The only axioms reported are from `propext`, `Classical.choice`, `Quot.sound`. No platform acceptance is implied.
