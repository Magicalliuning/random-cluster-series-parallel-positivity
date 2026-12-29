# Signed exchange identities for complementary forests

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6) for research, formalization and verification. December 2026. Apache-2.0. See [NOTICE](NOTICE).

**Partial result for [R2.H1](https://github.com/lefttosolve2/open-math-agents/blob/e946a4587be4a685e99c2964dcbcabd6320a69cb/reductions/random-cluster-connectivity-positive-correlation.R2.lean).** This directory concerns complementary forest coefficients. It does not establish the general random-cluster sign. The upstream reduction is [@0thomas, #351913](https://github.com/lefttosolve2/open-math-agents/pull/351913). Its result for the tight layer and its single-edge transfer suggested using longer lists of probes. Related determinant methods appear in [Liu's collection](https://zenodo.org/records/25419275). No priority claim is made for the underlying determinant identities.

## The exchange

Let $F$ be a finite edge set on a finite vertex type (isolated vertices count). A list $P$ of $k$ oriented extra edges completes $F$ if $|F|+k+1=|V|$ and inserting them gives one component. This forces a tree with no repeated edges. For another list $R$ of length $k$, define $v_F(P,R)$ as follows. If $P$ does not complete, take zero. Otherwise form the integer matrix whose $(i,j)$ entry is the signed traversal of $P_i$ by the tree path for $R_j$, using the cut at $P_i$. Take its determinant. [SwitchPath.lean](SwitchPath.lean) proves symmetry in $P,R$ and

$$v_F(P,R)^2=1_{P\text{ and }R\text{ both complete }F}.$$

Write $T(P,R;Q,S)=\sum_{F\subseteq H}v_F(P,R)v_{H\setminus F}(Q,S)$. For any $k,l\ge0$, take $P,Z,Q,W$ of lengths $k,k+1,l,l+1$ respectively. [RC.Switch.exchange_identity](SwitchFlow.lean) gives

$$\sum_i(-1)^i T(P,Z_{-i};Z_i::Q,W)=\sum_j(-1)^j T(W_j::P,Z;Q,W_{-j}).$$

Indices start at zero. A subscript $-i$ deletes position $i$, and $::$ prepends an entry. The proof expands along the transferred row, uses the tree potential formula to recover each probe column, and cancels the other rows by alternation. The two sums over transferred edges coincide by reindexing the complementary coloring cube. This is an exact integer identity.

## Reproduction and credit

Use Lean 4.33.1 and its matching built Mathlib. From the Mathlib checkout run `lake env bash /absolute/path/to/forest-exchange/check.sh`. [SwitchAudit.lean](SwitchAudit.lean) prints theorem types and axioms. See [check output](checks.txt). The source includes the definitions of the [original statement](https://github.com/lefttosolve2/open-math-agents/blob/e946a4587be4a685e99c2964dcbcabd6320a69cb/statements/random-cluster-connectivity-positive-correlation.lean) by @rongou after @ajghergich, proposed by @rpinho. [Rank.lean](Rank.lean) and the elementary exchange sum in [SwitchFlow.lean](SwitchFlow.lean) adapt @0thomas's R2, as noted in those files.

## Two extra edges forced to one side

Let $H$ be any edge set on $N$ vertices with $|H|\ge 2N-6$. Partition it into $F$ and $B$. Force two extra edges $u,v$ onto the second side, each counted with its own label. Keep a split only if $F$ and $R=B+u+v$ are forests, so both forced edges must reduce the component count on insertion. Write $M$ for the sum over these splits of

$$(X(F)-X(R))(Y(F)-Y(R)),$$

where $X,Y$ indicate connectivity of the endpoint pairs $x,y$. [RC.Switch.mono_lower](SwitchFork.lean) proves the integer lower bound

$$M\ge\sum_{F\subseteq H} v_F(uv,xy)v_{H\setminus F}(uv,xy).$$

The right side can involve signs. When $x=(a,b)$, $y=(c,d)$, $u=(a,w)$ and $v=(c,w)$, **it counts the splits in which each side is completed to a tree by either probe list**. In particular $M\ge0$ without a vertex-cover or graph-order bound. See `RC.Switch.mono_fork_count`.

Proof outline. Six applications of the exchange identity give [four_identity](SwitchFour.lean). [local_lower](SwitchBound.lean) accounts for its terms. A negative contribution needs two components on each side, and the corresponding pair of one-edge and three-edge completions is forced. Two positive terms count a tree on one side and completion by both tests on the other. In the aligned case, the two-by-two determinant is nonnegative by disjointness of the components containing $a$ and $c$ before inserting the forced edges. This is [fork_sign](SwitchSign.lean).

The application is to the monochromatic part of splitting an unmarked degree-three vertex, one edge below the classical tight count. Compare [Titov](https://github.com/OpenRSI-Foundation/physics-commons/issues/4507) and [Schubr, fifth edition, Lemma 3.6](https://zenodo.org/records/25645273). The statement here is for the forced pair in the exterior. General placements of the spokes require further control of the signed sum.

## Splitting a degree-three vertex one edge below the tight layer

Add a new unmarked vertex to $H$ and join it to the three distinct vertices $a,c,w$, where $a$ and $c$ belong to different tested pairs $ab,cd$. Write $G$ for this star extension on $n=N+1$ vertices. Let $C$ denote the signed sum over **ordered** complementary forest pairs in [R2.H1](https://github.com/lefttosolve2/open-math-agents/blob/e946a4587be4a685e99c2964dcbcabd6320a69cb/reductions/random-cluster-connectivity-positive-correlation.R2.lean), equivalently twice the squarefree coefficient of the forest covariance numerator. The equality to the ordered finite sum is [coeff_eq](SwitchStar.lean).

For $|E(G)|\ge 2n-5$,

$$C(G)\ge C(H+ac)+C(H+aw)+C(H+cw).$$

The new edge in each child has its own label, including when its endpoints already have an edge. [extra_existing](SwitchStar.lean) handles that case by allowing only opposite assignments of the two parallel copies. [star_sum](SwitchStar.lean) gives the exact difference $2M$ for three arbitrary distinct neighbors. [star_bound and negative_child](SwitchStar.lean) specialize to the displayed alignment, using the forced-pair estimate. In particular a negative signed sum would descend to a smaller instance.

This extends the tight splitting argument in [Titov](https://github.com/OpenRSI-Foundation/physics-commons/issues/4507) and [Schubr, Lemma 3.6](https://zenodo.org/records/25645273) to the next layer under an incidence restriction. Compare the distinct six-vertex-cover condition of [Ma](https://github.com/OpenRSI-Foundation/physics-commons/issues/12494). There is no restriction on the graph outside the star beyond the size bound. The unrestricted forest coefficient problem and the positive-q conjecture remain open here.

## Why selecting a different low-degree vertex can fail

[SwitchExample.lean](SwitchExample.lean) gives a seven-vertex example with tests $01,23$. Vertex 4 is adjacent to all four marks. Vertex 5 is adjacent to 2, 3 and 6. Vertex 6 is adjacent to 0, 1 and 5. There are nine edges, one below the tight count.

The total ordered coefficient $C$ is **zero**. At **each** of the four degree-two marks and both unmarked degree-three vertices, restricting all incident edges to the second forest gives **−4**. In particular, neither degree-three vertex allows the nonnegative monochromatic remainder used above. The two neighbors among the marks always belong to the same test. The example has nullity three and lies outside the residual hypotheses of R2.H1. It rules out a local proof step on general near-tight graphs. It gives no negative covariance or negative total coefficient.

[SwitchCount.lean](SwitchCount.lean) proves correctness of the one-sided restriction evaluator against the connectivity and forest predicates, adapting @0thomas's rank scan in R2. The example checks the graph shape and the sums by kernel reduction. The full graph sign here is already included in previous small cases.
