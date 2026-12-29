# An integer certificate for the four-arm coefficient, 0 < q < 1

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6) assisting research, formalization and verification. December 2026. Apache-2.0. See [NOTICE](NOTICE).

## The statement proved here

The starting point is the four-arm addition in [Lijia Liu's reports, 19 December 2026](https://doi.org/10.5281/zenodo.25419275), specifically *Connectivity below one: four-arm additions and a forest boundary determinant*, §1, equation (1). The related extremal report gives the reduction to that coefficient. The split-root report supplies strengthened incident comparisons. Liu's endpoint proof for the four-arm coefficient on arbitrary bases concerns unrooted forests. The result in this directory is an algebraic implication for the full **open** interval, with explicit inequalities on the input table.

Write $z_0,\ldots,z_{14}$ for nonnegative four-terminal masses in restricted growth order

```
0000 0001 0010 0011 0012 0100 0101 0102 0110 0111 0112 0120 0121 0122 0123
```

Require $z_{14}>0$. In the table $M_S$ the terminals of $S$ are identified. A partition in which $k$ blocks meet $S$ acquires multiplier $q^{|S|-k}$. Empty or singleton $S$ leaves the law unchanged. For queries $01,23$ write $D,U,V,W$ for the masses of neither, only the first, only the second, and both. Let $J$ count the part of $D$ on which wiring the first pair creates the second connection. Set $Z=D+U+V+W$ and $C=DW-UV$.

The [Lean definition of the hypotheses](HubForms.lean) uses $C\ge 0$ on the original table and incident comparisons

$$ (1-q)C\le JZ,\qquad (U+W)J\le C,\qquad (V+W)J\le C. $$

Only the listed instances in `Admissible` are used, with the eight relabellings that preserve the two tests as an unordered pair. The incident tests are $01,02$ or $02,03$ on the base, or $01,02$ after wiring $03,13$ or $23$. The comparisons never assume a response sign for a disjoint pair.

For $\Phi(M,N)=D_M W_N+D_N W_M-U_M V_N-U_N V_M$ the [theorem fourArm_nonneg](HubDual.lean) gives

$$ B=\sum_{\{S,S^c\}}\Phi(M_S,M_{S^c})\ge 0. $$

The sum uses each complementary pair once. This is the coefficient of the product of four distinct new reduced arm activities in the covariance numerator. The theorem applies to abstract tables. The graph interpretation here follows Liu's formulas. At this stage the Lean theorem takes the incident comparisons as hypotheses. It does not prove the original conjecture or the signs of the other coefficients.

## How to check it

Use Lean 4.33.1 and a built matching Mathlib checkout. Run `lake env bash /absolute/path/to/four-arm/check.sh`. [Checks](checks.txt) include statement and axiom output. No optimizer or numerical package is needed for verification.

* Substitute $t=q/(1-q)$. [HubMajor](HubMajor.lean) and [HubMinor](HubMinor.lean) prove the cleared polynomial identities by ring normalization.
* [HubData](HubData.lean) contains 400 nonnegative integer multiplier terms. A finite linear program suggested the support and an integer feasibility problem adjusted the coefficients. The proof checks the final integers exactly. The goal multiplier includes $89z_{14}^2$ for each symmetry.
* Multiply by the quadratic multipliers and sum over the eight symmetries. The result is a polynomial of degree four in the masses and degree at most four in $t$. Assigning integer labels to the 15 variables makes every unordered fourfold sum distinct. [HubLookup](HubLookup.lean) checks the decoding table by kernel reduction, including repeated indices. [HubDecode](HubDecode.lean) proves that this recovers the correct real monomial.
* A digit at index $5s+j$ represents label sum $s$ and exponent $j$ of $t$. The two sides of the packed comparison use 30-bit digits. Each side has strictly less than $2^{29}$ at every digit. The high-bit mask thus tests all coefficient inequalities without borrow. [HubRadix](HubRadix.lean) adapts the arithmetic proof of [@0thomas, R2, #351913](https://github.com/lefttosolve2/open-math-agents/pull/351913). [HubReflect](HubReflect.lean) connects the integer test to the real polynomial. Finally [HubDual](HubDual.lean) verifies the symmetry, signs of the multipliers and the strict contradiction for a negative $B$.

All mathematical inputs to this calculation are present in the Lean sources. No priority claim is made.

## Incident bounds on arbitrary finite graphs

[HubIncident.lean](HubIncident.lean) and [HubLaws.lean](HubLaws.lean) give an independent formalization of the incident comparisons used above. The mathematical credit belongs to **Lijia Liu**, *Connectivity below one: splitting a root and attaching an arbitrary three-terminal graph*, Corollaries 2–3 in the [collection of reports](https://doi.org/10.5281/zenodo.25419275). [HubBackground.lean](HubBackground.lean) adapts selected lemmas of [@0thomas's R2](https://github.com/lefttosolve2/open-math-agents/pull/351913), with the [original definitions](Original.lean) by @rongou after @ajghergich.

For every finite graph with nonnegative edge weights and any fixed wiring $I$, `split_root` proves that conditioning on $a\leftrightarrow b$ gives at least the probability of $a\leftrightarrow c$ obtained by wiring $a,b$. The statement uses cross multiplication, so it includes impossible events. To see the induction, expose an edge incident to the current class of $a$. The relative mass of the conditioning event compared with the wired total increases from the deletion to the contraction branch. The probability of the second test under wiring also increases. Multiplying the two aligned comparisons gives the induction step. The proof uses the incident response inequality in both backgrounds.

The theorem `incident_bounds` proves all three inequalities for overlapping tests, with the exact joint-bridge event defined by inserting the first test. Extra edges in the wiring are forced, with the original configuration labels retained. The table-level comparison and these graph inequalities are separate Lean results at this stage.

## The four-arm comparison for actual graph sums

[RC.Hub.graphCoeff_nonneg](HubGraph.lean) connects the certificate to a **finite simple graph of arbitrary order**. Fix four distinct marks, positive edge activities and $0<q<1$. Assume only the original correlation inequality for these marks on the old graph at these same parameters. Then $B$ defined using the actual wired partition sums is nonnegative.

Here a wiring list $L$ forces the indicated terminal identifications and multiplies the resulting table by $q^{|L|}$. We use raw random-cluster mass on the old vertex set throughout. This convention leaves the all-separate contribution unchanged. [HubPartition](HubPartition.lean) proves that restricted growth labels capture the exact reachable partition, including all eight symmetries. [HubWire](HubWire.lean) tracks every change of component count and both tests under wiring. [HubRows](HubRows.lean) checks the explicit formulas used in the certificate against these operations. [HubGraph](HubGraph.lean) obtains the three incident comparisons and the base sign directly from the old graph. In particular, no hypotheses about abstract admissibility remain in `graphCoeff_nonneg`.

This result is about the mixed squarefree term expressed through wired sums. It does not require an edge-response sign for disjoint pairs. The extension to the entire enlarged graph also requires identifying its full numerator and controlling the other terms.

## All arm multiplicities

[HubAll.lean](HubAll.lean) checks all 81 exponent vectors of the four arm variables. [HubExpand.lean](HubExpand.lean) checks that the resulting polynomial is exactly $DW-UV$ for the sum over arm subsets, with the wired tables and reduced activity monomials above. In particular `arm_nonneg` applies to every nonnegative vector of reduced arm activities under the same table hypotheses, with no lower bound on $q$ beyond positivity.

The noncentral terms use Lijia Liu's polarization, mixed-link and real-copy arguments from *Connectivity below one: an extremal sign rule and the four-arm obstruction*, §§4–5, in the [December reports](https://doi.org/10.5281/zenodo.25419275). [HubMix](HubMix.lean) bounds the mixed term of two cross links meeting at a mark, [HubFaces](HubFaces.lean) derives the hypotheses for this estimate from the table comparisons and [HubCopies](HubCopies.lean) accounts for repeated arms. The all-ones vector uses the separate integer certificate of `fourArm_nonneg`. The identification with a graph containing a new center is a separate bookkeeping step.

## Graph extension and the resulting equivalence

**The four-arm extension holds for every finite simple base graph and every $0<q<1$.** Fix four distinct marks and the edge activities. If the two connection events have nonnegative covariance, one may attach a new unmarked center with any nonnegative arm activities to any subset of the marks, including all four. The covariance stays nonnegative. The graph statements use positive weights on present edges. A missing arm represents weight zero. The common vertex set includes the center as an isolated vertex before insertion.

* [HubIsolate](HubIsolate.lean) and [HubStarSum](HubStarSum.lean) relate a nonempty set of open arms to wiring all of their neighbors, with an exact component-count shift of one. The empty set retains the isolated vertex. For raw arm activities $z_{vi}$ this gives the 16-term sum with reduced arm activities $z_{vi}/q$.
* [HubExtension](HubExtension.lean) proves the numerator identity `star_identity` and the graph theorem `four_star`. The only sign assumption concerns the old graph with these same marks and fields.
* [HubCoreReduction](HubCoreReduction.lean) proves `many_stars` for any finite set of centers whose neighbors are all marks. It also proves `core_witness` and `core_iff`. The original conjecture is **equivalent** to its restriction to graphs where each nonisolated unmarked vertex has an unmarked neighbor. A failure descends to a subgraph at the same parameters and marks. The reverse implication is by restricting a universal statement.

The residual class, in particular components with internal unmarked edges touching all four marks, remains open. The earlier [R2](https://github.com/lefttosolve2/open-math-agents/pull/351913) `correlation_restore_stars` requires a missing arm at each center. Its vertex-cover theorem already treats many full stars when the outside has no internal edges. Here only the added centers are restricted. This extends the positive-q coefficient analysis of [Lijia Liu](https://doi.org/10.5281/zenodo.25419275) using the integer certificate above. No claim of the full four-point conjecture or of priority.
