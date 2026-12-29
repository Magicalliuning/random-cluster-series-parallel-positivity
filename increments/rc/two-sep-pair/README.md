# Exact 2-separator same-pair gluing identity and upper/lower `Q₁` consequences

Liuning Peng (@Magicalliuning), with Antigravity (building on [`../four-arm`](../four-arm), [`../strong-core`](../strong-core), and [`../ultra-core`](../ultra-core)). December 2026. Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

## Result

[`HubTwoSepPair.lean`](HubTwoSepPair.lean) proves the exact 4-term covariance identity for gluing two graphs along a 2-vertex separator `{u, v}` when each test pair lies on one side (`a 0, a 1 ∈ T`, `a 2, a 3 ∈ S`), together with the conditional positivity criteria and the algebraic implication from `(upper, fstLower, sndLower)` bounds to the quartic mirror invariant `Q₁`:

1. **Exact 2-separator component & reachability formulas** (`count_two_sep_full`, `reach_two_sep_with_jump`):
   - `CC (A₁ ∪ A₂) + |V| = CC A₁ + CC A₂ + 1[CE u v A₁ ∧ CE u v A₂]`.
   - Reachability inside `S` equals `CE x y A₁ ∨ (CE u v A₂ ∧ Jump u v x y A₁)`.
2. **Exact 4-term same-pair gluing identity** (`two_sep_same_pair_eq`):
   - With `w₁ := readLaw E₁ z q ∅ u v (a 2) (a 3)` and `w₂ := readLaw E₂ z q ∅ (a 0) (a 1) u v`:
     `q^(2|V|) * cov(E) = w₁.J * w₁.Z * w₂.cov + w₂.J * w₂.Z * w₁.cov - (1 - q) * w₁.cov * w₂.cov - w₁.J * w₂.J * w₁.X * w₂.Y`.
3. **Conditional positivity under upper/lower bounds** (`two_sep_cov_nonneg_of_bounds`, `two_sep_same_pair_nonneg_of_bounds`):
   - Whenever `w₁, w₂` satisfy `cov ≥ 0`, `upper q ≥ 0`, `w₁.fstLower ≥ 0`, and `w₂.sndLower ≥ 0`, the glued graph satisfies `0 ≤ (baseLaw E z q a).cov`.
4. **Upper/lower bounds imply `Q₁ ≥ 0`** (`upper_fst_snd_implies_Q1`, `upper_fst_snd_implies_Q1_strict`, `upper_law_implies_sym_quartic_one`):
   - Pure algebraic implications showing that `(upper, fstLower, sndLower)` bounds directly force the quartic mirror criterion `Q₁ ≥ 0` (and its symmetric factorization when `w.X = w.Y`).

The full four-point conjecture (`Target`) remains **OPEN**. This package is a formally verified structural increment (not a proof of `Target`).

## Verification

See [`two-sep-pair-vm203-replay.log`](two-sep-pair-vm203-replay.log):
- Author build on `DESKTOP-3AICI8F` (Windows WSL Ubuntu-26.04, `cpu-5.lock`, Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, `-DwarningAsError=true`): exit `0`, 8/8 audited declarations depend only on `[propext, Classical.choice, Quot.sound]`.
- Independent cross-machine clean replay on VM-203 (`k3s-compute`, `cpu-1.lock`, Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib manifest SHA-256 `1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03`, `-DwarningAsError=true`): exit `0` in `122s`, zero warnings/errors, all 8/8 declarations in [`HubTwoSepPairAudit.lean`](HubTwoSepPairAudit.lean) depend only on `[propext, Classical.choice, Quot.sound]`.
