# Ultra-core equivalence at fixed `0 < q < 1` (connectedness, 1-separator elimination, and 2-terminal blob reduction)

Liuning Peng (@Magicalliuning), with Antigravity (continuing OpenAI Codex's 2026-12-29 work in [`../four-arm`](../four-arm) and building on [`../strong-core`](../strong-core)). December 2026. Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

## Result

[`HubUltraCore.lean`](HubUltraCore.lean) strengthens `RC.Hub.core_iff` (from `../four-arm/HubCoreReduction.lean`) and `RC.Hub.strong_core_iff` (from `../strong-core/HubStrongCore.lean`) for **every** `0 < q < 1`, finite simple graph, and positive edge activities `z_e > 0`:

1. **Connectedness & irrelevant components** (`cov_zero_of_unreach_01`, `cov_zero_of_unreach_23`, `cov_zero_of_zero_sep_pairs`, `cov_zero_of_sep_pairs`, `drop_zero_sep_cov`, `drop_irrelevant_comp`):
   - Unreachable same-pair marks or separated pairs `{a 0, a 1}` vs `{a 2, a 3}` give covariance `0`.
   - Components disconnected from all four marks factor out strictly and are deleted.
2. **1-separator (cut-vertex) elimination** (`count_one_sep`, `one_sep_drop_cov`, `one_sep_zero_cov`, `one_sep_cross_cov`, `one_sep_move_3_eq`, `one_sep_move_3_cov`, `one_sep_reduce`):
   - Uses `three_point_cov_nonneg` (derived from `incident_bounds` in `../four-arm`).
   - A side with `0` strictly internal marks factors out and is deleted.
   - A side with `1` strictly internal mark either yields covariance `≥ 0` (if the cut vertex is marked, via 3-point correlation or pair separation) or strictly shrinks `|E|` by moving that mark onto the cut vertex.
   - A side with `2` strictly internal marks yields covariance `0` (same-pair split) or covariance `≥ 0` (cross-pair split, via 3-point correlation on each side).
3. **2-terminal unmarked blob reduction** (`count_two_sep_false`, `count_two_sep_true`, `μ_two_sep_expand`, `two_sep_reduce_zero`, `two_sep_reduce_edge`, `two_sep_reduce`):
   - Any subgraph `E₂` meeting `E₁` only at two distinct vertices `{u, v}` with all four marks in `S` (none in `T \ {u, v}`) is deleted if `twoSepM1 = 0`, or replaced by at most the single edge `s(u, v)` with positive effective weight `z_eff = M₁ / M₀` (merged as `z + z_eff + z * z_eff` when `s(u, v) ∈ E₁`), strictly shrinking `|E|` whenever `E₂ ∉ {∅, {s(u, v)}}`.
4. **Structural consequences & equivalence** (`ultra_core_unmarked_deg3`, `ultra_core_strong_core`, `ultra_core_marks_deg2`, `ultra_descend`, `ultra_core_witness`, `ultra_core_iff`, `strong_core_iff_ultra_core`):
   - Defines `UltraCore E a := NoCenter E a ∧ NoMarkEdges E a ∧ AllConnected E a ∧ NoOneSep E ∧ NoTwoTermBlob E a`.
   - `UltraCore` automatically implies `UnmarkedDeg3` (hence `StrongCore`) and degree `≥ 2` at every marked vertex (`ultra_core_marks_deg2`).
   - Strong induction on `|E|` yields `ultra_core_iff : OMA.S_random_cluster_connectivity_positive_correlation.Target.{u} ↔ UltraCoreTarget.{u}` and `strong_core_iff_ultra_core : StrongCoreTarget.{u} ↔ UltraCoreTarget.{u}`.

The full four-point conjecture (`Target`) remains **OPEN**. This package is a clean equivalence reduction (not a proof of `Target`) building on `../four-arm` and `../strong-core` (with upstream statement/definitions from `@rongou` / `@ajghergich` / `@rpinho`, component lemmas adapted from `@0thomas` R2 `#351913`, and incident/split-root theory following Lijia Liu, Zenodo 25419275).

## Verification

See [`checks.txt`](checks.txt) and the full raw log [`ultra-core-vm203-replay.log`](ultra-core-vm203-replay.log):
- Author build on `DESKTOP-3AICI8F` (Windows WSL Ubuntu-26.04, `cpu-13.lock`, Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`): exit `0`, 27/27 audited declarations depend only on `[propext, Classical.choice, Quot.sound]`.
- Independent cross-machine clean replay on VM-203 (`k3s-compute`, `cpu-3.lock`, Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib manifest SHA-256 `1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03`, `-DwarningAsError=true`): exit `0` in `114s`, zero warnings/errors, all 27/27 audited declarations in [`HubUltraAudit.lean`](HubUltraAudit.lean) (and all 7/7 in `HubStrongAudit.lean`) depend only on `[propext, Classical.choice, Quot.sound]`.

To reproduce with a matching Lean 4.33.1 + Mathlib environment (`source env.sh` or equivalent), run `bash check.sh`.
