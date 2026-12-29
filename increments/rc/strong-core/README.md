# Strengthened core equivalence at fixed `0 < q < 1` (no mark-mark edges, unmarked degree ≥ 3, no terminal-only centers)

Liuning Peng (@Magicalliuning), with Antigravity (continuing OpenAI Codex's 2026-12-29 work in [`../four-arm`](../four-arm)). December 2026. Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

## Result

[`HubStrongCore.lean`](HubStrongCore.lean) strengthens `RC.Hub.core_iff` (from `../four-arm/HubCoreReduction.lean`) for **every** `0 < q < 1`, finite simple graph, and positive edge activities `z_e > 0`:

1. **`mark_edge_same_01` / `mark_edge_cross_02` / `mark_edge_any`**: Adding **any** edge between two of the four marked vertices `{a 0, a 1, a 2, a 3}` — whether same-query (`ab`, `cd`) or cross-query (`ac`, `ad`, `bc`, `bd`) — preserves `0 ≤ (baseLaw E z q a).cov` at the same `q` and remaining weights.
   - Same-query edges use the exact identity `phi (w00 q z) (w03 q z) = q * (w00 q z).cov + (D + V) * J ≥ 0` and `(w03 q z).cov = 0`.
   - Cross-query edges use `HubFaces.faces.ca`, `HubFaces.faces.ag` (`0 ≤ phi (w00 q z) (w05 q z)`), and `HubFaces.faces.cg` (`0 ≤ (w05 q z).cov`).
   - All 6 unordered pairs follow from the symmetries `swap01`, `swap23`, and `swapPairs`.
2. **`deg1_cov`**: Deleting an unmarked vertex of degree 1 scales `baseLaw` by `(q + z_e) / q > 0`, preserving the covariance sign.
3. **`series_between`**: Suppressing an unmarked vertex `v` of degree 2 (with distinct neighbors `u ≠ w`) replaces `{vu, vw}` by `uw` with positive effective weight `z' = z₁ z₂ / (q + z₁ + z₂)` (or merged parallel weight `z₀ + z' + z₀ z'` when `uw` is already present), scaling `baseLaw` by `(q + z₁ + z₂) / q > 0`.
4. **`strong_core_witness` and `strong_core_iff`**: Strong induction on `|E|` proves `Target ↔ StrongCoreTarget`, where `StrongCore` requires simultaneously:
   - `NoCenter`: every nonisolated unmarked vertex has at least one unmarked neighbor;
   - `NoMarkEdges`: `{a 0, a 1, a 2, a 3}` is an independent set;
   - `UnmarkedDeg3`: every nonisolated unmarked vertex has degree at least 3.

The full four-point conjecture (`Target`) remains **OPEN**. This package is a clean equivalence reduction building on `../four-arm` (with upstream statement/definitions from `@rongou` / `@ajghergich` / `@rpinho`, component lemmas adapted from `@0thomas` R2 `#351913`, and incident/split-root theory following Lijia Liu, Zenodo 25419275).

## Verification

See [`checks.txt`](checks.txt) (Lean 4.33.1, Mathlib manifest SHA-256 `1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03`, `-DwarningAsError=true`, clean rebuild). All audited declarations depend only on `[propext, Classical.choice, Quot.sound]`.

An independent cross-machine clean replay on `DESKTOP-3AICI8F` (Windows WSL, `cpu-22.lock`, Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, `REPLAY_EXIT=0`, 7/7 audited declarations depending only on `[propext, Classical.choice, Quot.sound]`) is archived in [`strong-core-windows-replay.log`](strong-core-windows-replay.log).

To reproduce with a matching Lean 4.33.1 + Mathlib environment (`source env.sh` or equivalent), run `bash check.sh`.
