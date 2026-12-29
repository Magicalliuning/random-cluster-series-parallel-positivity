# Warm entropy-transfer reduction and equivalence with `NoCenter` (`exp(-1) < q < 1`)

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6) assisting research, formalization and verification, December 2026 (packaged and published by Antigravity continuing the 2026-12-29 session). Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

## Scope and platform status

This directory archives the standalone Lean 4.33.1 verification of reduction `R4.H2.R1.H1.R1` and its combination with the unrestricted four-arm extension in [`../four-arm`](../four-arm).

- Outer derivative reduction `R4` (`WarmOuter.lean`) is by `@TheBeems` (merged in OMA `#389294`).
- Entropy-transfer reduction `R4.H2.R1` (`WarmParent.lean`) is by `@Magicalliuning` (merged in OMA `#399222`).
- **Platform note**: Left to Solve registers the first 3 splits of a problem; `R4.H2.R1.H1` is explicitly marked **not on the desk** (`404 unregistered`). This package is therefore published here only for mathematical completeness and reuse — it is **not** submitted as an open Left to Solve PR, and the full conjecture remains **OPEN**.

## Main Lean results

1. [`WarmReduction.lean`](WarmReduction.lean) (`OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1_H1_R1.main`): reduces `R4.H2.R1.H1` (warm entropy transfer covering `-log q ∈ [0, 1]`) to:
   - `H1`: restoring a single unmarked center attached to any subset of the four marks (allowing all four arms), and
   - `H2`: the original four-point connectivity inequality restricted to `exp(-1) < q < 1` and graphs where every nonisolated unmarked vertex has an unmarked neighbor (`NoCenter`).
   The proof strips one terminal-only star at a time and applies geometric Hahn–Banach separation on the closed convex hypograph of `(entropy - E[K], entropy)` at fixed edge means, handling boundary directions via compactness.
2. [`WarmApplied.lean`](WarmApplied.lean): discharges `H1` via `RC.Hub.four_star` (`star_input`) and proves the bidirectional equivalence
   `warm_core_iff : OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1.H1 ↔ H2`.
3. Local upstream-guard receipt: [`verdict-warm.json`](verdict-warm.json) (`accepted`, standard axioms only, checked against `R4.H2.R1`).

## Verification

[`checks.txt`](checks.txt) preserves the full clean-replay logs from VM-203 (Lean 4.33.1, Mathlib manifest SHA-256 `1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03`), auditing:
- `joint`, `warm_move`, `lift_sign`, `main`
- `star_input`, `warm_core_suffices`, `warm_range`, `warm_core_iff`

All depend only on `[propext, Classical.choice, Quot.sound]`. Note that `WarmOuter.lean`, `WarmParent.lean`, `WarmReduction.lean`, `WarmAudit.lean`, and `WarmApplied.lean` match their SHA-256 hashes in `checks.txt`; `Original.lean` matches `7339b9464e2f24ad57f222ff7852281fcb99a782b1204ca4c159a0603e0127e9` (differing from `../four-arm/Original.lean` only by one trailing newline).
To reproduce directly with a matching Lean 4.33.1 + Mathlib environment (without invoking `lake env` if using prebuilt `env.sh`), run `bash check.sh`.
