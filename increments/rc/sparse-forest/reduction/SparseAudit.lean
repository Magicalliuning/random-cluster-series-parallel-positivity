import SparseReduction

open scoped Classical
open Finset
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE

namespace OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1

theorem steps_iff : OMA.R_random_cluster_connectivity_positive_correlation_R2.H1 ↔ H1 ∧ H2 := by
  refine ⟨fun h => ⟨?_,?_⟩,fun h => main h.1 h.2⟩
  all_goals
    intro n H a b c d h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ _
    exact h n H a b c d h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ (by omega)

theorem all_forests_iff : OMA.R_random_cluster_connectivity_positive_correlation_R2.H1 ↔
    ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
    let X := fun R => if CE a b R then (1:ℤ) else 0
    let Y := fun R => if CE c d R then (1:ℤ) else 0
    0 ≤ ∑ R ∈ H.powerset with
        R.card + CC R = n ∧ (H \ R).card + CC (H \ R) = n,
      (X R - X (H \ R)) * (Y R - Y (H \ R)) := by
  constructor
  · intro h
    exact sparse_steps (steps_iff.mp h).1 (steps_iff.mp h).2
  intro h n H a b c d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact h n H a b c d

theorem conditional_original : H1 → H2 → OMA.R_random_cluster_connectivity_positive_correlation_R2.H2 →
    OMA.S_random_cluster_connectivity_positive_correlation.Target :=
  fun h k => OMA.R_random_cluster_connectivity_positive_correlation_R2.main (main h k)

#check dense_reduction
#check sparse_induct
#check steps_iff
#check all_forests_iff
#check main
#check conditional_original
#print axioms dense_reduction
#print axioms sparse_induct
#print axioms sparse_iff
#print axioms blocks_rel
#print axioms interfaces_rel
#print axioms basics_rel
#print axioms sparse_steps
#print axioms steps_iff
#print axioms all_forests_iff
#print axioms main
#print axioms conditional_original

end OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1
