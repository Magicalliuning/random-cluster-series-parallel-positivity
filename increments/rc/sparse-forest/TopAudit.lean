import TopSparse
open Finset
open scoped Classical
open OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE

theorem sparse_suffices (h : ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
    (∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2*CC P ≤ 2*n) →
    let X := fun R => if CE a b R then (1:ℤ) else 0
    let Y := fun R => if CE c d R then (1:ℤ) else 0
    0 ≤ ∑ R ∈ H.powerset with
        R.card + CC R = n ∧ (H \ R).card + CC (H \ R) = n,
      (X R - X (H \ R)) * (Y R - Y (H \ R))) :
    OMA.R_random_cluster_connectivity_positive_correlation_R2.H1 := by
  intro n H a b c d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact sparse_iff.mpr h n H a b c d

#check dense_reduction
#check sparse_induct
#check sparse_iff
#check sparse_suffices
#print axioms sum_decompose
#print axioms single_rel
#print axioms dense_reduction
#print axioms through_quotient
#print axioms sparse_induct
#print axioms top_sign
#print axioms sparse_iff
#print axioms sparse_suffices
