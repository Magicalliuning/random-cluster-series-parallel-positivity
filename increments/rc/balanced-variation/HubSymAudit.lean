import HubTieTest

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#check @RC.Box.select_slice
#print axioms RC.Box.select_slice
#check @RC.Box.signed_value
#print axioms RC.Box.signed_value
#check @RC.Box.signed_exact
#print axioms RC.Box.signed_exact
#check @RC.Box.transfer_penalty
#print axioms RC.Box.transfer_penalty
#check @RC.Symmetric.tied_representation
#print axioms RC.Symmetric.tied_representation
#check @RC.Symmetric.balanced_at
#print axioms RC.Symmetric.balanced_at
#check @RC.Symmetric.symmetric_minimum
#print axioms RC.Symmetric.symmetric_minimum
#check @RC.Symmetric.selects
#print axioms RC.Symmetric.selects
#check @RC.Symmetric.fixed_counterexamples
#print axioms RC.Symmetric.fixed_counterexamples
#check @RC.Symmetric.growing_counterexamples
#print axioms RC.Symmetric.growing_counterexamples
#check @RC.Symmetric.fixed_iff
#print axioms RC.Symmetric.fixed_iff
#check @RC.Symmetric.growth_iff
#print axioms RC.Symmetric.growth_iff
#check @RC.Symmetric.original_iff
#print axioms RC.Symmetric.original_iff
