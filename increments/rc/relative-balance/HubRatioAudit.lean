import HubRatioCriterion

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#check @RC.Relative.rare_bound
#print axioms RC.Relative.rare_bound
#check @RC.Relative.response_product
#print axioms RC.Relative.response_product
#check @RC.Relative.forcing_bound
#print axioms RC.Relative.forcing_bound
#check @RC.Relative.deletion_bound
#print axioms RC.Relative.deletion_bound
#check @RC.Relative.compare_at_min
#print axioms RC.Relative.compare_at_min
#check @RC.Relative.nonessential
#print axioms RC.Relative.nonessential
#check @RC.Relative.activity_floor
#print axioms RC.Relative.activity_floor
#check @RC.Relative.activity_ceiling
#print axioms RC.Relative.activity_ceiling
#check @RC.Relative.bounded_balance
#print axioms RC.Relative.bounded_balance
#check @RC.Relative.force_pins
#print axioms RC.Relative.force_pins
#check @RC.Relative.return_pins
#print axioms RC.Relative.return_pins
#check @RC.Relative.descend
#print axioms RC.Relative.descend
#check @RC.Relative.select
#print axioms RC.Relative.select
#check @RC.Relative.fixed_iff
#print axioms RC.Relative.fixed_iff
#check @RC.Relative.witness
#print axioms RC.Relative.witness
#check @RC.Relative.original_iff
#print axioms RC.Relative.original_iff
