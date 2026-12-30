import HubWindow

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#check @RC.Hub.Support.preserve
#print axioms RC.Hub.Support.preserve
#check @RC.Hub.Support.shifted_count
#print axioms RC.Hub.Support.shifted_count
#check @RC.Hub.Support.shifted_mass
#print axioms RC.Hub.Support.shifted_mass
#check @RC.Hub.Support.shifted_cov
#print axioms RC.Hub.Support.shifted_cov
#check @RC.Hub.Support.outside_cases
#print axioms RC.Hub.Support.outside_cases
#check @RC.Hub.Support.keep_card
#print axioms RC.Hub.Support.keep_card
#check @RC.Hub.Support.restore_small
#print axioms RC.Hub.Support.restore_small
#check @RC.Hub.Support.induce_filter
#print axioms RC.Hub.Support.induce_filter
#check @RC.Hub.Support.induce_card
#print axioms RC.Hub.Support.induce_card
#check @RC.Hub.Support.restore_induce
#print axioms RC.Hub.Support.restore_induce
#check @RC.Hub.Support.bounded_iff
#print axioms RC.Hub.Support.bounded_iff
#check @RC.Hub.Support.active_witness
#print axioms RC.Hub.Support.active_witness
#check @RC.Hub.Support.original_iff
#print axioms RC.Hub.Support.original_iff
#check @RC.Hub.Support.trim_bad
#print axioms RC.Hub.Support.trim_bad
#check @RC.Hub.Support.stable_bad
#print axioms RC.Hub.Support.stable_bad
#check @RC.Hub.Support.peeled_bad
#print axioms RC.Hub.Support.peeled_bad
#check @RC.Hub.Support.by_width
#print axioms RC.Hub.Support.by_width
#check @RC.Hub.Support.six_width
#print axioms RC.Hub.Support.six_width
#check @RC.Hub.Support.save_one
#print axioms RC.Hub.Support.save_one
