import HubSingleTest

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#check @RC.Hub.Single.twin_one
#print axioms RC.Hub.Single.twin_one
#check @RC.Hub.Single.twin_ready
#print axioms RC.Hub.Single.twin_ready
#check @RC.Hub.Single.one_active
#print axioms RC.Hub.Single.one_active
#check @RC.Hub.Single.copy_restricted
#print axioms RC.Hub.Single.copy_restricted
#check @RC.Hub.Single.initial
#print axioms RC.Hub.Single.initial
#check @RC.Hub.Single.balanced_growth
#print axioms RC.Hub.Single.balanced_growth
#check @RC.Hub.Single.original_of_growth
#print axioms RC.Hub.Single.original_of_growth
#check @RC.Hub.Single.growth_iff
#print axioms RC.Hub.Single.growth_iff
#check @RC.Hub.Single.cap_iff
#print axioms RC.Hub.Single.cap_iff
