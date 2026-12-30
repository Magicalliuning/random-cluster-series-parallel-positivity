import HubPrefix

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#check @RC.Hub.Seven.prefix_bound
#print axioms RC.Hub.Seven.prefix_bound
#check @RC.Hub.Seven.negative_prefix
#print axioms RC.Hub.Seven.negative_prefix
#check @RC.Hub.Seven.prefix_counts
#print axioms RC.Hub.Seven.prefix_counts
#check @RC.Hub.Seven.common_quotient
#print axioms RC.Hub.Seven.common_quotient
#check @RC.Hub.Seven.negative_fiber
#print axioms RC.Hub.Seven.negative_fiber
#check @RC.Hub.Seven.bad_quotient
#print axioms RC.Hub.Seven.bad_quotient
