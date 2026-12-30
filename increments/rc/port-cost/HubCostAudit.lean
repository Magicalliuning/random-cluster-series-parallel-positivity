import HubPortFinite

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#check @RC.PivotalSize.count_change
#print axioms RC.PivotalSize.count_change
#check @RC.PivotalSize.close_one
#print axioms RC.PivotalSize.close_one
#check @RC.PivotalSize.close_many
#print axioms RC.PivotalSize.close_many
#check @RC.PivotalSize.seen
#print axioms RC.PivotalSize.seen
#check @RC.PivotalSize.support
#print axioms RC.PivotalSize.support
#check @RC.PivotalSize.small_support
#print axioms RC.PivotalSize.small_support
