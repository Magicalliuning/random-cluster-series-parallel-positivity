import HubSevenLift

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#check @RC.Hub.SevenLift.after_pruning
#print axioms RC.Hub.SevenLift.after_pruning
#check @RC.Hub.SevenLift.up_to_three
#print axioms RC.Hub.SevenLift.up_to_three
#check @RC.Hub.SevenLift.four_thin
#print axioms RC.Hub.SevenLift.four_thin
#check @RC.Hub.SevenLift.bounded_iff
#print axioms RC.Hub.SevenLift.bounded_iff
#check @RC.Hub.SevenLift.original_iff
#print axioms RC.Hub.SevenLift.original_iff
