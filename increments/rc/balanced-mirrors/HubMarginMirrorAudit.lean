import HubMirrorContact

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#check @RC.Hub.Triple.tables_match
#print axioms RC.Hub.Triple.tables_match
#check @RC.Hub.Triple.transfer_iff
#print axioms RC.Hub.Triple.transfer_iff
#check @RC.Hub.Triple.growth_for_panel
#print axioms RC.Hub.Triple.growth_for_panel
#check @RC.Hub.Triple.growth_iff
#print axioms RC.Hub.Triple.growth_iff
#check @RC.Hub.Triple.cap_iff
#print axioms RC.Hub.Triple.cap_iff
