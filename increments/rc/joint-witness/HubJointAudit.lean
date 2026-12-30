import HubJointWitness

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#check @RC.Hub.Joint.relabel
#print axioms RC.Hub.Joint.relabel
#check @RC.Hub.Joint.dip_of_failure
#print axioms RC.Hub.Joint.dip_of_failure
#check @RC.Hub.Joint.original_iff
#print axioms RC.Hub.Joint.original_iff
