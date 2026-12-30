import HubApex

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#check @RC.Hub.Triple.no_triple_after
#print axioms RC.Hub.Triple.no_triple_after
#check @RC.Hub.Triple.sparse_interior_cov
#print axioms RC.Hub.Triple.sparse_interior_cov
#check @RC.Hub.Triple.sparse_interior_correlation
#print axioms RC.Hub.Triple.sparse_interior_correlation
#check @RC.Hub.Triple.apex
#print axioms RC.Hub.Triple.apex
#check @RC.Hub.Triple.apex_cover
#print axioms RC.Hub.Triple.apex_cover
#check @RC.Hub.Triple.guo_connections
#print axioms RC.Hub.Triple.guo_connections
