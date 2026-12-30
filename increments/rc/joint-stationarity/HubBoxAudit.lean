import HubBoxGraph

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#check @RC.Box.min_second
#print axioms RC.Box.min_second
#check @RC.Box.path_deriv
#print axioms RC.Box.path_deriv
#check @RC.Box.path_second
#print axioms RC.Box.path_second
#check @RC.Box.stationary
#print axioms RC.Box.stationary
#check @RC.Box.term_activity
#print axioms RC.Box.term_activity
#check @RC.Box.exact_value
#print axioms RC.Box.exact_value
#check @RC.Box.critical_witness
#print axioms RC.Box.critical_witness
#check @RC.Box.fixed_graph_iff
#print axioms RC.Box.fixed_graph_iff
