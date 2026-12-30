import HubLossCore

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#check @RC.Hub.Triple.adjusted_pair
#print axioms RC.Hub.Triple.adjusted_pair
#check @RC.Hub.Triple.adjusted_mixed
#print axioms RC.Hub.Triple.adjusted_mixed
#check @RC.Hub.Triple.adjusted_three
#print axioms RC.Hub.Triple.adjusted_three
#check @RC.Hub.Triple.margin_abstract
#print axioms RC.Hub.Triple.margin_abstract
#check @RC.Hub.Triple.data_graph
#print axioms RC.Hub.Triple.data_graph
#check @RC.Hub.Triple.margin_form
#print axioms RC.Hub.Triple.margin_form
#check @RC.Hub.Triple.margin_graph
#print axioms RC.Hub.Triple.margin_graph
#check @RC.Hub.Triple.jump_graph
#print axioms RC.Hub.Triple.jump_graph
#check @RC.Hub.Triple.allowance₁
#print axioms RC.Hub.Triple.allowance₁
#check @RC.Hub.Triple.allowance
#print axioms RC.Hub.Triple.allowance
#check @RC.Hub.Triple.single_direct
#print axioms RC.Hub.Triple.single_direct
#check @RC.Hub.Triple.loss_descent
#print axioms RC.Hub.Triple.loss_descent
#check @RC.Hub.Triple.loss_graph
#print axioms RC.Hub.Triple.loss_graph
