import HubTripleSelect

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#check @RC.Hub.Triple.closed_pair
#print axioms RC.Hub.Triple.closed_pair
#check @RC.Hub.Triple.closed_gain
#print axioms RC.Hub.Triple.closed_gain
#check @RC.Hub.Triple.pair_payment
#print axioms RC.Hub.Triple.pair_payment
#check @RC.Hub.Triple.mixed_three
#print axioms RC.Hub.Triple.mixed_three
#check @RC.Hub.Triple.triple_faces
#print axioms RC.Hub.Triple.triple_faces
#check @RC.Hub.Triple.three_products
#print axioms RC.Hub.Triple.three_products
#check @RC.Hub.Triple.combine_nonneg
#print axioms RC.Hub.Triple.combine_nonneg
#check @RC.Hub.Triple.form_nonneg
#print axioms RC.Hub.Triple.form_nonneg
#check @RC.Hub.Triple.sparse_network
#print axioms RC.Hub.Triple.sparse_network
#check @RC.Hub.Triple.boundary_network
#print axioms RC.Hub.Triple.boundary_network
#check @RC.Hub.Triple.five_columns
#print axioms RC.Hub.Triple.five_columns
#check @RC.Hub.Triple.sparse_law
#print axioms RC.Hub.Triple.sparse_law
#check @RC.Hub.Triple.glue_nonneg
#print axioms RC.Hub.Triple.glue_nonneg
#check @RC.Hub.Triple.graph_law
#print axioms RC.Hub.Triple.graph_law
#check @RC.Hub.Triple.attach₁
#print axioms RC.Hub.Triple.attach₁
#check @RC.Hub.Triple.attach
#print axioms RC.Hub.Triple.attach
#check @RC.Hub.Triple.attach_graph
#print axioms RC.Hub.Triple.attach_graph
#check @RC.Hub.Triple.restore_piece
#print axioms RC.Hub.Triple.restore_piece
#check @RC.Hub.Triple.trim_witness
#print axioms RC.Hub.Triple.trim_witness
#check @RC.Hub.Triple.core_witness
#print axioms RC.Hub.Triple.core_witness
#check @RC.Hub.Triple.original_iff
#print axioms RC.Hub.Triple.original_iff
#check @RC.Hub.Triple.reduced_four
#print axioms RC.Hub.Triple.reduced_four
#check @RC.Hub.Triple.reduced_idempotent
#print axioms RC.Hub.Triple.reduced_idempotent
#check @RC.Hub.Triple.restore_reduced
#print axioms RC.Hub.Triple.restore_reduced
#check @RC.Hub.Triple.fixed_witness
#print axioms RC.Hub.Triple.fixed_witness
