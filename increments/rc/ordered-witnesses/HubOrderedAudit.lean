import HubOrderedTest

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#print RC.Ordered.Route
#print RC.Ordered.Earlier
#print RC.Ordered.Clash
#print RC.Ordered.OrderedBK
#print RC.Ordered.Bound
#print RC.Ordered.bill
#print RC.Ordered.orderedMass

#check @RC.Ordered.Earlier.conn
#print axioms RC.Ordered.Earlier.conn
#check @RC.Ordered.local_both
#print axioms RC.Ordered.local_both
#check @RC.Ordered.earlier_l
#print axioms RC.Ordered.earlier_l
#check @RC.Ordered.earlier_r
#print axioms RC.Ordered.earlier_r
#check @RC.Ordered.obstruction
#print axioms RC.Ordered.obstruction
#check @RC.Ordered.state_bound
#print axioms RC.Ordered.state_bound
#check @RC.Ordered.missing_network
#print axioms RC.Ordered.missing_network
#check @RC.Ordered.loss_nonneg
#print axioms RC.Ordered.loss_nonneg
#check @RC.Ordered.pivot_le
#print axioms RC.Ordered.pivot_le
#check @RC.Ordered.pair_loss
#print axioms RC.Ordered.pair_loss
#check @RC.Ordered.pair_bill
#print axioms RC.Ordered.pair_bill
#check @RC.Ordered.mirror_bill
#print axioms RC.Ordered.mirror_bill
#check @RC.Ordered.flank_bill
#print axioms RC.Ordered.flank_bill
#check @RC.Ordered.square_growth
#print axioms RC.Ordered.square_growth
#check @RC.Ordered.initial
#print axioms RC.Ordered.initial
#check @RC.Ordered.large_squared
#print axioms RC.Ordered.large_squared
#check @RC.Ordered.ordered_excess
#print axioms RC.Ordered.ordered_excess
#check @RC.Ordered.split
#print axioms RC.Ordered.split
#check @RC.Ordered.fixed_iff
#print axioms RC.Ordered.fixed_iff
#check @RC.Ordered.bound_of_ordered
#print axioms RC.Ordered.bound_of_ordered
#check @RC.Ordered.sufficient
#print axioms RC.Ordered.sufficient
#check @RC.Ordered.original_iff
#print axioms RC.Ordered.original_iff
#check @RC.Ordered.original_of_ordered
#print axioms RC.Ordered.original_of_ordered
