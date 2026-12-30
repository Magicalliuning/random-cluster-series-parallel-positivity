import HubAdverseTest

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#print RC.Adverse.Exact
#print RC.Adverse.UpperCap
#print RC.Adverse.UpperGrowth
#print RC.Adverse.Equal
#print RC.Adverse.flow
#print RC.Adverse.pivot

#check @RC.Adverse.unpin_one
#print axioms RC.Adverse.unpin_one
#check @RC.Adverse.unpin
#print axioms RC.Adverse.unpin
#check @RC.Adverse.exit_exists
#print axioms RC.Adverse.exit_exists
#check @RC.Adverse.descend
#print axioms RC.Adverse.descend
#check @RC.Adverse.separate
#print axioms RC.Adverse.separate
#check @RC.Adverse.transfer_neg
#print axioms RC.Adverse.transfer_neg
#check @RC.Adverse.proper_subgraph
#print axioms RC.Adverse.proper_subgraph
#check @RC.Adverse.from_bad
#print axioms RC.Adverse.from_bad
#check @RC.Adverse.blank_graph
#print axioms RC.Adverse.blank_graph
#check @RC.Adverse.thin_transfer
#print axioms RC.Adverse.thin_transfer
#check @RC.Adverse.read_extend
#print axioms RC.Adverse.read_extend
#check @RC.Adverse.extend_neg
#print axioms RC.Adverse.extend_neg
#check @RC.Adverse.positive_tests
#print axioms RC.Adverse.positive_tests
#check @RC.Adverse.balance_negative
#print axioms RC.Adverse.balance_negative
#check @RC.Adverse.pair_flow
#print axioms RC.Adverse.pair_flow
#check @RC.Adverse.pair_pivot
#print axioms RC.Adverse.pair_pivot
#check @RC.Adverse.flank_size
#print axioms RC.Adverse.flank_size
#check @RC.Adverse.flank_equal
#print axioms RC.Adverse.flank_equal
#check @RC.Adverse.flank_flow
#print axioms RC.Adverse.flank_flow
#check @RC.Adverse.flank_pivot
#print axioms RC.Adverse.flank_pivot
#check @RC.Adverse.flank_uses
#print axioms RC.Adverse.flank_uses
#check @RC.Adverse.absorb
#print axioms RC.Adverse.absorb
#check @RC.Adverse.propagate
#print axioms RC.Adverse.propagate
#check @RC.Adverse.mirror_failure
#print axioms RC.Adverse.mirror_failure
#check @RC.Adverse.necessary
#print axioms RC.Adverse.necessary
#check @RC.Adverse.cap_of_exact
#print axioms RC.Adverse.cap_of_exact
#check @RC.Adverse.growth_of_cap
#print axioms RC.Adverse.growth_of_cap
#check @RC.Adverse.exponential_upper
#print axioms RC.Adverse.exponential_upper
#check @RC.Adverse.growth_iff
#print axioms RC.Adverse.growth_iff
#check @RC.Adverse.fixed_iff
#print axioms RC.Adverse.fixed_iff
#check @RC.Adverse.original_iff
#print axioms RC.Adverse.original_iff
