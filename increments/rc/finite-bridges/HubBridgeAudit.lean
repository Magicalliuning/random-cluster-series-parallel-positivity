import HubBridgeLaw

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#check @RC.Bridge.k_split
#print axioms RC.Bridge.k_split
#check @RC.Bridge.k_full
#print axioms RC.Bridge.k_full
#check @RC.Bridge.hit_l
#print axioms RC.Bridge.hit_l
#check @RC.Bridge.hit_r
#print axioms RC.Bridge.hit_r
#check @RC.Bridge.jump_join
#print axioms RC.Bridge.jump_join
#check @RC.Bridge.q_join
#print axioms RC.Bridge.q_join
#check @RC.Bridge.act_pos
#print axioms RC.Bridge.act_pos
#check @RC.Bridge.wt_join
#print axioms RC.Bridge.wt_join
#check @RC.Bridge.sum_join
#print axioms RC.Bridge.sum_join
#check @RC.Bridge.diagonal
#print axioms RC.Bridge.diagonal
#check @RC.Bridge.transfer
#print axioms RC.Bridge.transfer
#check @RC.Bridge.covariance
#print axioms RC.Bridge.covariance
#check @RC.Bridge.law_network
#print axioms RC.Bridge.law_network
#check @RC.Bridge.size
#print axioms RC.Bridge.size
#check @RC.Bridge.read_connect
#print axioms RC.Bridge.read_connect
#check @RC.Bridge.uses
#print axioms RC.Bridge.uses
