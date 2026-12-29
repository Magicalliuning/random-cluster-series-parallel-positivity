import FreeMass
open OMA.S_random_cluster_connectivity_positive_correlation
universe u
example : Target.{u} = (
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl
#check RC.free_count
#check RC.free_iff_local
#check RC.free_iff
#check RC.free_repair
#check RC.free_fiber_power
#print axioms RC.free_count
#print axioms RC.free_iff_local
#print axioms RC.free_iff
#print axioms RC.free_repair
#print axioms RC.reserve_target_sub
#print axioms RC.fiber_power_with
#print axioms RC.fiber_power
#print axioms RC.free_fiber_power
