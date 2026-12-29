import Mass
import Pivotal

open OMA.S_random_cluster_connectivity_positive_correlation
universe u

example : Target.{u} = (
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check RC.original_iff
#check RC.graph_iff
#check RC.repair
#print axioms RC.gibbs
#print axioms RC.Family.in_region
#print axioms RC.Family.dual
#print axioms RC.inc_eq
#print axioms RC.original_iff
#print axioms RC.graph_iff
#print axioms RC.cut_stage
#print axioms RC.finish_stage
#print axioms RC.repair

#check RC.two_choices
#print axioms RC.first_choices
#print axioms RC.slide
#print axioms RC.two_choices

#check RC.negative_witness
#print axioms RC.entropy_barrier
#print axioms RC.peak_obstruction
#print axioms RC.negative_witness

#check RC.reserve_bound
#check RC.negative_spread
#print axioms RC.protected_repair
#print axioms RC.reserve_target
#print axioms RC.cube_sum
#print axioms RC.reserve_bound
#print axioms RC.negative_spread

#check RC.fiber_power
#print axioms RC.trace_labels
#print axioms RC.packing
#print axioms RC.combined
#print axioms RC.fiber_power

#check RC.Barrier.obstruction
#print axioms RC.Barrier.X_mono
#print axioms RC.Barrier.Y_mono
#print axioms RC.Barrier.source_mem
#print axioms RC.Barrier.describe_source
#print axioms RC.Barrier.cover
#print axioms RC.Barrier.opposite_repairs
#print axioms RC.Barrier.strip_drop
#print axioms RC.Barrier.obstruction

#check RC.Barrier.no_realization
#print axioms RC.break_count
#print axioms RC.break_weight
#print axioms RC.Barrier.bad_exchange
#print axioms RC.Barrier.no_realization
