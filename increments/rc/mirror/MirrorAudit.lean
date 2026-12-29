import MirrorReduction
import MirrorUniform
open OMA.S_random_cluster_connectivity_positive_correlation
universe u
example : Target.{u} = (
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl
open RC.Mirror
#check RC.Mirror.mirror_law
#check RC.Mirror.Panel.witnesses
#check RC.Mirror.mirror_iff
#print axioms RC.Mirror.mirror_law
#print axioms RC.Mirror.Panel.copy_read
#print axioms RC.Mirror.transfer_double
#print axioms RC.Mirror.Panel.copy_uses
#print axioms RC.Mirror.Panel.witnesses
#print axioms RC.Mirror.mirror_iff

#check RC.Mirror.uniform_mirror
#print axioms RC.Mirror.observe_eq
#print axioms RC.Mirror.twin_between
#print axioms RC.Mirror.uniform_mirror
