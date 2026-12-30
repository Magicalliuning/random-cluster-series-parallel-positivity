import HubLinkTest

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#check @RC.Symmetric.objective_identity
#print axioms RC.Symmetric.objective_identity
#check @RC.Symmetric.link_derivative
#print axioms RC.Symmetric.link_derivative
#check @RC.Symmetric.stationary_eq
#print axioms RC.Symmetric.stationary_eq
#check @RC.Symmetric.link_barrier
#print axioms RC.Symmetric.link_barrier
#check @RC.Symmetric.tangent_tied
#print axioms RC.Symmetric.tangent_tied
#check @RC.Symmetric.damping_formula
#print axioms RC.Symmetric.damping_formula
#check @RC.Symmetric.agrees
#print axioms RC.Symmetric.agrees
#check @RC.Symmetric.formula
#print axioms RC.Symmetric.formula
#check @RC.Symmetric.zero_along
#print axioms RC.Symmetric.zero_along
#check @RC.Symmetric.scalar_zero
#print axioms RC.Symmetric.scalar_zero
#check @RC.Symmetric.link_strict
#print axioms RC.Symmetric.link_strict
#check @RC.Symmetric.heavy_iff
#print axioms RC.Symmetric.heavy_iff
#check @RC.Symmetric.original_heavy
#print axioms RC.Symmetric.original_heavy
