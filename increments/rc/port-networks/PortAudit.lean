import PortCore
open OMA.S_random_cluster_connectivity_positive_correlation
open RC.Mirror RC.Mirror.Port
universe u

example : Target.{u} = (
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

example : (∀ (q : ℝ), 0 < q → q < 1 → ∀ p : Panel.{u}, Atomic q p →
    0 ≤ (p.read q).quartic q 1) → Target.{u} :=
  target_iff_atomic.mpr

#check @RC.Mirror.Port.graded_connect
#check @RC.Mirror.Port.network_iff
#check @RC.Mirror.Port.network_mirrors_iff
#check @RC.Mirror.Port.unbounded_network_iff
#check @RC.Mirror.Port.catalogue_iff
#check @RC.Mirror.Port.negative_leaf
#check @RC.Mirror.Port.target_iff_atomic
#check @RC.Mirror.Port.not_atomic_connect
#print axioms RC.Mirror.Port.safe_one
#print axioms RC.Mirror.Port.scaled_safe
#print axioms RC.Mirror.Port.endpoint
#print axioms RC.Mirror.Port.preserve_one
#print axioms RC.Mirror.Port.Atomic
#print axioms RC.Mirror.Port.smaller_bad
#print axioms RC.Mirror.Port.reduce_panel
#print axioms RC.Mirror.Port.target_iff_atomic
#print axioms RC.Mirror.Port.n_pos
#print axioms RC.Mirror.Port.not_atomic_connect
#print axioms RC.Mirror.Port.quad
#print axioms RC.Mirror.Port.same
#print axioms RC.Mirror.Port.den
#print axioms RC.Mirror.Port.num
#print axioms RC.Mirror.Port.dist
#print axioms RC.Mirror.Port.gap
#print axioms RC.Mirror.Port.Safe
#print axioms RC.Mirror.Port.lead
#print axioms RC.Mirror.Port.cross
#print axioms RC.Mirror.Port.tail
#print axioms RC.Mirror.Port.expand
#print axioms RC.Mirror.Port.determinant
#print axioms RC.Mirror.Port.det_nonneg
#print axioms RC.Mirror.Port.of_quad
#print axioms RC.Mirror.Port.to_quad
#print axioms RC.Mirror.Port.lead_pos
#print axioms RC.Mirror.Port.jump_first
#print axioms RC.Mirror.Port.budget
#print axioms RC.Mirror.Port.panel_iff
#print axioms RC.Mirror.Port.splice
#print axioms RC.Mirror.Port.rev
#print axioms RC.Mirror.Port.scale
#print axioms RC.Mirror.Port.rev_quad
#print axioms RC.Mirror.Port.scale_quad
#print axioms RC.Mirror.Port.mirror_as_splice
#print axioms RC.Mirror.Port.mul_den
#print axioms RC.Mirror.Port.mul_num
#print axioms RC.Mirror.Port.glue_identity
#print axioms RC.Mirror.Port.glue
#print axioms RC.Mirror.Port.hetero
#print axioms RC.Mirror.Port.two_panels
#print axioms RC.Mirror.Port.rest
#print axioms RC.Mirror.Port.Physical
#print axioms RC.Mirror.Port.Physical.bounds
#print axioms RC.Mirror.Port.Physical.regular
#print axioms RC.Mirror.Port.Physical.reverse
#print axioms RC.Mirror.Port.Physical.rescale
#print axioms RC.Mirror.Port.Physical.join
#print axioms RC.Mirror.Port.graph
#print axioms RC.Mirror.Port.coupling
#print axioms RC.Mirror.Port.coupling_self
#print axioms RC.Mirror.Port.coupling_pos
#print axioms RC.Mirror.Port.coupling_bound
#print axioms RC.Mirror.Port.as_splice
#print axioms RC.Mirror.Port.graded_connect
#print axioms RC.Mirror.Port.Network
#print axioms RC.Mirror.Port.read_tree
#print axioms RC.Mirror.Port.mirror_realized
#print axioms RC.Mirror.Port.network_iff
#print axioms RC.Mirror.Port.network_mirrors_iff
#print axioms RC.Mirror.Port.negative_leaf
#print axioms RC.Mirror.Port.splice_quartic
#print axioms RC.Mirror.Port.Built
#print axioms RC.Mirror.Port.propagate
#print axioms RC.Mirror.Port.tower_in
#print axioms RC.Mirror.Port.family_iff
#print axioms RC.Mirror.Port.extract_tower
#print axioms RC.Mirror.Port.panel_family_iff
#print axioms RC.Mirror.Port.relax
#print axioms RC.Mirror.Port.finite_cap
#print axioms RC.Mirror.Port.any_links
#print axioms RC.Mirror.Port.unbounded_network_iff
#print axioms RC.Mirror.Port.catalogue_iff
