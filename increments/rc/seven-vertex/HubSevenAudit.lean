import HubSevenVertex

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#check @RC.Hub.Seven.dfs4_spec
#print axioms RC.Hub.Seven.dfs4_spec
#check @RC.Hub.Seven.dfs3_spec
#print axioms RC.Hub.Seven.dfs3_spec
#check @RC.Hub.Seven.check4_sound
#print axioms RC.Hub.Seven.check4_sound
#check @RC.Hub.Seven.check3_sound
#print axioms RC.Hub.Seven.check3_sound
#check @RC.Hub.Seven.scanCanon_mem
#print axioms RC.Hub.Seven.scanCanon_mem
#check @RC.Hub.Seven.reachPair_of_CE
#print axioms RC.Hub.Seven.reachPair_of_CE
#check @RC.Hub.Seven.all_orbitsG0_ok
#print axioms RC.Hub.Seven.all_orbitsG0_ok
#check @RC.Hub.Seven.all_orbits6_ok
#print axioms RC.Hub.Seven.all_orbits6_ok
#check @RC.Hub.Seven.all_orbits3_ok
#print axioms RC.Hub.Seven.all_orbits3_ok
#check @RC.Hub.Seven.mask_K5_3term_nonneg
#print axioms RC.Hub.Seven.mask_K5_3term_nonneg
#check @RC.Hub.Seven.mask_K6_4term_nonneg
#print axioms RC.Hub.Seven.mask_K6_4term_nonneg
#check @RC.Hub.Seven.mask_G0_n7_nonneg
#print axioms RC.Hub.Seven.mask_G0_n7_nonneg
#check @RC.Hub.Seven.C_list_allowed_nonneg
#print axioms RC.Hub.Seven.C_list_allowed_nonneg
#check @RC.Hub.Seven.g0_seven_cov_nonneg
#check @RC.Hub.seven_vertex_correlation
#check @RC.Hub.ultra_seven_core_witness
#check @RC.Hub.ultra_seven_core_iff

#print axioms RC.Hub.Seven.g0_seven_cov_nonneg
#print axioms RC.Hub.seven_vertex_correlation
#print axioms RC.Hub.ultra_seven_core_witness
#print axioms RC.Hub.ultra_seven_core_iff
