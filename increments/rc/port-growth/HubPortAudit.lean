import HubPortReduction

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#check @OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1_H2_R1.degree_four
#print axioms OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1_H2_R1.degree_four
#check @OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1_H2_R1.payoff
#print axioms OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1_H2_R1.payoff
#check @OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1_H2_R1.power_payoff
#print axioms OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1_H2_R1.power_payoff
#check @OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1_H2_R1.mass_nonneg
#print axioms OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1_H2_R1.mass_nonneg
#check @OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1_H2_R1.mass_le
#print axioms OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1_H2_R1.mass_le
#check @OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1_H2_R1.main
#print axioms OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1_H2_R1.main
