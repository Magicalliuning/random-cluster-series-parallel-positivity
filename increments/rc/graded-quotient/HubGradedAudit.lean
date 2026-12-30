import HubSevenBase

open OMA.S_random_cluster_connectivity_positive_correlation

universe u

example : Target.{u} =
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d) := rfl

#check @CorrelationInequality
#print axioms OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality

#check @RC.Hub.Seven.graded_iff
#print axioms RC.Hub.Seven.graded_iff
#check @RC.Hub.Seven.cov_eq_sum_C_acc
#print axioms RC.Hub.Seven.cov_eq_sum_C_acc
#check @RC.Hub.Seven.C_acc_eq_sum_powerset
#print axioms RC.Hub.Seven.C_acc_eq_sum_powerset
#check @RC.Hub.Seven.C_acc_contract
#print axioms RC.Hub.Seven.C_acc_contract
#check @RC.Hub.Seven.C_list_parallel
#print axioms RC.Hub.Seven.C_list_parallel
#check @RC.Hub.Seven.C_list_deg0
#print axioms RC.Hub.Seven.C_list_deg0
#check @RC.Hub.Seven.C_list_deg1
#print axioms RC.Hub.Seven.C_list_deg1
#check @RC.Hub.Seven.C_list_deg2
#print axioms RC.Hub.Seven.C_list_deg2
#check @RC.Hub.Seven.C_list_disconnected_ac
#print axioms RC.Hub.Seven.C_list_disconnected_ac
