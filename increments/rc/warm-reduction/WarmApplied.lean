import WarmReduction
import HubCoreReduction

/-!
Discharge the star hypothesis of the warm step. The expectation
transfer is equivalent to the open-interval sign on the reduced class.
-/

open Finset Real
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1_H1_R1
open OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1 hiding H1 H2 main

theorem star_input : H1 := by
  intro n G H q z v a hv hn ha he hk hq hq' hz h
  refine RC.Hub.four_star G H q z v a hv hn ha he ?_ hq hq' hz h
  intro e hi
  rcases hk e hi with he|⟨j,hj⟩
  · simp [RC.Hub.starEdges,he]
  subst e
  fin_cases j <;> simp [RC.Hub.starEdges]

theorem warm_core_suffices : H2 → OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1.H1 := main star_input

set_option maxHeartbeats 900000 in
theorem warm_range (warm : OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1.H1) (n : ℕ) (G : SimpleGraph (Fin n))
    (q : ℝ) (z : Sym2 (Fin n) → ℝ) (a b c d : Fin n)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (hlo : exp (-1) ≤ q) (hq1 : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e) :
    CorrelationInequality G q z a b c d := by
  have hq := lt_of_lt_of_le (exp_pos _) hlo
  let E := Finset (Sym2 (Fin n))
  let X := connectivityEvent a b
  let Y := connectivityEvent c d
  let M := fun P : E → Prop => G.edgeFinset.powerset.filter P
  let S := M (fun A => X A ∧ ¬ Y A) ×ˢ M (fun A => Y A ∧ ¬ X A)
  let T := M (fun A => X A ∧ Y A) ×ˢ M (fun A => ¬ X A ∧ ¬ Y A)
  let K := fun i : E × E => (componentCount i.1 : ℝ) + componentCount i.2
  let L := fun (w : Sym2 (Fin n) → ℝ) (i : E × E) =>
    (∑ e ∈ i.1, w e) + ∑ e ∈ i.2, w e
  let P := fun (U : Finset (E × E)) (p : E × E → ℝ) => ∑ i ∈ U, negMulLog (p i)
  let C := fun (U : Finset (E × E)) (p : E × E → ℝ) => ∑ i ∈ U, p i * K i
  change partitionSum G q z X * partitionSum G q z Y ≤
    partitionSum G q z (fun i => X i ∧ Y i) * partitionSum G q z (fun _ => True)
  apply sub_nonneg.mp
  rw [determinant G q z X Y]
  apply sub_nonneg.mpr
  rw [← pair_sum _ _ _ _ _ hq hz,← pair_sum _ _ _ _ _ hq hz]
  let w := fun e => log (z e)
  let β := -log q
  have hβ : 0 ≤ β := (neg_pos.mpr (Real.log_neg hq hq1)).le
  have hβ' : β ≤ 1 := by
    have hg := Real.log_le_log (exp_pos _) hlo
    rw [Real.log_exp] at hg
    unfold β
    linarith only [hg]
  apply variational S T (fun i => L w i - β * K i)
  intro p hp hp1
  obtain ⟨r,hr,hr1,he,hf,hs⟩ := warm n G a b c d ab ac ad bc bd cd p hp hp1
  refine ⟨r,hr,hr1,?_⟩
  rw [energy_score,energy_score,he w]
  change P S p + (_ - β*C S p) ≤ P T r + (_ - β*C T r)
  linarith only [interpolate hβ hf (fun _ => hs) (fun h => False.elim (h.not_ge hβ'))]

theorem warm_core_iff : OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1.H1 ↔ H2 := by
  refine ⟨?_, warm_core_suffices⟩
  intro h n G q z a ha _ hlo hq hz
  exact warm_range h n G q z (a 0) (a 1) (a 2) (a 3)
    (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
    (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide)) hlo.le hq hz

end OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1_H1_R1
#check OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1_H1_R1.warm_core_iff
#print axioms OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1_H1_R1.star_input
#print axioms OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1_H1_R1.warm_core_suffices
#print axioms OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1_H1_R1.warm_range
#print axioms OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1_H1_R1.warm_core_iff
