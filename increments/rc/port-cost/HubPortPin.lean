import Original
import Mathlib

/-!
The two opening bounds below are reproduced from @SimonkingCat's
merged R3, lines 88–157, for a self-contained build without the
unproved target declaration. Apache-2.0.
https://github.com/lefttosolve2/open-math-agents/blob/767287990183dc706f8ccaf97b60740256564099/reductions/random-cluster-connectivity-positive-correlation.R3.lean
-/

noncomputable section
namespace OMA.R_random_cluster_connectivity_positive_correlation_R3
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
section Pinning
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {q w : ℝ}

lemma pin_one (hq : 0 < q) (hq' : q ≤ 1) (hw : 0 < w) (e : Sym2 V)
    (he : e ∈ G.edgeFinset) (P : Finset (Sym2 V) → Prop) (hp : Monotone P) :
    partitionSum G q (fun _ => w) P ≤
      (1 + w⁻¹) * partitionSum G q (fun _ => w) (fun A => e ∈ A ∧ P A) := by
  let D := G.edgeFinset.powerset.filter P
  let F := D.filter fun A => e ∉ A
  let J := D.filter fun A => e ∈ A
  let W := weight q (fun _ : Sym2 V => w)
  have hj : partitionSum G q (fun _ => w) (fun A => e ∈ A ∧ P A) = ∑ A ∈ J, W A := by
    unfold partitionSum
    refine sum_congr ?_ fun _ _ => rfl
    ext A
    simp only [J, D, mem_filter, and_assoc, and_left_comm, and_comm]
  have ha : ∀ A ∈ F, insert e A ∈ J := by
    intro A hA
    obtain ⟨h, _⟩ := mem_filter.mp hA
    obtain ⟨hG, hP⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset he (mem_powerset.mp hG)), hp (subset_insert e A) hP⟩, mem_insert_self _ _⟩
  have hi : Set.InjOn (insert e) (F : Set (Finset (Sym2 V))) := by
    intro A hA B hB h
    have h₁ : e ∉ A := (mem_filter.mp hA).2
    have h₂ : e ∉ B := (mem_filter.mp hB).2
    simpa only [erase_insert h₁, erase_insert h₂] using congrArg (fun T => T.erase e) h
  have hb : (∑ A ∈ F, W A) * w ≤ ∑ A ∈ J, W A := by
    rw [sum_mul]
    calc
      _ ≤ ∑ A ∈ F, W (insert e A) := by
        refine sum_le_sum fun A hA => ?_
        have hh : e ∉ A := (mem_filter.mp hA).2
        have hs : spanningGraph A ≤ spanningGraph (insert e A) :=
          SimpleGraph.fromEdgeSet_mono (show (A : Set (Sym2 V)) ⊆ ↑(insert e A) from
            fun _ h => mem_insert_of_mem h)
        have hc : componentCount (insert e A) ≤ componentCount A :=
          Nat.card_le_card_of_surjective _ (SimpleGraph.ConnectedComponent.surjective_map_ofLE hs)
        dsimp [W, weight]
        rw [prod_insert hh, mul_assoc, mul_comm _ w]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le hq' hc)
          (mul_nonneg hw.le (prod_nonneg fun _ _ => hw.le))
      _ = ∑ A ∈ F.image (insert e), W A := (sum_image hi).symm
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro A hA
          obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
          exact ha _ hB
        · intro A _ _
          exact mul_nonneg (pow_nonneg hq.le _) (prod_nonneg fun _ _ => hw.le)
  rw [hj, add_mul, one_mul]
  change ∑ A ∈ D, W A ≤ _
  rw [← sum_filter_add_sum_filter_not D (fun A => e ∈ A) W]
  apply add_le_add le_rfl
  rw [mul_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀ hw).mpr hb

lemma pin_many (hq : 0 < q) (hq' : q ≤ 1) (hw : 0 < w)
    (S : Finset (Sym2 V)) (hs : S ⊆ G.edgeFinset)
    (P : Finset (Sym2 V) → Prop) (hp : Monotone P) :
    partitionSum G q (fun _ => w) P ≤
      (1 + w⁻¹) ^ S.card * partitionSum G q (fun _ => w) (fun A => S ⊆ A ∧ P A) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    obtain ⟨heG, hSG⟩ := insert_subset_iff.mp hs
    have h := pin_one G hq hq' hw e heG (fun A => S ⊆ A ∧ P A)
      (fun _ _ h hA => ⟨Subset.trans hA.1 h, hp h hA.2⟩)
    rw [card_insert_of_notMem he, pow_succ, mul_assoc]
    simp only [insert_subset_iff, and_assoc]
    exact (ih hSG).trans (mul_le_mul_of_nonneg_left h (by positivity))

end Pinning

end OMA.R_random_cluster_connectivity_positive_correlation_R3
