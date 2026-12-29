import HubMinor
import HubMajor
import HubCertificate

/-!
The four-arm coefficient over 15 abstract old masses. For each orientation
we use the old sign and only incident upper and lower comparisons on the
original law and on three pair identifications.
-/
noncomputable section
open Finset
namespace RC.Hub
variable {q t : ℝ} {z : ℕ → ℝ}


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
theorem fourArm_symmetry (q : ℝ) (z : ℕ → ℝ) (p : List ℕ) (hp : p ∈ perms) :
    fourArm q (permute p z) = fourArm q z := by
  rw [← formula0,← formula0]
  simp only [perms,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [form0,coef0_0,coef0_1,coef0_2,coef0_3,permute,turn] <;> ring

lemma eval_nn (ht : 0 ≤ t) (hz : ∀ i, 0 ≤ z i) (p : List ℕ) (w : Q) :
    0 ≤ eval t z p w := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    change 0 ≤ eval t z p w + seed t z p a
    exact add_nonneg ih (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg ht _)) (hz _)) (hz _))

lemma eval_mem (ht : 0 ≤ t) (hz : ∀ i, 0 ≤ z i) (p : List ℕ) (w : Q) (a : T)
    (ha : a ∈ w) (h : 0 < seed t z p a) : 0 < eval t z p w := by
  induction w with
  | nil => simp at ha
  | cons b w ih =>
    change 0 < eval t z p w + seed t z p b
    rcases List.mem_cons.mp ha with rfl|hmem
    · exact add_pos_of_nonneg_of_pos (eval_nn ht hz p w) h
    · exact add_pos_of_pos_of_nonneg (ih hmem) (mul_nonneg (mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht _)) (hz _)) (hz _))

lemma mult_pos (ht : 0 ≤ t) (hz : ∀ i, 0 ≤ z i) (hd : 0 < z 14)
    (p : List ℕ) (hp : p ∈ perms) : 0 < eval t z p C0 := by
  have he : ∀ p ∈ perms, turn p 14 = 14 := by decide +kernel
  apply eval_mem ht hz p C0 (0,14,14,89) (by decide +kernel)
  simp only [seed,deg,weight,he p hp,pow_zero]
  positivity

lemma rest_conditions (ht : 0 ≤ t) (h : (1+t)*q = t) (p : List ℕ)
    (ha : Admissible q (permute p z)) :
    ∀ i ∈ rest, eval t z p i.2.1 ≤ eval t z p i.2.2 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := ha
  intro i hi
  simp only [rest,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply sub_nonneg.mp
    rw [hom1 q t h,formula1]
    exact mul_nonneg (by positivity) h1
  · apply sub_nonneg.mp
    rw [hom2 q t h,formula2]
    exact mul_nonneg (by positivity) h2
  · apply sub_nonneg.mp
    rw [hom3 q t h,formula3]
    exact mul_nonneg (by positivity) h3
  · apply sub_nonneg.mp
    rw [hom4 q t h,formula4]
    exact mul_nonneg (by positivity) h4
  · apply sub_nonneg.mp
    rw [hom5 q t h,formula5]
    exact mul_nonneg (by positivity) h5
  · apply sub_nonneg.mp
    rw [hom6 q t h,formula6]
    exact mul_nonneg (by positivity) h6
  · apply sub_nonneg.mp
    rw [hom7 q t h,formula7]
    exact mul_nonneg (by positivity) h7
  · apply sub_nonneg.mp
    rw [hom8 q t h,formula8]
    exact mul_nonneg (by positivity) h8
  · apply sub_nonneg.mp
    rw [hom9 q t h,formula9]
    exact mul_nonneg (by positivity) h9
  · apply sub_nonneg.mp
    rw [hom10 q t h,formula10]
    exact mul_nonneg (by positivity) h10

lemma nonpos (ht : 0 ≤ t) (hz : ∀ i, 0 ≤ z i) (p : List ℕ) (U : Bundle)
    (h : ∀ i ∈ U, eval t z p i.2.1 ≤ eval t z p i.2.2) :
    side t z true U p ≤ side t z false U p := by
  induction U with
  | nil => exact le_rfl
  | cons i U ih =>
    simp only [side,List.foldr_cons,pick,if_true,Bool.false_eq_true,if_false] at ih ⊢
    exact add_le_add (ih fun j hj => h _ (List.mem_cons_of_mem _ hj))
      (mul_le_mul_of_nonneg_left (h i (List.mem_cons_self ..)) (eval_nn ht hz _ _))

lemma total_lt {U : Bundle} (ps : List (List ℕ)) (hne : ps ≠ [])
    (h : ∀ p ∈ ps, side t z true U p < side t z false U p) :
    ps.foldr (fun p x => x + side t z true U p) 0 <
      ps.foldr (fun p x => x + side t z false U p) 0 := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    rw [List.foldr_cons,List.foldr_cons]
    have ht := h p (List.mem_cons_self ..)
    by_cases he : ps = []
    · subst ps
      simpa only [List.foldr_nil,zero_add] using ht
    exact add_lt_add (ih he fun j hj => h _ (List.mem_cons_of_mem _ hj)) ht

theorem fourArm_nonneg (hq : 0 < q) (hq' : q < 1) (hz : ∀ i, 0 ≤ z i) (hd : 0 < z 14)
    (ha : ∀ p ∈ perms, Admissible q (permute p z)) :
    0 ≤ fourArm q z := by
  let t := q/(1-q)
  have h₀ : 0 < 1-q := sub_pos.mpr hq'
  have ht : 0 < t := div_pos hq h₀
  have h : (1+t)*q=t := by
    have he : t*(1-q)=q := div_mul_cancel₀ _ h₀.ne'
    linarith
  by_contra! hn
  apply (certificate ht.le hz).not_gt
  apply total_lt perms (by decide)
  intro p hp
  have hr := nonpos ht.le hz p rest (rest_conditions ht.le h p (ha p hp))
  have hg : eval t z p A0 < eval t z p B0 := by
    apply sub_neg.mp
    rw [hom0 q t h,formula0,fourArm_symmetry q z p hp]
    exact mul_neg_of_pos_of_neg (by positivity) hn
  exact add_lt_add_of_le_of_lt hr (mul_lt_mul_of_pos_left hg (mult_pos ht.le hz hd p hp))

end RC.Hub
