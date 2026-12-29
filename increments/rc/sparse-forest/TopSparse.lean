import TopDense

namespace OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1

open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open OMA.R_random_cluster_connectivity_positive_correlation_R2 hiding H1 H2

section Sparse

/-- Two-label tests ensure that contracting the common background
cannot identify distinct free edges of a sparse configuration. -/
lemma sparse_inj {α : Type*} [DecidableEq α] {n : ℕ} (H : Finset α) (f : α → Sym2 (Fin n))
    (hs : ∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2 * CC (P.image f) ≤ 2*n) :
    Set.InjOn f ↑H := by
  intro e he g hg heg
  by_contra hn
  have hcard : ({e,g} : Finset α).card = 2 := by simp [hn]
  have hv := hs {e,g} (insert_subset he (singleton_subset_iff.mpr hg)) (by omega)
  rw [hcard,image_insert,image_singleton,heg,insert_eq_of_mem (mem_singleton_self _)] at hv
  have ht := rank_size ({f g} : Finset (Sym2 (Fin n)))
  rw [card_singleton,Nat.card_fin] at ht
  omega

lemma sparse_push {α : Type*} [DecidableEq α] {n : ℕ} (H : Finset α) (f : α → Sym2 (Fin n))
    (hs : ∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2 * CC (P.image f) ≤ 2*n) :
    ∀ S ⊆ H.image f, 2 ≤ S.card → S.card + 2 + 2*CC S ≤ 2*n := by
  intro S hS hm
  let P := H.filter fun e => f e ∈ S
  have hp : P ⊆ H := filter_subset _ _
  have he : P.image f = S := by
    ext e
    constructor
    · intro hh
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
      exact (mem_filter.mp hi).2
    · intro hh
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hS hh)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hh⟩)
  have hl : S.card ≤ P.card := he ▸ card_image_le
  have ht := hs P hp (by omega)
  rw [he] at ht
  omega

lemma through_quotient {V : Type*} [DecidableEq V] [Finite V] (a b c d : V)
    (H I : Finset (Sym2 V)) {n : ℕ} (p : V → Fin n)
    (hp : Function.Surjective p) (hk : ∀ a b, p a = p b ↔ CE a b I)
    (hf : Set.InjOn (Sym2.map p) ↑H) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    let E := H.image (Sym2.map p)
    let X := fun R => if CE (p a) (p b) R then (1:ℝ) else 0
    let Y := fun R => if CE (p c) (p d) R then (1:ℝ) else 0
    Z H I I =
      ∑ R ∈ E.powerset, if E.card + CC R + CC (E \ R) = n + n
        then (X R - X (E \ R)) * (Y R - Y (E \ R)) else 0 := by
  intro x y F Z E X Y
  have hcnt (R : Finset (Sym2 V)) : CC (I ∪ R) = CC (R.image (Sym2.map p)) :=
    count_of_quot _ _ p hp (contract_event I R p hp hk)
  have hi : CC I = n := (count_class I p hp hk).trans (Nat.card_fin n)
  have hc : E.card = H.card := card_image_iff.mpr hf
  rw [← color_injective hf (fun R B => if E.card + CC R + CC B = n + n
    then (X R - X B) * (Y R - Y B) else 0)]
  refine sum_congr rfl fun R _ => ?_
  simp only [hi,hcnt,hc,F,x,y,X,Y,contract_event I _ p hp hk]

theorem sparse_induct
    (step : ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
      (∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2*CC P ≤ 2*n) →
      let x := fun A => if CE a b A then (1:ℝ) else 0
      let y := fun A => if CE c d A then (1:ℝ) else 0
      let F := fun A B => (x A - x B) * (y A - y B)
      let Z := fun (K I J : Finset (Sym2 (Fin n))) =>
        ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
          then F (I ∪ R) (J ∪ (K \ R)) else 0
      (∀ K : Finset (Sym2 (Fin n)), K.card < H.card → ∀ I, 0 ≤ Z K I I) →
        0 ≤ Z H ∅ ∅) :
    ∀ (m n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n), H.card = m →
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 (Fin n))) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    ∀ I, 0 ≤ Z H I I := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n H a b c d hm x y F Z I
    have small (K : Finset (Sym2 (Fin n))) (hk : K.card < H.card) (C : Finset (Sym2 (Fin n))) :
        0 ≤ Z K C C := ih K.card (by omega) n K a b c d rfl C
    by_cases h : ∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2 * CC (I ∪ P) ≤ 2*CC I
    swap
    · push Not at h
      obtain ⟨P,hp,hp',hd⟩ := h
      have hq := dense_reduction a b c d (P := P) (Q := H \ P)
        disjoint_sdiff_self_right hp' I (by omega)
      rw [show P ∪ (H \ P) = H by rw [union_comm,sdiff_union_of_subset hp]] at hq
      exact hq small
    obtain ⟨r,p,hp,hk⟩ := number_classes I
    have hi : CC I = r := (count_class _ p hp hk).trans (Nat.card_fin r)
    let f := Sym2.map p
    have hs (P) (hP : P ⊆ H) (h₂ : 2 ≤ P.card) : P.card + 2 + 2*CC (P.image f) ≤ 2*r := by
      have ht := h P hP h₂
      rw [hi,count_of_quot _ _ p hp (contract_event I P p hp hk)] at ht
      exact ht
    have hf := sparse_inj H f hs
    let E := H.image f
    have hc : E.card = m := (card_image_iff.mpr hf).trans hm
    have st := step r E (p a) (p b) (p c) (p d) (sparse_push H f hs)
    specialize st (fun K hK J => ih K.card (by omega) r K (p a) (p b) (p c) (p d) rfl J)
    refine le_trans ?_ (le_of_eq (through_quotient a b c d H I p hp hk hf).symm)
    simpa only [empty_union,count_empty,Nat.card_fin] using st

lemma top_sign {n : ℕ} (H : Finset (Sym2 (Fin n))) (a b c d : Fin n) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 (Fin n))) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    0 ≤ Z H ∅ ∅ ↔
    let X := fun R => if CE a b R then (1:ℤ) else 0
    let Y := fun R => if CE c d R then (1:ℤ) else 0
    0 ≤ ∑ R ∈ H.powerset with
        R.card + CC R = n ∧ (H \ R).card + CC (H \ R) = n,
      (X R - X (H \ R)) * (Y R - Y (H \ R)) := by
  intro x y F Z
  let X := fun R => if CE a b R then (1:ℤ) else 0
  let Y := fun R => if CE c d R then (1:ℤ) else 0
  have h : Z H ∅ ∅ =
      ((∑ R ∈ H.powerset with
          R.card + CC R = n ∧ (H \ R).card + CC (H \ R) = n,
        (X R - X (H \ R)) * (Y R - Y (H \ R)) : ℤ) : ℝ) := by
    rw [sum_filter,Int.cast_sum]
    refine sum_congr rfl fun R hR => ?_
    have h₁ := rank_size R
    have h₂ := rank_size (H \ R)
    rw [Nat.card_fin] at h₁ h₂
    have hcard := card_sdiff_add_card_eq_card (mem_powerset.mp hR)
    have hw : H.card + CC R + CC (H \ R) = n+n ↔
        R.card + CC R = n ∧ (H \ R).card + CC (H \ R) = n := by omega
    simp only [empty_union,count_empty,Nat.card_fin,hw,F,x,y,X,Y,Int.cast_mul,
      Int.cast_sub,apply_ite (Int.cast : ℤ → ℝ),Int.cast_zero,Int.cast_one]
  have hcast (z : ℤ) : (0 : ℝ) ≤ z ↔ 0 ≤ z := by norm_cast
  rw [h,hcast]

/-- The full forest sign, with arbitrary tested pairs, is equivalent
to the sign on graphs in which every set of at least two edges has
deficiency at least two relative to twice its own graphic rank. -/
theorem sparse_iff :
    (∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
    let X := fun R => if CE a b R then (1:ℤ) else 0
    let Y := fun R => if CE c d R then (1:ℤ) else 0
    0 ≤ ∑ R ∈ H.powerset with
        R.card + CC R = n ∧ (H \ R).card + CC (H \ R) = n,
      (X R - X (H \ R)) * (Y R - Y (H \ R))) ↔
    (∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
    (∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2*CC P ≤ 2*n) →
    let X := fun R => if CE a b R then (1:ℤ) else 0
    let Y := fun R => if CE c d R then (1:ℤ) else 0
    0 ≤ ∑ R ∈ H.powerset with
        R.card + CC R = n ∧ (H \ R).card + CC (H \ R) = n,
      (X R - X (H \ R)) * (Y R - Y (H \ R))) := by
  constructor
  · exact fun h n H a b c d _ => h n H a b c d
  intro s n H a b c d
  apply (top_sign H a b c d).mp
  refine sparse_induct ?_ H.card n H a b c d rfl ∅
  intro r K u v w t hs _ _ _ _ _
  exact (top_sign K u v w t).mpr (s r K u v w t hs)

end Sparse
end OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1
