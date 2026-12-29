import TopSupport

namespace OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1

open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open OMA.R_random_cluster_connectivity_positive_correlation_R2 hiding H1 H2

/-!
The labels in K remain distinct even after contracting I. The test of
the sum of ranks is equivalent to requiring both colors to be independent
after their respective wirings. For intermediate results I and J may
differ and need not be independent.
-/
section Dense
variable {V : Type*} [Finite V] [DecidableEq V]

lemma budget_rel (I K : Finset (Sym2 V)) : CC I ≤ K.card + CC (I ∪ K) := by
  have := rank_size K
  have := rank_union I K
  omega

lemma budget_pair (I J K R : Finset (Sym2 V)) (hr : R ⊆ K) :
    CC I + CC J ≤ K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) := by
  have := budget_rel I R
  have := budget_rel J (K \ R)
  have := card_sdiff_add_card_eq_card hr
  omega

lemma sum_decompose {P Q : Finset (Sym2 V)} (hd : Disjoint P Q)
    (I J : Finset (Sym2 V)) (F : Finset (Sym2 V) → Finset (Sym2 V) → ℝ) :
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    Z (P ∪ Q) I J =
      ∑ A ∈ P.powerset, if P.card + CC (I ∪ A) + CC (J ∪ (P \ A)) = CC I + CC J
        then Z Q (I ∪ A) (J ∪ (P \ A)) else 0 := by
  intro Z
  unfold Z
  rw [separate_sum hd]
  refine sum_congr rfl fun A ha => ?_
  have ha' := mem_powerset.mp ha
  have h₁ := budget_pair I J P A ha'
  have hs := card_union_of_disjoint hd
  split
  · rename_i h
    refine sum_congr rfl fun B hb => ?_
    rw [color_compl hd ha' (mem_powerset.mp hb),← union_assoc,← union_assoc,hs]
    apply if_congr (by omega) <;> rfl
  · rename_i h
    refine sum_eq_zero fun B hb => ?_
    rw [color_compl hd ha' (mem_powerset.mp hb),← union_assoc,← union_assoc,hs]
    have := budget_pair (I ∪ A) (J ∪ (P \ A)) Q B (mem_powerset.mp hb)
    exact if_neg (by omega)

lemma flip_rel (F : Finset (Sym2 V) → Finset (Sym2 V) → ℝ)
    (hs : ∀ R B, F R B = F B R) (K I J : Finset (Sym2 V)) :
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    Z K I J = Z K J I := by
  intro Z
  unfold Z
  refine sum_bij' (fun R _ => K \ R) (fun R _ => K \ R)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
  intro R hR
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hR),hs]
  apply if_congr (by omega) <;> rfl

lemma single_rel (F : Finset (Sym2 V) → Finset (Sym2 V) → ℝ)
    (hs : ∀ R B, F R B = F B R)
    (K I : Finset (Sym2 V)) (e : Sym2 V) (he : e ∉ K)
    (he' : CC (insert e I) + 1 = CC I) :
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    Z (insert e K) I I = 2 * Z K I (insert e I) := by
  intro Z
  have h : Z K I (insert e I) = Z K (insert e I) I := flip_rel F hs K I (insert e I)
  rw [two_mul]
  conv_rhs => rhs; rw [h]
  unfold Z
  rw [color_insert he (fun R B =>
    if (insert e K).card + CC (I ∪ R) + CC (I ∪ B) = CC I + CC I
      then F (I ∪ R) (I ∪ B) else 0)]
  simp only [union_insert,insert_union,card_insert_of_notMem he]
  congr 1 <;> apply sum_congr rfl <;> intro R _ <;> apply if_congr (by omega) <;> rfl

lemma copy_span {A B : Finset (Sym2 V)} (h : A ⊆ B) (hc : CC A = CC B)
    (R : Finset (Sym2 V)) :
    CC (A ∪ R) = CC (B ∪ R) ∧ ∀ u v, CE u v (A ∪ R) ↔ CE u v (B ∪ R) := by
  have ht : A ∪ R ⊆ B ∪ R := union_subset_union h (Subset.refl R)
  have h₁ := rank_gain h R
  rw [union_comm R,union_comm R] at h₁
  have h₂ := count_anti ht
  have h₃ : CC (A ∪ R) = CC (B ∪ R) := by omega
  exact ⟨h₃,eq_count_conn ht h₃⟩

lemma copy_left (a b c d : V) {A B : Finset (Sym2 V)} (h : A ⊆ B)
    (hc : CC A = CC B) (Q J : Finset (Sym2 V)) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    Z Q A J = Z Q B J := by
  intro x y F Z
  refine sum_congr rfl fun R _ => ?_
  obtain ⟨hc',he⟩ := copy_span h hc R
  simp only [hc,hc',F,x,y,he]

lemma one_edge_missing {A P : Finset (Sym2 V)} (ha : A ⊆ P)
    (hc : CC A = CC P + 1) :
    ∃ e ∈ P, CC (insert e A) = CC P := by
  by_contra! h
  have hw : CC (A ∪ P) = CC A := by
    apply covered_count
    intro u v he
    have hi := count_insert A u v
    by_contra hn
    rw [if_neg hn] at hi
    exact h _ he (by omega)
  rw [union_eq_right.mpr ha] at hw
  omega

/-- The boundary of each surviving split of P is either two identical
wirings, or one shared wiring and one switchable edge. -/
lemma dense_oriented (a b c d : V) {P Q : Finset (Sym2 V)}
    (hd : Disjoint P Q) (hm : 2 ≤ P.card) (I A B : Finset (Sym2 V))
    (hA : A ⊆ I ∪ P) (hB : B ⊆ I ∪ P)
    (h₁ : CC A = CC (I ∪ P)) (h₂ : CC B ≤ CC (I ∪ P) + 1)
    (hI : I ⊆ B) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    (∀ K : Finset (Sym2 V), K.card < (P ∪ Q).card → ∀ C, 0 ≤ Z K C C) →
    0 ≤ Z Q A B := by
  intro x y F Z small
  have hs : ∀ R B, F R B = F B R := by intros; unfold F; ring
  have hd' := card_union_of_disjoint hd
  have ht : Z Q A B = Z Q (I ∪ P) B := copy_left a b c d hA h₁ Q B
  rw [ht,show Z Q (I ∪ P) B = Z Q B (I ∪ P) from flip_rel F hs _ _ _]
  by_cases he : CC B = CC (I ∪ P)
  · rw [show Z Q B (I ∪ P) = Z Q (I ∪ P) (I ∪ P) from copy_left a b c d hB he Q _]
    exact small Q (by omega) _
  have := count_anti hB
  obtain ⟨e,he',hc⟩ := one_edge_missing hB (by omega)
  have heP : e ∈ P := by
    rcases mem_union.mp he' with h | h
    · rw [insert_eq_of_mem (hI h)] at hc
      exact (he hc).elim
    · exact h
  have heQ : e ∉ Q := fun h => disjoint_left.mp hd heP h
  have hw : Z (insert e Q) B B = 2 * Z Q B (insert e B) :=
    single_rel F hs _ _ e heQ (by omega)
  have hz := small (insert e Q) (by rw [card_insert_of_notMem heQ];omega) B
  have heq : Z Q (insert e B) B = Z Q (I ∪ P) B :=
    copy_left a b c d (insert_subset he' hB) hc Q _
  have hf (C : Finset (Sym2 V)) : Z Q C B = Z Q B C := flip_rel F hs Q _ _
  rw [hf,hf] at heq
  linarith only [hw,heq,hz]

theorem dense_reduction (a b c d : V) {P Q : Finset (Sym2 V)}
    (hd : Disjoint P Q) (hm : 2 ≤ P.card) (I : Finset (Sym2 V))
    (hdense : 2 * CC I ≤ P.card + 2 * CC (I ∪ P) + 1) :
    let x := fun A => if CE a b A then (1:ℝ) else 0
    let y := fun A => if CE c d A then (1:ℝ) else 0
    let F := fun A B => (x A - x B) * (y A - y B)
    let Z := fun (K I J : Finset (Sym2 V)) =>
      ∑ R ∈ K.powerset, if K.card + CC (I ∪ R) + CC (J ∪ (K \ R)) = CC I + CC J
        then F (I ∪ R) (J ∪ (K \ R)) else 0
    (∀ K : Finset (Sym2 V), K.card < (P ∪ Q).card → ∀ C, 0 ≤ Z K C C) →
    0 ≤ Z (P ∪ Q) I I := by
  intro x y F Z small
  have hs : ∀ R B, F R B = F B R := by intros; unfold F; ring
  rw [show Z (P ∪ Q) I I = _ from sum_decompose hd I I F]
  refine sum_nonneg fun A ha => ?_
  split
  swap
  · exact le_rfl
  rename_i h
  have ha' := union_subset_union (Subset.refl I) (mem_powerset.mp ha)
  have hb' : I ∪ (P \ A) ⊆ I ∪ P := union_subset_union (Subset.refl I) sdiff_subset
  have h₁ := count_anti ha'
  have h₂ := count_anti hb'
  rcases (show CC (I ∪ A) = CC (I ∪ P) ∨ CC (I ∪ (P \ A)) = CC (I ∪ P) by omega) with H | H
  · exact dense_oriented a b c d hd hm I _ _ ha' hb' H (by omega) subset_union_left small
  change 0 ≤ Z Q (I ∪ A) (I ∪ (P \ A))
  rw [show Z Q (I ∪ A) (I ∪ (P \ A)) = Z Q (I ∪ (P \ A)) (I ∪ A) from flip_rel F hs _ _ _]
  exact dense_oriented a b c d hd hm I _ _ hb' ha' H (by omega) subset_union_left small

end Dense
end OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1
