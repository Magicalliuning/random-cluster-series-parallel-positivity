import HubRatioPins

/-!
From a negative connectivity comparison to a strict decrease under
one wiring, on a smaller edge set. The second query stays fixed.
The descent only exposes edges at the current first root. Its final
forced edges can all be returned to finite positive activities.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming connectivityEvent → CE
namespace RC.Adverse
open RC.Hub RC.Hub.Base RC.Relative
variable {V : Type*} [Fintype V] {E I : Ed V} {q : ℝ} {z : Sym2 V → ℝ}
  {X : Event V} {e : Sym2 V}

def Decrease (E I : Ed V) (q : ℝ) (z : Sym2 V → ℝ) (e : Sym2 V) (X : Event V) :=
  μ E z q (insert e I) X * Z E z q I <
    μ E z q I X * Z E z q (insert e I)

lemma unpin_one {f : Sym2 V} (hf : f ∉ E) (hz : ∀ i ∈ E, 0 < z i)
    (h : Decrease E (insert f I) q z e X) :
    ∃ w : Sym2 V → ℝ, (∀ i ∈ insert f E, 0 < w i) ∧
      (∀ i ∈ E, w i = z i) ∧ Decrease (insert f E) I q w e X := by
  let F := fun J P => μ E z q J P
  let H := fun J P => μ E z q (insert f J) P
  let U := insert e I
  let B : Event V := allEvent
  let a := F U X * F I B - F I X * F U B
  let b := H U X * F I B + F U X * H I B - H I X * F U B - F I X * H U B
  let c := H U X * H I B - H I X * H U B
  have hc : c < 0 := by
    apply sub_neg.mpr
    rw [Decrease,insert_comm e f] at h
    exact h
  by_contra! hn
  refine hc.not_ge (leading (a := a) (b := b) ?_)
  intro t ht
  let w := fun i => if i = f then t else z i
  have hw : ∀ i ∈ E, w i = z i := fun i hi => if_neg (fun he : i = f => hf (he ▸ hi))
  have hp : ∀ i ∈ insert f E, 0 < w i := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simpa [w] using ht
    rw [hw i hi]
    exact hz i hi
  have heq (J : Ed V) (P : Event V) :
      μ (insert f E) w q J P = F J P + t * H J P := by
    rw [mass_insert E w q J P hf,mass_same J q P hw,mass_same (insert f J) q P hw,
      show w f = t from if_pos rfl]
  have ht' : μ (insert f E) w q I X * μ (insert f E) w q U B ≤
      μ (insert f E) w q U X * μ (insert f E) w q I B := le_of_not_gt (hn w hp hw)
  rw [heq,heq,heq,heq] at ht'
  unfold a b c
  linarith only [ht']

theorem unpin (hd : Disjoint E I) (hz : ∀ i ∈ E, 0 < z i) (h : Decrease E I q z e X) :
    ∃ w : Sym2 V → ℝ, (∀ i ∈ E ∪ I, 0 < w i) ∧
      (∀ i ∈ E, w i = z i) ∧ Decrease (E ∪ I) ∅ q w e X := by
  induction I using Finset.induction_on generalizing E z with
  | empty => exact ⟨z,by simpa using hz,fun _ _ => rfl,by simpa using h⟩
  | @insert f I hf ih =>
    obtain ⟨hne,hdi⟩ := disjoint_insert_right.mp hd
    obtain ⟨w,hw,heq,hd'⟩ := unpin_one hne hz h
    obtain ⟨v,hv,hvw,hv'⟩ := ih (disjoint_insert_left.mpr ⟨hf,hdi⟩) hw hd'
    rw [union_insert,← insert_union]
    exact ⟨v,hv,fun i hi => (hvw i (mem_insert_of_mem hi)).trans (heq i hi),hv'⟩

/-- A bad first query has to leave its current forced component. -/
lemma exit_exists (a b : V) (hq : 0 < q) (hz : ∀ i ∈ E, 0 < z i)
    (hb : ¬ good E I (CE a b) X q z) (hx : Up X) :
    ∃ e ∈ E, ∃ u v, e = s(u,v) ∧ CE a u I := by
  by_contra hn
  have h0 := no_exit I E a hn (Subset.refl E) (top_event hq hz (conn_up a b) hx hb).1
  have hall (A : Ed V) : CE a b (I ∪ A) := inc_conn subset_union_left h0
  have he : μ E z q I (CE a b) = μ E z q I allEvent := by simp [μ,hall,allEvent]
  have he' : μ E z q I (both (CE a b) X) = μ E z q I X := by simp [μ,hall,both]
  exact hb (by rw [good,he,he',mul_comm])

theorem descend (hq : 0 < q) (hq' : q < 1) (hd : Disjoint E I)
    (hz : ∀ i ∈ E, 0 < z i) (a b : V) (hx : Up X) (hb : ¬ good E I (CE a b) X q z) :
    ∃ (K J : Ed V) (f : Sym2 V), Disjoint K J ∧ K ⊆ E ∧
      f ∈ E ∧ f ∉ K ∪ J ∧ K ∪ J ⊆ E ∪ I ∧ Decrease K J q z f X := by
  induction E using Finset.strongInductionOn generalizing I with
  | _ E ih =>
    obtain ⟨_,he,u,v,rfl,hr⟩ := exit_exists a b hq hz hb hx
    let f := s(u,v)
    let T := E.erase f
    have hT : T ⊆ E := erase_subset _ _
    have ht : T ⊂ E := erase_ssubset he
    have hw : ∀ i ∈ T, 0 < z i := fun i hi => hz i (hT hi)
    have hd' : Disjoint T (insert f I) :=
      disjoint_insert_right.mpr ⟨notMem_erase _ _,hd.mono_left hT⟩
    have hsub : T ∪ insert f I ⊆ E ∪ I := by
      rw [union_insert,← insert_union,show insert f T = E from insert_erase he]
    by_cases hd0 : good T I (CE a b) X q z
    · by_cases hd1 : good T (insert f I) (CE a b) X q z
      · refine ⟨T,I,f,hd.mono_left hT,hT,he,?_,union_subset_union hT (Subset.refl _),?_⟩
        · intro hm
          rcases mem_union.mp hm with ht'|hi
          · exact (notMem_erase _ _) ht'
          exact disjoint_left.mp hd he hi
        by_contra hn
        have hX : μ T z q I X * Z T z q (insert f I) ≤
            μ T z q (insert f I) X * Z T z q I := le_of_not_gt hn
        have hY : μ T z q I (CE a b) * Z T z q (insert f I) ≤
            μ T z q (insert f I) (CE a b) * Z T z q I :=
          pin_mono T z q hq hq' (fun i hi => (hw i hi).le) a b u v I hr
        have hp (J : Ed V) : 0 < Z T z q J := mass_pos (P := allEvent) (I := J) hq hw trivial
        apply hb
        have hff : f ∉ T := notMem_erase _ _
        rw [← show insert f T = E from insert_erase he, good]
        simp only [mass_insert T z q _ _ hff]
        exact mix_aligned (hp I) (hp _) (hz f he).le hd0 hd1 hY hX
      obtain ⟨K,J,g,h₁,h₂,h₃,h₄,h₅,h₆⟩ := ih _ ht hd' hw hd1
      exact ⟨K,J,g,h₁,h₂.trans hT,hT h₃,h₄,h₅.trans hsub,h₆⟩
    obtain ⟨K,J,g,h₁,h₂,h₃,h₄,h₅,h₆⟩ := ih _ ht (hd.mono_left hT) hw hd0
    exact ⟨K,J,g,h₁,h₂.trans hT,hT h₃,h₄,h₅.trans (union_subset_union hT (Subset.refl _)),h₆⟩

end RC.Adverse
