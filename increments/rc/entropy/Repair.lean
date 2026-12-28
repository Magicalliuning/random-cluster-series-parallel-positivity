import Graph
import Rank

noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC
open Rank

variable {V : Type*} [Fintype V] {A B : Cfg V} {c d : V}

lemma closed_union {D T : Cfg V} (h : ∀ e ∈ D, componentCount (insert e T) = componentCount T) :
    componentCount (D ∪ T) = componentCount T := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e D _ ih =>
    rw [insert_union, redundant_insert e subset_union_right (h e (mem_insert_self _ _))]
    exact ih (fun i hi => h _ (mem_insert_of_mem hi))

/-- Cut the blue connection while keeping every blue edge redundant in red.
The entire cut costs only one blue component. -/
lemma cut_stage (ha : ¬ connectivityEvent c d A) (hb : connectivityEvent c d B) :
    ∃ T ⊆ B, A ∩ B ⊆ T ∧ ¬ connectivityEvent c d T ∧
      componentCount T = componentCount B + 1 ∧
      componentCount (A ∪ (B \ T)) < componentCount A := by
  let I := B.filter fun e => componentCount (insert e A) = componentCount A
  have hi : ¬ connectivityEvent c d I :=
    fun h => ha (extend_closed (fun _ he => (mem_filter.mp he).2) h)
  let S := B.powerset.filter fun T => I ⊆ T ∧ ¬ connectivityEvent c d T
  have hn : S.Nonempty :=
    ⟨I,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), Subset.refl _,hi⟩⟩
  obtain ⟨T,ht,hm⟩ := exists_max_image S Finset.card hn
  obtain ⟨htb,hit,hnt⟩ := mem_filter.mp ht
  have htb' := mem_powerset.mp htb
  have hp : ∀ e ∈ B \ T, connectivityEvent c d (insert e T) := by
    intro e he
    obtain ⟨heB,heT⟩ := mem_sdiff.mp he
    by_contra h
    have h' := hm (insert e T) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset heB htb'),hit.trans (subset_insert e T),h⟩)
    rw [card_insert_of_notMem heT] at h'
    omega
  refine ⟨T,htb',?_,hnt,?_,?_⟩
  · intro e he
    obtain ⟨heA,heB⟩ := mem_inter.mp he
    exact hit (mem_filter.mpr ⟨heB,by rw [insert_eq_of_mem heA]⟩)
  · let W := insert s(c,d) T
    have htW : T ⊆ W := subset_insert _ _
    have hw : connectivityEvent c d W := mem_conn (mem_insert_self _ _)
    have hred : ∀ e ∈ B, componentCount (insert e W) = componentCount W := by
      intro e he
      by_cases h : e ∈ T
      · rw [insert_eq_of_mem (htW h)]
      exact pivot_exchange e htW hnt (hp _ (mem_sdiff.mpr ⟨he,h⟩)) hw
    have h := closed_union hred
    unfold W at h
    rw [union_insert, union_eq_left.mpr htb'] at h
    have h₁ := count_insert B c d
    have h₂ := count_insert T c d
    rw [if_pos hb] at h₁
    rw [if_neg hnt] at h₂
    omega
  · obtain ⟨e,he⟩ := sdiff_nonempty.mpr (show ¬ B ⊆ T from fun h => hnt (inc_conn h hb))
    have hne : componentCount (insert e A) ≠ componentCount A :=
      fun h => (mem_sdiff.mp he).2 (hit (mem_filter.mpr ⟨(mem_sdiff.mp he).1,h⟩))
    exact (count_anti (insert_subset (mem_union_right A he) subset_union_left)).trans_lt
      (lt_of_le_of_ne (count_anti (subset_insert _ _)) hne)

/-- Move only rank-increasing edges into the first configuration until it connects. -/
lemma finish_stage (h : connectivityEvent c d (A ∪ B)) :
    ∃ R S : Cfg V, A ⊆ R ∧ R ⊆ A ∪ B ∧ S ⊆ B ∧ connectivityEvent c d R ∧
      inc A + inc B = inc R + inc S ∧
      componentCount R + componentCount S ≤ componentCount A + componentCount B := by
  induction B using Finset.strongInductionOn generalizing A with
  | _ B ih =>
    by_cases ha : connectivityEvent c d A
    · exact ⟨A,B,Subset.refl _,subset_union_left,Subset.refl _,ha,rfl,le_rfl⟩
    have hn : ¬ ∀ e ∈ A ∪ B, componentCount (insert e A) = componentCount A :=
      fun hh => ha (extend_closed hh h)
    push Not at hn
    obtain ⟨e,he,hne⟩ := hn
    have heA : e ∉ A := fun he' => hne (by rw [insert_eq_of_mem he'])
    have heB := (mem_union.mp he).resolve_left heA
    have hu : insert e A ∪ B.erase e = A ∪ B := by
      rw [insert_union, ← union_insert, insert_erase heB]
    obtain ⟨R,S,har,hr,hs,hc,hi,hk⟩ :=
      ih (B.erase e) (erase_ssubset heB) (A := insert e A) (by rw [hu]; exact h)
    rw [hu] at hr
    refine ⟨R,S,(subset_insert _ _).trans har,hr,hs.trans (erase_subset _ _),hc,?_,hk.trans ?_⟩
    · rw [← hi]
      have hiB : inc B = Pi.single e 1 + inc (B.erase e) := by
        unfold inc
        exact (add_sum_erase _ _ heB).symm
      rw [hiB, show inc (insert e A) = Pi.single e 1 + inc A from sum_insert heA]
      ac_rfl
    · have h₁ := lt_of_le_of_ne (count_anti (subset_insert _ _)) hne
      induction e using Sym2.ind with
      | _ u v =>
        have h₂ := count_insert (B.erase s(u,v)) u v
        rw [insert_erase heB] at h₂
        split at h₂ <;> omega

theorem repair (ha : ¬ connectivityEvent c d A) (hb : connectivityEvent c d B) :
    ∃ R S : Cfg V, A ⊆ R ∧ R ⊆ A ∪ B ∧ S ⊆ B ∧
      connectivityEvent c d R ∧ ¬ connectivityEvent c d S ∧
      inc A + inc B = inc R + inc S ∧
      componentCount R + componentCount S ≤ componentCount A + componentCount B := by
  obtain ⟨T,ht,hi,hnt,hkt,hkr⟩ := cut_stage ha hb
  have hu : A ∪ (B \ T) ∪ T = A ∪ B := by rw [union_assoc, sdiff_union_of_subset ht]
  obtain ⟨R,S,hr,hr',hs,hc,he,hk⟩ :=
    finish_stage (A := A ∪ (B \ T)) (B := T) (c := c) (d := d)
      (by rw [hu]; exact inc_conn subset_union_right hb)
  rw [hu] at hr'
  refine ⟨R,S,subset_union_left.trans hr,hr',hs.trans ht,hc,
    fun h => hnt (inc_conn hs h),?_,by omega⟩
  rw [← he]
  ext e
  simp only [Pi.add_apply, inc_eq, mem_union, mem_sdiff]
  by_cases ha' : e ∈ A <;> by_cases hb' : e ∈ B <;> by_cases ht' : e ∈ T <;>
    first | exact False.elim (hb' (ht ht')) |
            exact False.elim (ht' (hi (mem_inter.mpr ⟨ha',hb'⟩))) |
            simp [ha',hb',ht']

end RC
