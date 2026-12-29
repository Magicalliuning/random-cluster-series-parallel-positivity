import Fiber
noncomputable section
open Finset Real
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC
open Rank
variable {V : Type*} [Fintype V] {A B P : Cfg V} {c d : V}

lemma finish_avoiding (hp : P ⊆ B) (h : connectivityEvent c d (A ∪ (B \ P))) :
    ∃ R S : Cfg V, A ⊆ R ∧ R ⊆ A ∪ (B \ P) ∧ S ⊆ B ∧ P ⊆ S ∧ connectivityEvent c d R ∧
      inc A + inc B = inc R + inc S ∧
      componentCount R + componentCount S ≤ componentCount A + componentCount B := by
  induction B using Finset.strongInductionOn generalizing A with
  | _ B ih =>
    by_cases ha : connectivityEvent c d A
    · exact ⟨A,B,Subset.refl _,subset_union_left,Subset.refl _,hp,ha,rfl,le_rfl⟩
    have hn : ¬ ∀ e ∈ A ∪ (B \ P), componentCount (insert e A) = componentCount A :=
      fun hh => ha (extend_closed hh h)
    push Not at hn
    obtain ⟨e,he,hne⟩ := hn
    have heA : e ∉ A := fun he' => hne (by rw [insert_eq_of_mem he'])
    have hef := (mem_union.mp he).resolve_left heA
    obtain ⟨heB,heP⟩ := mem_sdiff.mp hef
    have hu : insert e A ∪ (B.erase e \ P) = A ∪ (B \ P) := by
      ext i
      by_cases hi : i = e
      · subst i; simp [heB,heP]
      · simp [hi]
    obtain ⟨R,S,har,hr,hs,hps,hc,hi,hk⟩ := ih (B.erase e) (erase_ssubset heB)
      (A := insert e A) (subset_erase.mpr ⟨hp,heP⟩) (by rw [hu]; exact h)
    rw [hu] at hr
    refine ⟨R,S,(subset_insert _ _).trans har,hr,hs.trans (erase_subset _ _),hps,hc,?_,hk.trans ?_⟩
    · rw [← hi]
      have hiB : inc B = Pi.single e 1 + inc (B.erase e) := (add_sum_erase _ _ heB).symm
      rw [hiB, show inc (insert e A) = Pi.single e 1 + inc A from sum_insert heA]
      ac_rfl
    · have h₁ := lt_of_le_of_ne (count_anti (subset_insert _ _)) hne
      induction e using Sym2.ind with
      | _ u v =>
        have h₂ := count_insert (B.erase s(u,v)) u v
        rw [insert_erase heB] at h₂
        split at h₂ <;> omega

lemma protected_repair (hp : P ⊆ B) (hpin : A ∩ B ⊆ P) (hp0 : ¬ connectivityEvent c d P)
    (h : connectivityEvent c d (A ∪ (B \ P))) :
    ∃ R S : Cfg V, A ⊆ R ∧ R ⊆ A ∪ (B \ P) ∧ S ⊆ B ∧ P ⊆ S ∧
      connectivityEvent c d R ∧ ¬ connectivityEvent c d S ∧
      inc A + inc B = inc R + inc S ∧
      componentCount R + componentCount S ≤ componentCount A + componentCount B + 1 := by
  obtain ⟨R,S,ha,hr,hs,hpS,hy,hi,hk⟩ := finish_avoiding hp h
  by_cases hc : connectivityEvent c d S
  · obtain ⟨T,ht,hi',hnt,hkt,_⟩ := cut_stage hp0 hc
    have hpt : P ⊆ T := (subset_inter (Subset.refl _) hpS).trans hi'
    have hk' : R ∩ S ⊆ T := by
      rw [← (same_inc hi).2]
      exact hpin.trans hpt
    refine ⟨R ∪ (S \ T),T,ha.trans subset_union_left,union_subset hr ?_,ht.trans hs,hpt,
      inc_conn subset_union_left hy,hnt,?_,?_⟩
    · exact (sdiff_subset_sdiff hs hpt).trans subset_union_right
    · rw [hi]
      ext e
      simp only [Pi.add_apply,inc_eq,mem_union,mem_sdiff]
      by_cases hu : e ∈ R <;> by_cases hv : e ∈ S <;> by_cases hw : e ∈ T <;>
        first | exact False.elim (hv (ht hw)) |
                exact False.elim (hw (hk' (mem_inter.mpr ⟨hu,hv⟩))) |
                simp [hu,hv,hw]
    · have := count_anti (show R ⊆ R ∪ (S \ T) from subset_union_left)
      omega
  · exact ⟨R,S,ha,hr,hs,hpS,hy,hc,hi,by omega⟩

variable {G : SimpleGraph V} {a b : V}

lemma reserve_target_sub (x x' : Src G a b c d)
    (hinc : (src G a b c d).useEdge x = (src G a b c d).useEdge x') :
    ∃ y : Dst G a b c d,
      (src G a b c d).useEdge x = (dst G a b c d).useEdge y ∧
      x.1.val \ x'.1.val ⊆ y.2.val \ y.1.val ∧
      y.2.val ⊆ x.1.val ∧ (src G a b c d).gain x - 1 ≤ (dst G a b c d).gain y := by
  let A := x.1.val
  let B := x.2.val
  let C := x'.1.val
  let D := x'.2.val
  have hh := same_inc (show inc A + inc B = inc C + inc D from hinc)
  obtain ⟨hA,_,hny⟩ := mem_filter.mp x.1.property
  obtain ⟨hB,hy,_⟩ := mem_filter.mp x.2.property
  obtain ⟨_,hx',_⟩ := mem_filter.mp x'.1.property
  obtain ⟨_,_,hnx'⟩ := mem_filter.mp x'.2.property
  have hi : B ∩ A ⊆ A ∩ D := by
    rw [inter_comm B,hh.2]
    exact subset_inter (by rw [← hh.2]; exact inter_subset_left) inter_subset_right
  have hc : C ⊆ B ∪ (A \ (A ∩ D)) := by
    intro e he
    by_cases hb : e ∈ B
    · exact mem_union_left _ hb
    have hU : e ∈ A ∪ B := by rw [hh.1]; exact mem_union_left _ he
    have hd : e ∉ D := by
      intro h
      have : e ∈ A ∩ B := by rw [hh.2]; exact mem_inter.mpr ⟨he,h⟩
      exact hb (mem_inter.mp this).2
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_union.mp hU).resolve_right hb,fun t => hd (mem_inter.mp t).2⟩)
  obtain ⟨R,S,hbr,hr,hs,hps,hx,hnx,he,hk⟩ := protected_repair
    (P := A ∩ D) inter_subset_left hi (fun h => hnx' (inc_conn inter_subset_right h))
    (inc_conn hc hx')
  have hrG := hr.trans (union_subset (mem_powerset.mp hB) (sdiff_subset.trans (mem_powerset.mp hA)))
  let y : Dst G a b c d :=
    (⟨R,mem_filter.mpr ⟨mem_powerset.mpr hrG,hx,inc_conn hbr hy⟩⟩,
     ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (hs.trans (mem_powerset.mp hA)),hnx,fun h => hny (inc_conn hs h)⟩⟩)
  refine ⟨y,?_,?_,hs,?_⟩
  · change inc A + inc B = inc R + inc S
    rwa [add_comm (inc A)]
  · change A \ C ⊆ S \ R
    intro i hi'
    obtain ⟨ha,hc'⟩ := mem_sdiff.mp hi'
    have hU : i ∈ C ∪ D := by rw [← hh.1]; exact mem_union_left _ ha
    have hAD := mem_inter.mpr ⟨ha,(mem_union.mp hU).resolve_left hc'⟩
    refine mem_sdiff.mpr ⟨hps hAD,fun ht => ?_⟩
    rcases mem_union.mp (hr ht) with hb | h
    · exact hc' (mem_inter.mp (show i ∈ C ∩ D by rw [← hh.2]; exact mem_inter.mpr ⟨ha,hb⟩)).1
    · exact (mem_sdiff.mp h).2 hAD
  · change -((componentCount A : ℝ) + componentCount B) - 1 ≤
      -((componentCount R : ℝ) + componentCount S)
    have hkn : (componentCount R : ℝ) + componentCount S ≤
        componentCount B + (componentCount A : ℝ) + 1 := by exact_mod_cast hk
    linarith

lemma reserve_target (x x' : Src G a b c d)
    (hinc : (src G a b c d).useEdge x = (src G a b c d).useEdge x') :
    ∃ y : Dst G a b c d,
      (src G a b c d).useEdge x = (dst G a b c d).useEdge y ∧
      x.1.val \ x'.1.val ⊆ y.2.val \ y.1.val ∧
      (src G a b c d).gain x - 1 ≤ (dst G a b c d).gain y := by
  obtain ⟨y,hy,hp,_,hk⟩ := reserve_target_sub x x' hinc
  exact ⟨y,hy,hp,hk⟩

end RC
