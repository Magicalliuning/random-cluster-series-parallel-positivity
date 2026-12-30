import HubDumbbellExt

/-!
Removing the unmarked components of order one and two simultaneously.
This argument does not use a bound on the size of the rest or a
seven-vertex theorem. No changes to the retained activities are made.
-/

noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
namespace RC.Hub
open RC.Hub.Base

namespace Support
variable {V : Type*}

/-- A vertex on a two-edge path of distinct unmarked vertices. It can
be either the middle or an endpoint. -/
def InternalTriple (E : Ed V) (a : Quad V) (u : V) : Prop :=
  Unmarked a u ∧ ∃ v w, Unmarked a v ∧ Unmarked a w ∧
    u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ s(u,v) ∈ E ∧ (s(u,w) ∈ E ∨ s(v,w) ∈ E)

lemma triple_mono {E K : Ed V} (h : K ⊆ E) {a : Quad V} {u : V}
    (hK : InternalTriple K a u) : InternalTriple E a u := by
  obtain ⟨hu,v,w,hv,hw,h₁,h₂,h₃,he,hf⟩ := hK
  exact ⟨hu,v,w,hv,hw,h₁,h₂,h₃,h he,hf.imp (fun hu => h hu) (fun hv => h hv)⟩

lemma paired_excluded {E : Ed V} {a : Quad V} {u v : V}
    (h : Dumbbell E a u v) : ¬ InternalTriple E a v := by
  rintro ⟨_,x,y,hx,hy,hvx,hvy,hxy,h₁,h₂⟩
  rcases h.2.2.2.2 x h₁ with he|⟨i,hi⟩
  · subst x
    rcases h₂ with h₂|h₂
    · rcases h.2.2.2.2 y h₂ with he|⟨i,hi⟩
      · exact hxy he.symm
      · exact hy i hi
    · rcases h.2.2.2.1 y h₂ with he|⟨i,hi⟩
      · exact hvy he.symm
      · exact hy i hi
  · exact hx i hi

lemma outside_cases (E : Ed V) (a : Quad V) (hl : ∀ x, s(x,x) ∉ E)
    (u : V) (hu : Unmarked a u) (hn : ¬ InternalTriple E a u) :
    Center E a u ∨ ∃ v, Dumbbell E a u v ∧ ¬ InternalTriple E a v := by
  by_cases h : ∃ v, s(u,v) ∈ E ∧ Unmarked a v
  swap
  · left
    refine ⟨hu,fun x hx => ?_⟩
    by_contra! hm
    exact h ⟨x,hx,hm⟩
  obtain ⟨v,he,hv⟩ := h
  have huv : u ≠ v := by rintro rfl; exact hl u he
  have hp : Dumbbell E a u v := by
    refine ⟨huv,hu,hv,?_,?_⟩
    · intro x hx
      by_contra! hbad
      have hx' : u ≠ x := by rintro rfl; exact hl u hx
      exact hn ⟨hu,v,x,hv,hbad.2,huv,hx',hbad.1.symm,he,.inl hx⟩
    · intro x hx
      by_contra! hbad
      have hx' : v ≠ x := by rintro rfl; exact hl v hx
      exact hn ⟨hu,v,x,hv,hbad.2,huv,hbad.1.symm,hx',he,.inr hx⟩
  exact .inr ⟨v,hp,paired_excluded hp⟩

variable [Fintype V]

def activeInterior (E : Ed V) (a : Quad V) : Finset V :=
  univ.filter (InternalTriple E a)

def keepVerts (E : Ed V) (a : Quad V) : Finset V :=
  univ.image a ∪ activeInterior E a

lemma contains (E : Ed V) (a : Quad V) (i) : a i ∈ keepVerts E a :=
  mem_union_left _ (mem_image_of_mem a (mem_univ i))

lemma outside (E : Ed V) (a : Quad V) (x : V) :
    x ∉ keepVerts E a ↔ Unmarked a x ∧ ¬InternalTriple E a x := by
  simp [keepVerts,activeInterior,Unmarked]

def induced (E : Ed V) (S : Finset V) := E.filter (fun e => ∀ x ∈ e, x ∈ S)

lemma keep_card (E : Ed V) (a : Quad V) (ha : Function.Injective a) :
    (keepVerts E a).card = 4 + (activeInterior E a).card := by
  have hd : Disjoint (univ.image a) (activeInterior E a) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2.1 i rfl
  rw [keepVerts,card_union_of_disjoint hd,card_image_of_injective univ ha,card_univ,Fintype.card_fin]

lemma sub_induced {E : Ed V} {S : Finset V} : induced E S ⊆ E := by
  intro i hi
  simp only [induced,mem_filter] at hi
  exact hi.1

lemma endpoints {E : Ed V} {S : Finset V} {x y : V} (h : s(x,y) ∈ induced E S) :
    x ∈ S ∧ y ∈ S := by
  simp only [induced,mem_filter] at h
  exact ⟨h.2 _ (by simp),h.2 _ (by simp)⟩

lemma retain_one (E : Ed V) (S : Finset V) (u : V) (hu : u ∉ S) :
    induced E S ⊆ trim E u := by
  intro e he
  simp only [induced,mem_filter] at he
  simp only [trim,mem_filter]
  exact ⟨he.1,fun h => hu (he.2 _ h)⟩

lemma retain_two (E : Ed V) (S : Finset V) (u v : V) (hu : u ∉ S) (hv : v ∉ S) :
    induced E S ⊆ trim2 E u v := by
  intro e he
  simp only [induced,mem_filter] at he
  simp only [trim2,mem_filter]
  exact ⟨he.1,fun h => hu (he.2 _ h),fun h => hv (he.2 _ h)⟩

/-- Keep exactly the marks and the unmarked components of order at least
three. Any sign certificate on this induced graph lifts to the full graph. -/
theorem restore_small (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1)
    (hl : ∀ x, s(x,x) ∉ E) (hz : ∀ e ∈ E, 0 ≤ z e)
    (h : 0 ≤ (baseLaw (induced E (keepVerts E a)) z q a).cov) :
    0 ≤ (baseLaw E z q a).cov := by
  let S := keepVerts E a
  let D := induced E S
  suffices aux : ∀ K : Ed V, K ⊆ E → D ⊆ K → 0 ≤ (baseLaw K z q a).cov from
    aux E (Subset.refl _) sub_induced
  intro K
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    intro hK hd
    by_cases he : K ⊆ D
    · rw [Subset.antisymm he hd]
      exact h
    have ho : ∃ u ∉ S, ∃ w, s(u,w) ∈ K := by
      obtain ⟨e,hek,hne⟩ := Finset.not_subset.mp he
      induction e using Sym2.ind with
      | _ u v =>
        by_cases hu : u ∈ S
        · by_cases hv : v ∈ S
          · apply False.elim
            apply hne
            simp only [D,induced,mem_filter]
            exact ⟨hK hek,fun x hx => (Sym2.mem_iff.mp hx).elim (fun he => he.symm ▸ hu) (fun he => he.symm ▸ hv)⟩
          · exact ⟨v,hv,u,by rwa [Sym2.eq_swap]⟩
        exact ⟨u,hu,v,hek⟩
    obtain ⟨u,hu,w,hw⟩ := ho
    obtain ⟨hua,hnt⟩ := (outside E a u).mp hu
    have hkz : ∀ e ∈ K, 0 ≤ z e := fun e he => hz e (hK he)
    rcases outside_cases E a hl u hua hnt with hc|⟨v,hb,hv⟩
    · have hc' : Center K a u := ⟨hua,fun t ht => hc.2 t (hK ht)⟩
      have hlt : trim K u ⊂ K :=
        (ssubset_iff_of_subset (trim_sub K u)).mpr ⟨_,hw,trimmed K u w⟩
      apply star_between z q u a (trimmed K u) hua ha hlt.1 (subset_star hc') hq hq' hkz
      apply ih (trim K u) hlt (hlt.1.trans hK)
      intro e he
      have hm := retain_one E S u hu he
      simp only [trim,mem_filter] at hm ⊢
      exact ⟨hd he,hm.2⟩
    have hv' : v ∉ S := (outside E a v).mpr ⟨hb.2.2.1,hv⟩
    have hb' : Dumbbell K a u v := ⟨hb.1,hb.2.1,hb.2.2.1,
      fun t ht => hb.2.2.2.1 t (hK ht),fun t ht => hb.2.2.2.2 t (hK ht)⟩
    have hlt : trim2 K u v ⊂ K :=
      (ssubset_iff_of_subset (trim2_sub K u v)).mpr ⟨_,hw,trim2_iso_u K u v w⟩
    apply dumbbell_between z q u v a hb.1 (trim2_iso_u K u v) (trim2_iso_v K u v)
      hb.2.1 hb.2.2.1 ha hlt.1 (subset_dumbbell hb') hq hq' hkz
    apply ih (trim2 K u v) hlt (hlt.1.trans hK)
    intro e he
    have hm := retain_two E S u v hu hv' he
    simp only [trim2,mem_filter] at hm ⊢
    exact ⟨hd he,hm.2⟩

end Support
end RC.Hub
