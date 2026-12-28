import Repair

noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC
open Rank

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (a b c d : V)

abbrev src := pair G (only (connectivityEvent a b) (connectivityEvent c d))
                     (only (connectivityEvent c d) (connectivityEvent a b))
abbrev dst := pair G (both (connectivityEvent a b) (connectivityEvent c d))
                     (neither (connectivityEvent a b) (connectivityEvent c d))
abbrev Src := ↥(keep G (only (connectivityEvent a b) (connectivityEvent c d))) ×
              ↥(keep G (only (connectivityEvent c d) (connectivityEvent a b)))
abbrev Dst := ↥(keep G (both (connectivityEvent a b) (connectivityEvent c d))) ×
              ↥(keep G (neither (connectivityEvent a b) (connectivityEvent c d)))

variable {G a b c d}

def improves (x : Src G a b c d) (y : Dst G a b c d) : Prop :=
  (src G a b c d).useEdge x = (dst G a b c d).useEdge y ∧
  (src G a b c d).gain x ≤ (dst G a b c d).gain y

lemma pack {x : Src G a b c d} {R S : Cfg V}
    (hr : R ⊆ G.edgeFinset) (hs : S ⊆ G.edgeFinset)
    (hrx : connectivityEvent a b R) (hry : connectivityEvent c d R)
    (hsx : ¬ connectivityEvent a b S) (hsy : ¬ connectivityEvent c d S)
    (he : inc x.1.val + inc x.2.val = inc R + inc S)
    (hk : componentCount R + componentCount S ≤ componentCount x.1.val + componentCount x.2.val) :
    ∃ y, improves x y ∧ y.1.val = R ∧ y.2.val = S := by
  refine ⟨(⟨R,mem_filter.mpr ⟨mem_powerset.mpr hr,hrx,hry⟩⟩,
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hs,hsx,hsy⟩⟩),⟨he,?_⟩,rfl,rfl⟩
  simp only [src, dst, pair, neg_le_neg_iff]
  exact_mod_cast hk

lemma first_choices (x : Src G a b c d) :
    (∃ y, improves x y ∧ y.2.val ⊆ x.2.val) ∧
    (∃ y, improves x y ∧ y.2.val ⊆ x.1.val) := by
  obtain ⟨hA,hx,hny⟩ := mem_filter.mp x.1.property
  obtain ⟨hB,hy,hnx⟩ := mem_filter.mp x.2.property
  have ha := mem_powerset.mp hA
  have hb := mem_powerset.mp hB
  constructor
  · obtain ⟨R,S,har,hr,hs,hyr,hys,hi,hk⟩ := repair hny hy
    obtain ⟨y,h,_,hS⟩ := pack (x := x) (hr.trans (union_subset ha hb)) (hs.trans hb)
      (inc_conn har hx) hyr (fun h => hnx (inc_conn hs h)) hys hi hk
    exact ⟨y,h,hS.symm ▸ hs⟩
  · obtain ⟨R,S,hbr,hr,hs,hxr,hxs,hi,hk⟩ := repair hnx hx
    rw [add_comm (inc x.2.val)] at hi
    rw [add_comm (componentCount x.2.val)] at hk
    obtain ⟨y,h,_,hS⟩ := pack (x := x) (hr.trans (union_subset hb ha)) (hs.trans ha)
      hxr (inc_conn hbr hy) hxs (fun h => hny (inc_conn hs h)) hi hk
    exact ⟨y,h,hS.symm ▸ hs⟩

omit [Fintype V] in
lemma same_inc {A B R S : Cfg V} (he : inc A + inc B = inc R + inc S) :
    A ∪ B = R ∪ S ∧ A ∩ B = R ∩ S := by
  constructor <;> ext i <;> have h := congrFun he i <;>
    simp only [Pi.add_apply,inc_eq,mem_union,mem_inter] at * <;> split_ifs at h <;>
    first | tauto | norm_num at h

lemma slide {R S : Cfg V} {e : Sym2 V} (hs : S ⊆ R) (hne : e ∉ S) (he : e ∈ R) :
    componentCount (R.erase e) + componentCount (insert e S) ≤
      componentCount R + componentCount S := by
  have hsr : S ⊆ R.erase e := subset_erase.mpr ⟨hs,hne⟩
  induction e using Sym2.ind with
  | _ u v =>
    have h₁ := count_insert (R.erase s(u,v)) u v
    rw [insert_erase he] at h₁
    have h₂ := count_insert S u v
    by_cases h : connectivityEvent u v S
    · rw [if_pos h] at h₂
      rw [if_pos (inc_conn hsr h)] at h₁
      omega
    · rw [if_neg h] at h₂
      split at h₁ <;> omega

/-- A collision of the two opposite repairs forces the meet and join.
Any edge on which a second input disagrees then gives a different repair. -/
theorem two_choices {x x' : Src G a b c d} (hne : x ≠ x')
    (hinc : (src G a b c d).useEdge x = (src G a b c d).useEdge x') :
    ∃ y z, improves x y ∧ improves x z ∧ y ≠ z := by
  obtain ⟨⟨y,hy,hyB⟩,⟨z,hz,hzA⟩⟩ := first_choices x
  by_cases hh : y = z
  · subst z
    let A := x.1.val
    let B := x.2.val
    let C := x'.1.val
    let D := x'.2.val
    let R := y.1.val
    let S := y.2.val
    have hxy := same_inc (show inc A + inc B = inc R + inc S from hy.1)
    have hxx := same_inc (show inc A + inc B = inc C + inc D from hinc)
    have hs : S = A ∩ B := Subset.antisymm (subset_inter hzA hyB)
      (hxy.2.symm ▸ (inter_subset_right (s₁ := R) (s₂ := S)))
    have hsr : S ⊆ R := by rw [hs,hxy.2]; exact inter_subset_left
    have hr : R = A ∪ B := by rw [hxy.1,union_eq_left.mpr hsr]
    have hsd : S = C ∩ D := hs.trans hxx.2
    have hrd : R = C ∪ D := hr.trans hxx.1
    have hdiff : ∃ e, (e ∈ A ∧ e ∉ C) ∨ (e ∈ C ∧ e ∉ A) := by
      by_contra! hn
      have hac : A = C := by ext e; exact ⟨(hn e).1,(hn e).2⟩
      have hbd : B = D := by
        have hi : inc A + inc B = inc C + inc D := hinc
        rw [hac] at hi
        have he := add_left_cancel hi
        ext e
        have h := congrFun he e
        simp only [inc_eq] at h
        split_ifs at h <;> first | tauto | norm_num at h
      exact hne (Prod.ext (Subtype.ext hac) (Subtype.ext hbd))
    obtain ⟨e,he⟩ := hdiff
    obtain ⟨hA,hx,hny⟩ := mem_filter.mp x.1.property
    obtain ⟨hB,hy',hnx⟩ := mem_filter.mp x.2.property
    obtain ⟨hC,hx',hny'⟩ := mem_filter.mp x'.1.property
    obtain ⟨hD,hy'',hnx'⟩ := mem_filter.mp x'.2.property
    have harr : A ⊆ R := hr.symm ▸ subset_union_left
    have hbrr : B ⊆ R := hr.symm ▸ subset_union_right
    have hcrr : C ⊆ R := hrd.symm ▸ subset_union_left
    have hdrr : D ⊆ R := hrd.symm ▸ subset_union_right
    have es : e ∉ S := by
      rcases he with ⟨_,h⟩ | ⟨_,h⟩
      · rw [hsd]; exact fun t => h (mem_inter.mp t).1
      · rw [hs]; exact fun t => h (mem_inter.mp t).1
    have er : e ∈ R := he.elim (fun t => harr t.1) (fun t => hcrr t.1)
    have hh' : (connectivityEvent a b (R.erase e) ∧ connectivityEvent c d (R.erase e)) ∧
        ¬ connectivityEvent a b (insert e S) ∧ ¬ connectivityEvent c d (insert e S) := by
      rcases he with ⟨ha,hc⟩ | ⟨hc,ha⟩
      · have hd : e ∈ D := (mem_union.mp (hrd ▸ er)).resolve_left hc
        have hb : e ∉ B := fun h => es (hs.symm ▸ mem_inter.mpr ⟨ha,h⟩)
        exact ⟨⟨inc_conn (subset_erase.mpr ⟨hcrr,hc⟩) hx',inc_conn (subset_erase.mpr ⟨hbrr,hb⟩) hy'⟩,
          fun h => hnx' (inc_conn (insert_subset hd (by rw [hsd]; exact inter_subset_right)) h),
          fun h => hny (inc_conn (insert_subset ha (by rw [hs]; exact inter_subset_left)) h)⟩
      · have hb : e ∈ B := (mem_union.mp (hr ▸ er)).resolve_left ha
        have hd : e ∉ D := fun h => es (hsd.symm ▸ mem_inter.mpr ⟨hc,h⟩)
        exact ⟨⟨inc_conn (subset_erase.mpr ⟨harr,ha⟩) hx,inc_conn (subset_erase.mpr ⟨hdrr,hd⟩) hy''⟩,
          fun h => hnx (inc_conn (insert_subset hb (by rw [hs]; exact inter_subset_right)) h),
          fun h => hny' (inc_conn (insert_subset hc (by rw [hsd]; exact inter_subset_left)) h)⟩
    have hRG : R ⊆ G.edgeFinset := mem_powerset.mp (mem_filter.mp y.1.property).1
    have hswap : inc R + inc S = inc (R.erase e) + inc (insert e S) := by
      have heq : inc R = Pi.single e 1 + inc (R.erase e) := (add_sum_erase _ _ er).symm
      rw [heq, show inc (insert e S) = Pi.single e 1 + inc S from sum_insert es]
      ac_rfl
    have hk := hy.2
    simp only [src, dst, pair, neg_le_neg_iff] at hk
    have hk' : componentCount R + componentCount S ≤ componentCount A + componentCount B := by
      exact_mod_cast hk
    obtain ⟨w,hw,_,hw'⟩ := pack (x := x) ((erase_subset _ _).trans hRG)
      (insert_subset (hRG er) (hsr.trans hRG)) hh'.1.1 hh'.1.2 hh'.2.1 hh'.2.2
      (hy.1.trans hswap) ((slide hsr es er).trans hk')
    refine ⟨y,w,hy,hw,?_⟩
    intro h
    have : e ∈ w.2.val := hw'.symm ▸ mem_insert_self _ _
    rw [← h] at this
    exact es this
  exact ⟨y,z,hy,hz,hh⟩

end RC
