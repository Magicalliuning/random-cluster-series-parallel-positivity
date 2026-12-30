import PortNetwork

/-! Remove the cap without using an infinite graph. A finite assembly has
a finite bound on all link strengths. One quartic at one suffices per leaf. -/
noncomputable section
namespace RC.Mirror.Port
universe u
variable {family : Panel.{u} → Prop} {q s r : ℝ} {p : Panel.{u}} {hq : 0 < q}

lemma relax (h : Network family hq s p) (hs : s ≤ r) : Network family hq r p := by
  induction h with
  | leaf z hz => exact .leaf z hz
  | step hx hy hm _ _ a b => exact .step hx hy (hm.trans hs) a b

lemma finite_cap (h : Network family hq 1 p) :
    ∃ t : ℝ, 0 < t ∧ Network family hq (strength t) p := by
  induction h with
  | leaf z hz => exact ⟨1,one_pos,.leaf z hz⟩
  | @step z w x y hx hy _ _ _ a b =>
    obtain ⟨i,hi,zi⟩ := a
    obtain ⟨j,hj,wj⟩ := b
    let t := max (max i j) (max x y)
    have it : i ≤ t := (le_max_left _ _).trans (le_max_left _ _)
    have jt : j ≤ t := (le_max_right _ _).trans (le_max_left _ _)
    have xt : x ≤ t := (le_max_left _ _).trans (le_max_right _ _)
    have yt : y ≤ t := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨t,hi.trans_le it,.step hx hy (coupling_bound hx hy xt yt)
      (relax zi (strength_mono hi it)) (relax wj (strength_mono hj jt))⟩

/-- The cap one admits every pair of positive finite link activities. -/
lemma any_links {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    coupling x y < 1 :=
  lt_of_le_of_lt (coupling_bound hx hy (le_max_left x y) (le_max_right x y))
    (str_lt (hx.trans_le (le_max_left x y)))

theorem unbounded_network_iff (family : Panel.{u} → Prop) (hq : 0 < q) (hq' : q < 1) :
    (∀ z : Panel.{u}, Network family hq 1 z → z.Good q) ↔
    ∀ p, family p → 0 ≤ (p.read q).quartic q 1 := by
  constructor
  · intro all p hp
    apply (p.all_links_iff hq hq').mp
    intro l
    have exists_bound : ∃ t : ℝ, 0 < t ∧ ∀ x ∈ l, x.val ≤ t := by
      induction l with
      | nil => exact ⟨1,one_pos,by simp⟩
      | cons x l ih =>
        obtain ⟨t,ht,hl⟩ := ih
        refine ⟨max t x.val,ht.trans_le (le_max_left _ _),?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | h
        · exact le_max_right _ _
        · exact (hl y h).trans (le_max_left _ _)
    obtain ⟨t,ht,hl⟩ := exists_bound
    have hh := (network_iff family hq hq' ht).mp (fun _ h => all _ (relax h (str_lt ht).le))
    exact (p.bounded_iff hq hq' ht).mpr (hh p hp) l hl
  · intro init z hz
    obtain ⟨t,ht,zt⟩ := finite_cap hz
    apply (network_iff family hq hq' ht).mpr _ z zt
    intro p hp
    exact (p.bounded_iff hq hq' ht).mp (fun l _ =>
      (p.all_links_iff hq hq').mpr (init p hp) l)

/-- For an explicit catalogue this requires just one scalar test per index. -/
theorem catalogue_iff {ι : Type*} (f : ι → Panel.{u}) (hq : 0 < q) (hq' : q < 1) :
    (∀ z : Panel.{u}, Network (fun z => ∃ i, f i = z) hq 1 z → z.Good q) ↔
    ∀ i : ι, 0 ≤ ((f i).read q).quartic q 1 := by
  rw [unbounded_network_iff (fun z => ∃ i, f i = z) hq hq']
  constructor
  · exact fun h i => h _ ⟨i,rfl⟩
  · rintro h _ ⟨i,rfl⟩
    exact h i

end RC.Mirror.Port
