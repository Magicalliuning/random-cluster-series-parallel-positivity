import PortMass

/-! A family of real graph panels, arbitrary orientations and positive rescaling.
A splice is an algebraic rule on the five masses. A failed class test already
has a genuine finite graph witness in a tower over just one generator. -/
noncomputable section
namespace RC.Mirror.Port
universe u
variable {q s t m : ℝ} {A B : Law}

theorem splice_quartic (hq : 0 < q) (hq' : q < 1) (hs : 0 < s) (hs' : s < 1)
    (hm : 0 ≤ m) (hm' : m ≤ s) (ha : Physical A) (hb : Physical B)
    (a : 0 ≤ A.quartic q s) (b : 0 ≤ B.quartic q s) :
    0 ≤ (splice q m A B).quartic q s := by
  rw [← same] at a b ⊢
  have hss : s*s < 1 := by nlinarith
  have hleft {X : Law} (h : Physical X) : 0 < lead X q s s :=
    lead_pos h.z h.j (h.both.trans (sub_nonneg.mp h.first)) h.bounds.1 hq hs.le hs'.le hss
  have hms : m^2 ≤ s*s := by rw [← sq]; exact pow_le_pow_left₀ hm hm' 2
  exact hetero hq' hs hs hs hs hms (hleft ha) (hleft hb) a b

/-- The cap is on the effective strength, not the physical activity.
A leaf is a genuine graph. Distinct leaves need not have the same graph or weights. -/
inductive Built (family : Panel.{u} → Prop) (q s : ℝ) : Law → Prop where
  | leaf (p : Panel.{u}) (hp : family p) : Built family q s (p.read q)
  | turn {a} : Built family q s a → Built family q s (rev a)
  | mul {a d} : 0 < d → Built family q s a → Built family q s (scale d a)
  | step {a b r} : 0 ≤ r → r ≤ s → Built family q s a → Built family q s b →
      Built family q s (splice q r a b)

variable {family : Panel.{u} → Prop}

theorem propagate (hq : 0 < q) (hq' : q < 1) (hs : 0 < s) (hs' : s < 1)
    (init : ∀ p, family p → 0 ≤ (p.read q).quartic q s)
    (h : Built family q s A) : Physical A ∧ 0 ≤ A.quartic q s := by
  induction h with
  | leaf p hp => exact ⟨graph p hq,init p hp⟩
  | turn h ih =>
    refine ⟨ih.1.reverse,?_⟩
    rw [← same,rev_quad,same]
    exact ih.2
  | mul hd h ih =>
    refine ⟨ih.1.rescale hd,?_⟩
    rw [← same,scale_quad,same]
    exact mul_nonneg (by positivity) ih.2
  | step hr hrs ha hb ia ib =>
    exact ⟨ia.1.join ib.1 hq hr (hrs.trans hs'.le),
      splice_quartic hq hq' hs hs' hr hrs ia.1 ib.1 ia.2 ib.2⟩

theorem tower_in (p : Panel.{u}) (hp : family p) (hq : 0 < q) (ht : 0 < t) (k : ℕ) :
    Built family q (strength t) ((p.tower hq ht k).read q) := by
  induction k with
  | zero => exact .leaf p hp
  | succ k ih =>
    rw [Panel.tower,Panel.copy_read,mirror_as_splice _ _ ht]
    exact .mul (by positivity) (.step (str_pos ht).le le_rfl ih (.turn ih))

theorem family_iff (family : Panel.{u} → Prop) (hq : 0 < q) (hq' : q < 1) (ht : 0 < t) :
    (∀ w, Built family q (strength t) w → 0 ≤ w.cov) ↔
    ∀ p, family p → 0 ≤ (p.read q).quartic q (strength t) := by
  constructor
  · intro all p hp
    apply (p.tower_iff hq hq' ht).mp
    intro k
    exact ((p.tower hq ht k).good_iff q).mpr (all _ (tower_in p hp hq ht k))
  · intro init w hw
    obtain ⟨phys,cert⟩ := propagate hq hq' (str_pos ht) (str_lt ht) init hw
    exact Law.cov_of_quartic phys.regular hq hq' (str_pos ht).le (str_lt ht).le cert

/-- Every negative formal composite implies a real counterexample using just
one panel and finitely many mirror doublings at the cap. -/
theorem extract_tower (hq : 0 < q) (hq' : q < 1) (ht : 0 < t)
    (h : Built family q (strength t) A) (hn : A.cov < 0) :
    ∃ p, family p ∧ ∃ k, ¬ (p.tower hq ht k).Good q := by
  by_contra! no
  apply hn.not_ge
  apply (family_iff family hq hq' ht).mpr _ A h
  intro p hp
  exact (p.tower_iff hq hq' ht).mp (no p hp)

/-- A check directly on genuine graph panels admitting the indicated decomposition.
No assumption that every input graph has such a decomposition. -/
theorem panel_family_iff (family : Panel.{u} → Prop) (hq : 0 < q) (hq' : q < 1)
    (ht : 0 < t) :
    (∀ z : Panel.{u}, Built family q (strength t) (z.read q) → z.Good q) ↔
    ∀ p, family p → 0 ≤ (p.read q).quartic q (strength t) := by
  constructor
  · intro hh p hp
    exact (p.tower_iff hq hq' ht).mp (fun k => hh _ (tower_in p hp hq ht k))
  · intro init z hz
    exact (z.good_iff q).mpr ((family_iff family hq hq' ht).mpr init _ hz)

end RC.Mirror.Port
