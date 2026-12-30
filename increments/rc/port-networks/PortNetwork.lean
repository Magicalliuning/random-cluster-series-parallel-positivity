import PortTree
import HubBridgeLaw

/-! True graph joins, including unequal positive link activities. -/
noncomputable section
namespace RC.Mirror.Port
open RC.Bridge (connect read_connect)
universe u
variable {q s t l b c r x y : ℝ}

def coupling (x y : ℝ) := x*y / ((1+x)*(1+y))

lemma coupling_self (t : ℝ) : coupling t t = strength t := by
  simp only [coupling,strength,pow_two]

lemma coupling_pos (hx : 0 < x) (hy : 0 < y) : 0 < coupling x y := by
  unfold coupling;positivity

lemma coupling_bound (hx : 0 < x) (hy : 0 < y) (hxt : x ≤ t) (hyt : y ≤ t) :
    coupling x y ≤ strength t := by
  have ht := hx.trans_le hxt
  unfold coupling strength
  rw [div_le_div_iff₀ (by positivity) (by positivity),pow_two,pow_two]
  have h1 : x*(1+t) ≤ t*(1+x) := by linarith
  have h2 : y*(1+t) ≤ t*(1+y) := by linarith
  linarith only [mul_le_mul h1 h2 (by positivity) (by positivity)]

lemma as_splice (A B : Law) (q : ℝ) (hx : 0 < x) (hy : 0 < y) :
    RC.Bridge.compose A B q x y =
    scale ((1+x)*(1+y)) (splice q (coupling x y) A (rev B)) := by
  have h1 : 0 < 1+x := by positivity
  have h2 : 0 < 1+y := by positivity
  simp only [RC.Bridge.compose,scale,splice,rev,coupling,Law.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp <;> ring

/-- The second port of each panel meets the links. The first ports are retained.
Parameters b and c are the two independent budgets on the joined ends. -/
theorem graded_connect (p z : Panel.{u}) (hq : 0 < q) (hq' : q < 1)
    (hx : 0 < x) (hy : 0 < y)
    (hl : 0 < l) (hb : 0 < b) (hc : 0 < c) (hr : 0 < r)
    (hl' : l ≤ 1) (hc' : c ≤ 1) (hlb : l*b < 1) (hcr : c*r < 1)
    (hm : (coupling x y)^2 ≤ b*c)
    (ha : 0 ≤ quad (p.read q) q l b) (hd : 0 ≤ quad (z.read q) q r c) :
    0 ≤ quad ((connect p z hq hx hy).read q) q l r := by
  rw [read_connect,as_splice _ _ q hx hy,scale_quad]
  apply mul_nonneg (by positivity)
  have g := graph p hq
  have h := (graph z hq).reverse
  apply hetero hq' hl hb hc hr hm
    (lead_pos g.z g.j (g.both.trans (sub_nonneg.mp g.first)) g.bounds.1 hq hl.le hl' hlb)
    (lead_pos h.z h.j (h.both.trans (sub_nonneg.mp h.first)) h.bounds.1 hq hc.le hc' hcr) ha
  rw [rev_quad]
  exact hd

/-- Arbitrary finite binary trees of real graph panels. The two link
activities are q*x and q*y. Only the product of the attenuations is capped. -/
inductive Network (family : Panel.{u} → Prop) (hq : 0 < q) (s : ℝ) : Panel.{u} → Prop where
  | leaf (p : Panel.{u}) (hp : family p) : Network family hq s p
  | step {p z : Panel.{u}} {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
      (hm : coupling x y ≤ s) :
      Network family hq s p → Network family hq s z → Network family hq s (connect p z hq hx hy)

variable {family : Panel.{u} → Prop} {p : Panel.{u}} {hq : 0 < q}

lemma read_tree (h : Network family hq s p) : Built family q s (p.read q) := by
  induction h with
  | leaf p hp => exact .leaf p hp
  | step hx hy hm _ _ ih iz =>
    rw [read_connect,as_splice _ _ q hx hy]
    exact .mul (by positivity) (.step (coupling_pos hx hy).le hm ih (.turn iz))

lemma mirror_realized (p : Panel.{u}) (hp : family p) (hq : 0 < q) (ht : 0 < t) (k : ℕ) :
    ∃ z : Panel.{u}, Network family hq (strength t) z ∧
      z.read q = (p.tower hq ht k).read q := by
  induction k with
  | zero => exact ⟨p,.leaf p hp,rfl⟩
  | succ k ih =>
    obtain ⟨z,hz,he⟩ := ih
    refine ⟨connect z z hq ht ht,.step ht ht (coupling_self t).le hz hz,?_⟩
    rw [read_connect,RC.Bridge.diagonal,he,Panel.tower,Panel.copy_read]

/-- One quartic per generator tests every allowed assembly, and conversely.
In particular the necessity direction uses only equal-link mirrors of a single leaf. -/
theorem network_iff (family : Panel.{u} → Prop) (hq : 0 < q) (hq' : q < 1) (ht : 0 < t) :
    (∀ z : Panel.{u}, Network family hq (strength t) z → z.Good q) ↔
    ∀ p, family p → 0 ≤ (p.read q).quartic q (strength t) := by
  constructor
  · intro all p hp
    refine (p.tower_iff hq hq' ht).mp (fun k => ?_)
    obtain ⟨z,hz,he⟩ := mirror_realized p hp hq ht k
    rw [Panel.good_iff,← he]
    exact (z.good_iff q).mp (all z hz)
  · intro init z hz
    exact (panel_family_iff family hq hq' ht).mpr init z (read_tree hz)

theorem network_mirrors_iff (family : Panel.{u} → Prop) (hq : 0 < q)
    (hq' : q < 1) (ht : 0 < t) :
    (∀ z : Panel.{u}, Network family hq (strength t) z → z.Good q) ↔
    ∀ p, family p → ∀ k : ℕ, (p.tower hq ht k).Good q := by
  rw [network_iff family hq hq' ht]
  exact forall_congr' (fun z => imp_congr_right (fun _ => (z.tower_iff hq hq' ht).symm))

theorem negative_leaf (hq' : q < 1) (ht : 0 < t)
    (h : Network family hq (strength t) p) (hb : ¬p.Good q) :
    ∃ z : Panel.{u}, family z ∧ ∃ k : ℕ, ¬(z.tower hq ht k).Good q := by
  apply extract_tower hq hq' ht (read_tree h)
  exact not_le.mp ((p.good_iff q).not.mp hb)

end RC.Mirror.Port
