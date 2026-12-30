import HubOrderedMass

/-!
For the product of the total mass with (pivotal plus obstruction)
mass, use a bilinear upper estimate. The argument never divides by
either of the two exceptional masses.
-/
noncomputable section
open Finset
open scoped Classical
namespace RC.Ordered
open RC.Mirror (Law Panel)
open RC.Adverse (pair pair_read pair_flow pair_pivot flank pivot sides flow)
universe u
variable (p v : Panel.{u}) (r : Order p.V) (s : Order v.V)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1)

theorem bill_nn (h : 0 < q) : 0 ≤ bill p r q := (p.nn h).trans (pivot_le p r h)

lemma charge_mul {j k u v z w t d e f : ℝ} (hj : 0 ≤ j) (hk : 0 ≤ k)
    (ht : 0 ≤ t) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hj' : d = j*k) (hx : t ≤ 4*z*w) (hy : e ≤ u*k+j*v) (hf : f = (d+e)*t) :
    f ≤ 4 * ((j+u)*z*(k*w) + j*z*((k+v)*w)) := by
  have hu : d+e ≤ (j+u)*k+j*(k+v) := by linarith only [hj',hy,mul_nonneg hj hk]
  have h := mul_le_mul hu hx ht ((add_nonneg hd he).trans hu)
  linarith only [hf,h]

lemma regular (p : Panel.{u}) {q : ℝ} (h : 0 < q) : (p.read q).regular :=
  Law.regular_of_graph p.G q p.z p.a p.b p.c p.d h p.pos

include hq' in
theorem pair_bill : bill (pair p v hq) (lay r s) q ≤
    4 * (bill p r q * pivot v q + pivot p q * bill v s q) := by
  have hp := regular p hq
  have hv := regular v hq
  have hw := regular (pair p v hq) hq
  have hz : ((pair p v hq).read q).Z ≤ 4*(p.read q).Z*(v.read q).Z := by
    rw [pair_read]
    have h := mul_nonneg (sub_nonneg.mpr hq'.le)
      (mul_nonneg (sides p hq).2.1 (sides v hq).2.1)
    simp only [RC.Bridge.compose]
    linarith only [h]
  have hj : ((pair p v hq).read q).J = (p.read q).J*(v.read q).J := by
    simp only [pair_read,RC.Bridge.compose,one_mul]
  exact charge_mul hp.2.1 hv.2.1 hw.1.le hw.2.1
    (loss_nonneg (pair p v hq) (lay r s) hq) hj hz (pair_loss p v r s hq) rfl

include hq' in
theorem mirror_bill : bill (pair p p hq) (lay r r) q ≤ 8 * pivot p q * bill p r q := by
  linarith only [pair_bill p p r r hq hq']

include hq' in
theorem flank_bill : bill (flank p v hq) (lay (lay r s) r) q ≤
    48 * (pivot p q * bill p r q) * bill v s q := by
  have hp : 0 ≤ pivot p q := p.nn hq
  have hv : 0 ≤ pivot v q := v.nn hq
  have hpp := pivot_le p r hq
  have hvv := pivot_le v s hq
  have h₁ := mul_le_mul_of_nonneg_right (pair_bill p v r s hq hq') hp
  have h₂ := mul_le_mul_of_nonneg_right (pair_pivot p v hq hq') (hp.trans hpp)
  have h₃ := mul_le_mul_of_nonneg_left hvv (mul_nonneg hp (hp.trans hpp))
  have h₄ := mul_le_mul_of_nonneg_left hpp (mul_nonneg hp (hv.trans hvv))
  refine le_trans (pair_bill (pair p v hq) p (lay r s) r hq hq') ?_
  linarith only [h₁,h₂,h₃,h₄]

lemma square_growth {A M H a m h k : ℝ} (hm : 0 ≤ m) (hh : 0 ≤ h) (hA : 0 < A)
    (hk : 0 ≤ k) (hx : 2*M < A) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hdef : k*(M*H) < A^2) (ha : a = 4*A*A) (hu : m ≤ 4*M*M) (hv : h ≤ 8*M*H) :
    2*m < a ∧ 2*k*(m*h) < a^2 := by
  have hy := pow_lt_pow_left₀ hx (by positivity) (by decide : (2:ℕ) ≠ 0)
  refine ⟨by linarith only [hu,ha,hy,sq_nonneg M],?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul hu hv hh (hm.trans hu)) (show 0 ≤ 2*k by positivity)
  have h₂ := mul_lt_mul_of_pos_right hdef (pow_pos hA 2)
  have h₃ := mul_le_mul_of_nonneg_left hy.le (mul_nonneg hk (mul_nonneg hM hH))
  rw [ha]
  linarith only [h₁,h₂,h₃]

end RC.Ordered
