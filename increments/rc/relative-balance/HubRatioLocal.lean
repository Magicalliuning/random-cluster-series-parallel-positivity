import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Algebra for the relative joint probability at fixed q.
The four marginal letters in this file are probabilities of using
one edge under the joint, unrestricted, first and second sectors.
-/

noncomputable section
namespace RC.Relative

def comparison (a b c d t : ℝ) :=
  (1+t*a)*(1+t*b) - (1+t*c)*(1+t*d)

lemma comparison_factor (a b c d t : ℝ) :
    comparison a b c d t = t*(a+b-c-d + t*(a*b-c*d)) := by
  unfold comparison
  ring

lemma forward_slope {a b c d s : ℝ} (hs : 0 < s)
    (h : ∀ t : ℝ, 0 < t → t < s → 0 ≤ comparison a b c d t) :
    c+d ≤ a+b := by
  by_contra! hl
  let f := c+d-(a+b)
  have hf : 0 < f := sub_pos.mpr hl
  let k := a*b-c*d
  by_cases hk : k ≤ 0
  · have hh := h (s/2) (by positivity) (by linarith)
    rw [comparison_factor] at hh
    have hn := nonneg_of_mul_nonneg_right hh (by positivity)
    have hp := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s/2 by positivity) hk
    unfold k at hp
    linarith
  have hk' := lt_of_not_ge hk
  let t := min (s/2) (f/(2*k))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have ht' : t < s := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht'' : t*(2*k) ≤ f := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hh := h t ht ht'
  rw [comparison_factor] at hh
  have hn := nonneg_of_mul_nonneg_right hh ht
  unfold f k at ht''
  linarith only [hn,hl,ht'']

theorem two_sided_balance {a b c d s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : ∀ u : ℝ, -s < u → u < t → 0 ≤ comparison a b c d u) :
    a+b = c+d := by
  have hr := forward_slope ht (a := a) (b := b) (c := c) (d := d)
    (fun u hu hu' => h u (by linarith) hu')
  have hl := forward_slope hs (a := -a) (b := -b) (c := -c) (d := -d) (by
    intro u hu hu'
    have hh := h (-u) (by linarith) (by linarith)
    simpa [comparison] using hh)
  linarith

/-- On the lower wall of a box, a very rare edge must occur with high
probability after conditioning on the joint event. -/
theorem rare_bound {r a b c d : ℝ}
    (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b < 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hdel : (1-c)*(1-d) ≤ r*(1-a)*(1-b)) (hgrad : c+d ≤ a+b) :
    (1-r)*(1-a) ≤ b/(1-b) := by
  apply (le_div_iff₀ (sub_pos.mpr hb')).mpr
  have h₁ := mul_nonneg hc hd
  have h₂ := mul_nonneg (sub_nonneg.mpr ha) hb
  linarith only [hdel,hgrad,h₁,h₂]

/-- The corresponding obstruction to arbitrarily large activities
comes just from the contraction comparison. -/
theorem upper_bound {r a b c d t : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (ha' : a ≤ 1) (hb' : b ≤ 1) (ht : 0 ≤ t)
    (hc : t/(1+t) ≤ c) (hd : t/(1+t) ≤ d) (hforce : c*d ≤ r*a*b) :
    (1-r)*t ≤ 2 := by
  have hpos : 0 < 1+t := by positivity
  have hlo : 0 ≤ t/(1+t) := by positivity
  have hm : t/(1+t) * (t/(1+t)) ≤ r :=
    (mul_le_mul hc hd hlo (hlo.trans hc)).trans (hforce.trans
      ((mul_le_of_le_one_right (mul_nonneg hr ha) hb').trans (mul_le_of_le_one_right hr ha')))
  have h₁ : 0 ≤ (1-t/(1+t))^2 := sq_nonneg _
  have h₂ : 1-r ≤ 2*(1-t/(1+t)) := by linarith only [hm,h₁]
  have h₃ := mul_le_mul_of_nonneg_right h₂ hpos.le
  rw [mul_assoc,sub_mul (1 : ℝ) (t/(1+t)),one_mul,div_mul_cancel₀ _ hpos.ne'] at h₃
  have h₄ : r ≤ 1 ∨ 1 ≤ r := le_total r 1
  rcases h₄ with h | h
  · linarith only [h₃,h]
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ht) (by norm_num)

/-- A strict violation with matched marginals forces strictly opposite
responses on the two tests for every individual edge. -/
theorem response_product {r a b c d : ℝ} (hr : r < 1)
    (ha0 : 0 < a) (hb0 : 0 < b)
    (hs : a+b = c+d)
    (hdel : (1-c)*(1-d) ≤ r*(1-a)*(1-b)) (hforce : c*d ≤ r*a*b) :
    (c-b)*(d-b) < 0 ∧
    (1-r)*max (a*b) ((1-a)*(1-b)) ≤ -(c-b)*(d-b) := by
  have he : -(c-b)*(d-b) = a*b-c*d := by
    linear_combination (-b)*hs
  rw [he]
  constructor
  · have hlt := mul_pos (sub_pos.mpr hr) (mul_pos ha0 hb0)
    linarith only [hforce,hlt,he]
  rw [mul_max_of_nonneg _ _ (sub_nonneg.mpr hr.le)]
  exact max_le (by linarith only [hforce]) (by linarith only [hdel,hs])

end RC.Relative
