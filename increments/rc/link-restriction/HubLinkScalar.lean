import HubBoxPenalty
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
The common-link coordinate at an adverse symmetric stationary point.
Write q*t for the physical activity of each new link. The denominator
power eight comes from exactly two coordinates of the damping factor.
-/
noncomputable section
namespace RC.Symmetric
open RC.Mirror RC.Box

def A (u : Law) (q s : ℝ) :=
  (1+(1-q)*s)*(u.J*u.Z)^2 - (u.transfer q)^2

def B (u : Law) (q s : ℝ) :=
  (1+(1-q)*s)*(1-q)*(u.J*u.S)^2

def U (u : Law) (q s t : ℝ) :=
  (1+t)^2 * A u q s - t^2 * B u q s

def objective (u : Law) (q s t : ℝ) :=
  t^4 * U u q s t / (1+q*t)^8

lemma objective_identity (u : Law) (q s t : ℝ) :
    (1-q)*allowance (u.double q t) s = t^2 * U u q s t := by
  have he (v : Law) : (1-q)*allowance v s =
      (1+(1-q)*s)*(v.J*v.Z)-v.transfer q := by
    unfold allowance Law.transfer
    ring
  rw [he,transfer_double]
  simp only [U,A,B,Law.double]
  ring

lemma negative_U {u : Law} {q s t : ℝ} (hq : q < 1)
    (h : allowance (u.double q t) s < 0) : U u q s t < 0 := by
  have hh := mul_neg_of_pos_of_neg (sub_pos.mpr hq) h
  rw [objective_identity] at hh
  exact neg_of_mul_neg_right hh (sq_nonneg _)

lemma link_derivative (u : Law) (q s t : ℝ) (hq : 0 < q) (ht : 0 < t) :
    HasDerivAt (objective u q s)
      (2*t^3*((3-q*t)*U u q s t - (1+q*t)*(1+t)*A u q s) / (1+q*t)^9) t := by
  have hid := hasDerivAt_id' t
  have hl := ((hid.const_add 1).pow 2).mul_const (A u q s)
  have hr := (hid.pow 2).mul_const (B u q s)
  have hden := ((hid.const_mul q).const_add 1).pow 8
  have hd := ((hid.pow 4).mul (hl.sub hr)).div hden
    (by change (1+q*t)^8 ≠ 0; positivity)
  convert! hd using 1
  simp only [U]
  norm_num
  field_simp
  ring

lemma stationary_eq {u : Law} {q s t : ℝ} (hq : 0 < q) (ht : 0 < t)
    (hd : HasDerivAt (objective u q s) 0 t) :
    (3-q*t)*U u q s t = (1+q*t)*(1+t)*A u q s := by
  have hz := (link_derivative u q s t hq ht).unique hd
  have hh := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by positivity))

lemma link_barrier {u : Law} {q s t : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hs : 0 ≤ s) (ht : 0 < t) (hn : allowance (u.double q t) s < 0)
    (hd : HasDerivAt (objective u q s) 0 t) :
    2 < q*t ∧ 2+3*t ≤ q*t*(t+2) := by
  have hu := negative_U hq' hn
  have hb : 0 ≤ B u q s := by
    have h0 := sub_pos.mpr hq'
    unfold B
    positivity
  have he : (2+3*t-q*t*(t+2))*U u q s t = (1+q*t)*t^2*B u q s := by
    have h1 := congrArg (fun y => (1+t)*y) (stationary_eq hq ht hd)
    have h2 : U u q s t = (1+t)^2*A u q s - t^2*B u q s := rfl
    linarith only [h1,congrArg (fun x => (1+q*t)*x) h2]
  have hle : 2+3*t ≤ q*t*(t+2) := by
    by_contra! hh
    have hn' := mul_neg_of_pos_of_neg (sub_pos.mpr hh) hu
    rw [he] at hn'
    exact hn'.not_ge (by positivity)
  refine ⟨?_,hle⟩
  by_contra! hsmall
  have h1 := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ t+2)
  have h2 := mul_lt_mul_of_pos_right hq' ht
  have h3 := mul_lt_mul_of_pos_right (show q*t < t by linarith only [h2])
    (by positivity : 0 < t+2)
  have h4 : t ≤ 2 := by linarith only [hle,h1]
  linarith only [h3,hle,mul_le_mul_of_nonneg_left h4 ht.le,h4]

end RC.Symmetric
