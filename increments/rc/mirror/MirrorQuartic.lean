import MirrorReduction
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
Finite positive link strength. At strength one the polynomial is the
two-port quartic of the earlier Magicalliuning notes and Liu's two-port report.
Here all copies use the SAME finite link weight, so the strength is below one.
-/
noncomputable section
open Finset Real
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Mirror

def strength (t : ℝ) := t^2 / (1+t)^2

lemma str_pos {t : ℝ} (ht : 0 < t) : 0 < strength t := by unfold strength; positivity
lemma str_lt {t : ℝ} (ht : 0 < t) : strength t < 1 := by
  unfold strength
  rw [div_lt_iff₀ (by positivity : 0 < (1+t)^2)]
  linarith
lemma str_eq {t : ℝ} (ht : 0 < t) : (1+t)^2 * strength t = t^2 :=
  mul_div_cancel₀ _ (by positivity)

namespace Law
def regular (u : Law) : Prop :=
  0 < u.Z ∧ 0 ≤ u.J ∧ 0 ≤ u.L ∧ u.L ≤ u.P ∧ u.P ≤ u.Z ∧ u.L ≤ u.S ∧ u.S ≤ u.Z

def excess (u : Law) (s : ℝ) := s * u.J * u.L - u.cov

def quartic (u : Law) (q s : ℝ) :=
  2*u.J*u.Z*u.cov - (1-q)*u.cov^2 -
    s*u.J^2*(u.P^2+u.S^2+s*(2*u.J*u.L-(1-q)*u.L^2))

def factor (u : Law) (q s : ℝ) :=
  2*u.J*(u.Z+s*u.J) - (1-q)*(u.cov+s*u.J*u.L)

lemma balanced (u : Law) (q t : ℝ) : (u.double q t).P = (u.double q t).S := by
  simp only [double]
  ring

lemma quartic_balanced {u : Law} (he : u.P = u.S) (q s : ℝ) :
    u.quartic q s = -u.excess s * u.factor q s := by
  unfold quartic factor excess cov
  rw [he]
  ring

lemma double_excess (u : Law) (q : ℝ) {t : ℝ} (ht : 0 < t) :
    (u.double q t).excess (strength t) =
      -((1+t)^2 * t^2) * u.quartic q (strength t) := by
  unfold excess quartic cov
  simp only [double,strength]
  field_simp
  ring

lemma regular_of_graph {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℝ)
    (z : Sym2 V → ℝ) (a b c d : V) (hq : 0 < q) (hz : ∀ e ∈ G.edgeSet, 0 < z e) :
    (law G z q a b c d).regular := by
  have hw (A : Conf V) (h : A ∈ G.edgeFinset.powerset) : 0 < weight q z A :=
    mul_pos (pow_pos hq _) (prod_pos (fun e he =>
      hz e (SimpleGraph.mem_edgeFinset.mp (mem_powerset.mp h he))))
  have hle (i j : V) (A : Conf V) : hit i j A ≤ 1 := by unfold hit; split <;> norm_num
  refine ⟨sum_pos hw ⟨∅,mem_powerset.mpr (empty_subset _)⟩,
    (law_nonneg G z q a b c d hz hq).2,?_,?_,?_,?_,?_⟩
  · exact sum_nonneg (fun i hi => mul_nonneg (hw i hi).le (mul_nonneg (hit_nn _ _ _) (hit_nn _ _ _)))
  · exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (hit_nn a b i) (hle c d i)) (hw i hi).le)
  · exact sum_le_sum (fun i hi => mul_le_of_le_one_right (hw i hi).le (hle a b i))
  · exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (hit_nn c d i) (hle a b i)) (hw i hi).le)
  · exact sum_le_sum (fun i hi => mul_le_of_le_one_right (hw i hi).le (hle c d i))

variable {u : Law} {q s t : ℝ}

lemma cov_of_quartic (hu : u.regular) (hq : 0 < q) (hq' : q < 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : 0 ≤ u.quartic q s) : 0 ≤ u.cov := by
  obtain ⟨hZ,hJ,hL,hLP,_,_,_⟩ := hu
  have hl : 0 ≤ u.P^2+u.S^2+s*(2*u.J*u.L-(1-q)*u.L^2) := by
    have h₁ := pow_le_pow_left₀ hL hLP 2
    have h₂ := mul_le_of_le_one_left (sq_nonneg u.L) hs'
    have h₃ : 0 ≤ s*q*u.L^2 := by positivity
    have h₄ : 0 ≤ s*(2*u.J*u.L) := by positivity
    linarith only [h₁,h₂,h₃,h₄,sq_nonneg u.S]
  by_contra! hn
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*u.J*u.Z by positivity) hn.le
  have h₂ := mul_pos (sub_pos.mpr hq') (sq_pos_of_neg hn)
  have h₃ := mul_nonneg (show 0 ≤ s*u.J^2 by positivity) hl
  unfold quartic at h
  linarith only [h,h₁,h₂,h₃]

lemma multiplier_pos (hq : 0 < q) (hq' : q < 1) (hs' : s ≤ 1) :
    0 < 1-(1-q)*s := by
  have h := mul_le_of_le_one_right (sub_nonneg.mpr hq'.le) hs'
  linarith

lemma denominator_pos (hu : u.regular) (hq : 0 < q) (hq' : q < 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    0 < u.Z^2 - (1-q)*s*u.S^2 := by
  obtain ⟨hZ,_,hL,_,_,hLS,hSZ⟩ := hu
  have h₁ := pow_le_pow_left₀ (hL.trans hLS) hSZ 2
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (sub_nonneg.mpr hq'.le) hs)
  have h₃ := mul_pos (multiplier_pos hq hq' hs') (pow_pos hZ 2)
  linarith only [h₂,h₃]

lemma factor_lower (hu : u.regular) (hq : 0 < q) (hq' : q < 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hex : 0 < u.excess s) :
    (1+√(1-(1-q)*s))*u.J*(u.Z^2-(1-q)*s*u.S^2) ≤ u.Z*u.factor q s := by
  obtain ⟨hz,hj,_,_,_,hls,_⟩ := hu
  let b := √(1-(1-q)*s)
  have hb : b^2 = 1-(1-q)*s := Real.sq_sqrt (multiplier_pos hq hq' hs').le
  have hb1 : b ≤ 1 := by
    have h₀ := mul_nonneg (sub_nonneg.mpr hq'.le) hs
    nlinarith
  have hh := sub_nonneg.mpr hq'.le
  have ha : 0 ≤ u.J*(1-b)*(u.Z-(1+b)*u.S)^2 :=
    mul_nonneg (mul_nonneg hj (sub_nonneg.mpr hb1)) (sq_nonneg _)
  have hc : 0 ≤ 2*u.J*(1-q)*s*u.Z*(u.S-u.L) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hls)
  have hd : 0 ≤ 2*s*u.J^2*u.Z := by positivity
  have he : 0 ≤ (1-q)*u.Z*u.excess s := by positivity
  change (1+b)*u.J*(u.Z^2-(1-q)*s*u.S^2) ≤ u.Z*u.factor q s
  unfold factor
  unfold excess at he
  have hf := congrArg (fun x : ℝ => x*u.J*((1+b)*u.S^2-2*u.Z*u.S)) hb
  linarith only [ha,hc,hd,he,hf]

lemma double_product (u : Law) (q : ℝ) (ht : 0 < t) :
    (u.double q t).J * (u.double q t).Z =
      (1+t)^2*t^2*u.J^2 * (u.Z^2-(1-q)*strength t*u.S^2) := by
  simp only [double,strength]
  field_simp

lemma amplify (hu : u.regular) (he : u.P = u.S)
    (hq : 0 < q) (hq' : q < 1) (ht : 0 < t) {δ : ℝ} (hd : 0 < δ)
    (hbad : δ*(u.J*u.Z) < u.excess (strength t)) :
    (1+√(1-(1-q)*strength t))*δ*((u.double q t).J * (u.double q t).Z) <
      (u.double q t).excess (strength t) := by
  have hs := (str_pos ht).le
  have hs' := (str_lt ht).le
  have hz := hu.1
  have hj := hu.2.1
  have hex : 0 < u.excess (strength t) := lt_of_le_of_lt (by positivity) hbad
  rw [double_product _ _ ht,double_excess _ _ ht,quartic_balanced he]
  have hpos := denominator_pos hu hq hq' hs hs'
  have hfac := factor_lower hu hq hq' hs hs' hex
  let b := 1+√(1-(1-q)*strength t)
  let R := u.Z^2-(1-q)*strength t*u.S^2
  have hb : 0 < b := by unfold b; positivity
  have hr : 0 < R := hpos
  have hfac' : 0 < u.factor q (strength t) := by
    by_cases h : u.J = 0
    · unfold excess at hex
      rw [h] at hex
      unfold factor
      rw [h]; simp at hex ⊢
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hq') hex
    · have hl : 0 < b*u.J*R := mul_pos (mul_pos hb (lt_of_le_of_ne hj (Ne.symm h))) hr
      exact pos_of_mul_pos_right (hl.trans_le hfac) hz.le
  change b*u.J*R ≤ u.Z*u.factor q (strength t) at hfac
  have huv := mul_le_mul_of_nonneg_left hfac (mul_nonneg hd.le hj)
  have hstrict := mul_lt_mul_of_pos_right hbad hfac'
  have hwhole : b*δ*(u.J^2*R) < u.excess (strength t)*u.factor q (strength t) := by
    linarith only [huv,hstrict]
  have hh := mul_lt_mul_of_pos_left hwhole (show 0 < (1+t)^2*t^2 by positivity)
  unfold b R at hh
  linarith only [hh]
end Law
end RC.Mirror
