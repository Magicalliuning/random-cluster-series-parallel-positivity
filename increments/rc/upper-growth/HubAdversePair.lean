import HubTemper
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Insert a fixed middle panel between two identical panels. A strict
negative middle transfer reverses the sign. If the middle marginal
masses agree, the exterior marginal masses agree identically.
-/
noncomputable section
open Finset
open scoped Classical
namespace RC.Adverse
open RC.Mirror (Panel Law)
open RC.Bridge (connect compose transfer read_connect uses size)
universe u

def pivot (p : Panel.{u}) (q : ℝ) := (p.read q).J*(p.read q).Z
def flow (p : Panel.{u}) (q : ℝ) := (p.read q).transfer q
def Equal (p : Panel.{u}) (q : ℝ) := (p.read q).P = (p.read q).S

theorem sides (p : Panel.{u}) {q : ℝ} (hq : 0 < q) :
    0 ≤ (p.read q).J ∧ 0 ≤ (p.read q).S ∧ 0 ≤ pivot p q := by
  have h : (p.read q).regular := Law.regular_of_graph _ _ _ _ _ _ _ hq p.pos
  exact ⟨h.2.1,h.2.2.1.trans h.2.2.2.2.2.1,p.nn hq⟩

variable (p v : Panel.{u}) {q : ℝ} (hq : 0 < q)
def pair := connect p v hq (one_pos : (0:ℝ) < 1) (one_pos : (0:ℝ) < 1)

theorem pair_read : (pair p v hq).read q = compose (p.read q) (v.read q) q 1 1 :=
  read_connect _ _ _ _ _

theorem pair_flow : flow (pair p v hq) q = 4*flow p q*flow v q := by
  simp only [flow,pair_read,transfer]
  ring

theorem pair_pivot (hq' : q < 1) :
    pivot (pair p v hq) q ≤ 4*pivot p q*pivot v q := by
  obtain ⟨hp,hs,_⟩ := sides p hq
  obtain ⟨hv,ht,_⟩ := sides v hq
  have hc := mul_nonneg (mul_nonneg hp hv)
    (mul_nonneg (sub_nonneg.mpr hq'.le) (mul_nonneg hs ht))
  simp only [pivot,pair_read,compose]
  linarith only [hc]

theorem pair_uses {K : Finset ℝ} (hk : q ∈ K) (hp : p.Uses K) (hv : v.Uses K) :
    (pair p v hq).Uses K := uses p v hq one_pos one_pos (by simpa using hk) (by simpa using hk) hp hv

def flank := pair (pair p v hq) p hq

theorem flank_size : (flank p v hq).n = 2*p.n+v.n := by
  simp only [flank,pair,size]
  omega

theorem flank_equal (hv : Equal v q) : Equal (flank p v hq) q := by
  unfold Equal at hv ⊢
  simp only [flank,pair_read,compose,hv]
  ring

theorem flank_flow : flow (flank p v hq) q = 16*(flow p q)^2*flow v q := by
  rw [flank,pair_flow,pair_flow]
  ring

theorem flank_pivot (hq' : q < 1) :
    pivot (flank p v hq) q ≤ 16*(pivot p q)^2*pivot v q := by
  refine le_trans (pair_pivot _ _ hq hq') ?_
  have hp := (sides p hq).2.2
  have h := mul_le_mul_of_nonneg_right (pair_pivot p v hq hq') hp
  linarith only [h]

theorem flank_uses {K : Finset ℝ} (hk : q ∈ K) (hp : p.Uses K) (hv : v.Uses K) :
    (flank p v hq).Uses K := pair_uses _ _ _ hk (pair_uses _ _ _ hk hp hv) hp

/-- A fixed multiplicative loss from the middle panel can be absorbed
by replacing the exponential base by any strictly smaller base above one. -/
lemma absorb {r s a : ℝ} (hs : 1 < s) (hr : s < r) (ha : 0 < a) (m : ℕ) (b : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, s^(2*n+m)*b ≤ r^(2*n)*a := by
  have hs0 := zero_lt_one.trans hs
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (s^m*b/a) ((one_lt_div hs0).mpr hr)
  refine ⟨N,fun n hn => ?_⟩
  have he : s^m*b/a ≤ (r/s)^(2*n) :=
    hN.le.trans (pow_le_pow_right₀ ((one_lt_div hs0).mpr hr).le (by omega))
  rw [div_pow] at he
  have hx := (div_le_div_iff₀ ha (pow_pos hs0 (2*n))).mp he
  rw [pow_add]
  linarith only [hx]

lemma propagate (hq' : q < 1) {r s : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hv : flow v q < 0) (hp : p.Beats q r)
    (hc : s^(2*p.n+v.n)*pivot v q ≤ r^(2*p.n)*(-flow v q)) :
    s^(flank p v hq).n*pivot (flank p v hq) q < -flow (flank p v hq) q := by
  have hp0 := (sides p hq).2.2
  have hb : r^p.n*pivot p q < flow p q := hp
  have h₁ := pow_lt_pow_left₀ hb (mul_nonneg (pow_pos hr _).le hp0) (by decide : 2 ≠ 0)
  have h₂ := mul_lt_mul_of_pos_right h₁ (neg_pos.mpr hv)
  have h₃ := mul_le_mul_of_nonneg_left hc (sq_nonneg (pivot p q))
  have h₄ := mul_le_mul_of_nonneg_left (flank_pivot p v hq hq') (pow_pos hs (2*p.n+v.n)).le
  rw [flank_size,flank_flow]
  rw [mul_pow,← pow_mul,Nat.mul_comm p.n 2] at h₂
  linarith only [h₂,h₃,h₄]

end RC.Adverse
