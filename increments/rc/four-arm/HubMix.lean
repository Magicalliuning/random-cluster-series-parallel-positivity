import HubGraph

/-! Real and mixed link comparisons following Lijia Liu, Connectivity
below one: an extremal sign rule and the four-arm obstruction, §§4–5,
https://zenodo.org/records/25419275. All formulas use unnormalized masses. -/

noncomputable section
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

namespace Law

def dx (x y : Law) := x.Z*y.X - x.X*y.Z
def dy (x y : Law) := x.Z*y.Y - x.Y*y.Z

lemma polarization (x y : Law) :
    phi x y * x.Z * y.Z =
      x.cov*y.Z^2 + y.cov*x.Z^2 + dx x y * dy x y := by
  unfold phi cov dx dy X Y Z
  ring

lemma aligned {x y : Law} (hx : 0 < x.Z) (hy : 0 < y.Z)
    (hc : 0 ≤ x.cov) (hd : 0 ≤ y.cov) (he : 0 ≤ dx x y) (hf : 0 ≤ dy x y) :
    0 ≤ phi x y := by
  apply nonneg_of_mul_nonneg_left _ (mul_pos hx hy)
  rw [← mul_assoc,polarization]
  exact add_nonneg (add_nonneg (mul_nonneg hc (sq_nonneg _))
    (mul_nonneg hd (sq_nonneg _))) (mul_nonneg he hf)

lemma trans_dx {x y z : Law} (hx : 0 < x.Z) (hy : 0 < y.Z) (hz : 0 < z.Z)
    (h₁ : 0 ≤ dx x y) (h₂ : 0 ≤ dx y z) : 0 ≤ dx x z := by
  apply nonneg_of_mul_nonneg_left _ hy
  exact le_trans (add_nonneg (mul_nonneg h₁ hz.le) (mul_nonneg h₂ hx.le))
    (le_of_eq (by unfold dx;ring))

lemma paid {x y : Law} (hY : y.Y = y.Z) (hc : y.cov = 0)
    (hy : 0 < y.Z) :
    phi x y * x.Z = x.cov*y.Z + dx x y*(x.Z-x.Y) := by
  apply mul_right_cancel₀ hy.ne'
  rw [polarization,hc,dy,hY]
  ring

lemma bracket {a b c d : Law} (ha : 0 < a.Z) (hb : 0 < b.Z)
    (hc : 0 < c.Z) (hd : 0 < d.Z)
    (ha₁ : 0 ≤ dx a b) (ha₂ : 0 ≤ dx c d) :
    a.Z*d.Z*dx b c ≤ dx a d*b.Z*c.Z := by
  apply sub_nonneg.mp
  exact le_trans (add_nonneg (mul_nonneg ha₂ (mul_pos ha hb).le)
    (mul_nonneg ha₁ (mul_pos hd hc).le)) (le_of_eq (by unfold dx;ring))

lemma mixed {a b c d : Law} (ha : 0 < a.Z) (hb : 0 < b.Z)
    (hc : 0 < c.Z) (hd : 0 < d.Z)
    (ca : 0 ≤ a.cov) (cb : 0 ≤ b.cov) (cc : 0 ≤ c.cov) (cd : d.cov = 0)
    (hab : 0 ≤ dx a b) (hac : 0 ≤ dx a c) (hbd : 0 ≤ dx b d) (hcd : 0 ≤ dx c d)
    (hd' : d.Y = d.Z)
    (u : ℝ) (hu : -(a.Z-a.Y) ≤ u) (hv : u ≤ a.Z-a.Y) (he : dy b c = u*d.Z) :
    0 ≤ phi b c + phi a d := by
  have hp := bracket ha hb hc hd hab hcd
  have hn := bracket ha hc hb hd hac hbd
  have hd₀ := trans_dx ha hb hd hab hbd
  have hs := mul_nonneg (mul_nonneg hd₀ hb.le) hc.le
  have h₁ : 0 ≤ a.Z * (dx b c * dy b c) + dx a d*(a.Z-a.Y)*b.Z*c.Z := by
    rw [he]
    rcases le_total 0 u with h | h
    · have h₂ := mul_le_mul_of_nonneg_right hn h
      rw [show dx c b = -dx b c by unfold dx;ring] at h₂
      linarith only [h₂,mul_le_mul_of_nonneg_left hv hs]
    · linarith only [mul_le_mul_of_nonpos_right hp h,mul_le_mul_of_nonneg_left hu hs]
  apply nonneg_of_mul_nonneg_left _ (mul_pos (mul_pos ha hb) hc)
  have hk := polarization b c
  have hl := paid (x:=a) hd' cd hd
  have h₂ := mul_nonneg ha.le (add_nonneg (mul_nonneg cb (sq_nonneg c.Z))
    (mul_nonneg cc (sq_nonneg b.Z)))
  have h₃ := mul_nonneg (mul_nonneg ca hd.le) (mul_pos hb hc).le
  linarith only [h₁,h₂,h₃,congrArg (fun x => a.Z * x) hk,congrArg (fun x => x*b.Z*c.Z) hl]

end Law

end RC.Hub
