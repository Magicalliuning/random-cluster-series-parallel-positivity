import HubFaces

/-! Repeated-arm terms reduced to insertion of a test copy.
Compare Lijia Liu, extremal sign report, §5.1 (15). -/

noncomputable section
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base
variable {q : ℝ} {z : ℕ → ℝ}

def Law.insertX (q : ℝ) (v : Law) : Law :=
  ⟨0,v.D+q*v.U-v.J,0,v.V+q*v.W+v.J,0⟩

def Law.fee (v w : Law) := (v.D+v.V)*w.J + (w.D+w.V)*v.J

lemma phi_comm (x y : Law) : phi x y = phi y x := by unfold phi; ring

lemma copy (q : ℝ) (x y : Law) :
    phi x (y.insertX q) + phi (x.insertX q) y = q*phi x y + x.fee y := by
  simp only [phi,Law.insertX,Law.fee]
  ring

lemma copy_self (q : ℝ) (x : Law) :
    phi x (x.insertX q) = q*x.cov + (x.D+x.V)*x.J := by
  simp only [phi,Law.insertX,Law.cov]
  ring

lemma copies (q : ℝ) (z : ℕ → ℝ) :
    w03 q z = (w00 q z).insertX q ∧
    w07 q z = (w05 q z).insertX q ∧
    w11 q z = (w09 q z).insertX q ∧
    w15 q z = (w13 q z).insertX q := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply law_ext <;>
    simp [w03,w00,w07,w05,w11,w09,w15,w13,Law.insertX] <;> ring

structure Costs (q : ℝ) (z : ℕ → ℝ) : Prop where
  own : 0 ≤ phi (w00 q z) (w03 q z)
  two : 0 ≤ phi (w00 q z) (w07 q z) + phi (w03 q z) (w05 q z)
  three : 0 ≤ phi (w00 q z) (w15 q z) + phi (w03 q z) (w13 q z) +
              phi (w05 q z) (w11 q z) + phi (w07 q z) (w09 q z)
  both : 0 ≤ phi (w05 q z) (w15 q z) + phi (w07 q z) (w13 q z)

set_option maxHeartbeats 1100000 in
theorem costs (H : Eligible q z) : Costs q z := by
  have f := faces H
  obtain ⟨a,b,c,d⟩ := copies q z
  have hq := H.low
  have hd := H.sep
  have hz := H.nn
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  have h4 := hz 4
  have h5 := hz 5
  have h6 := hz 6
  have h7 := hz 7
  have h8 := hz 8
  have h9 := hz 9
  have h10 := hz 10
  have h11 := hz 11
  have h12 := hz 12
  have h13 := hz 13
  have e₀ : 0 ≤ ((w00 q z).D + (w00 q z).V) * (w00 q z).J := by
    simp only [w00]
    positivity
  have e₁ : 0 ≤ (w00 q z).fee (w05 q z) := by simp only [Law.fee,w00,w05]; positivity
  have e₂ : 0 ≤ (w00 q z).fee (w13 q z) := by simp only [Law.fee,w00,w13]; positivity
  have e₃ : 0 ≤ (w05 q z).fee (w09 q z) := by simp only [Law.fee,w05,w09]; positivity
  have e₄ : 0 ≤ (w05 q z).fee (w13 q z) := by simp only [Law.fee,w05,w13]; positivity
  constructor
  · rw [a,copy_self]
    exact add_nonneg (mul_nonneg hq.le f.ca) e₀
  · rw [a,b,copy]
    exact add_nonneg (mul_nonneg hq.le f.ag) e₁
  · rw [a,b,c,d,copy,add_assoc,copy]
    linarith only [mul_nonneg hq.le f.mixed,e₂,e₃]
  · rw [d,b,copy]
    exact add_nonneg (mul_nonneg hq.le f.gt) e₄

end RC.Hub
