import HubFaces

/-!
A joint bound for the three mixed terms of an attachment on a,c,d.
The polarization and the two incident response comparisons are those
of the four-arm development. The point of the combined estimate is to
spend only two copies of the all-wired comparison.
-/

noncomputable section
namespace RC.Hub.Triple
open Law

def closed (q : ℝ) (A : Law) : Law :=
  ⟨0,0,A.D-A.J+q*A.V,A.U+A.J+q*A.W,0⟩

def miss (A : Law) : ℝ := A.D + A.U

lemma miss_eq (A : Law) : miss A = A.Z - A.Y := by
  unfold miss Law.Z Law.Y
  ring

lemma closed_base (q : ℝ) (A : Law) :
    phi A (closed q A) = q * A.cov + miss A * A.J := by
  simp only [phi,closed,cov,miss]
  ring

lemma closed_pair (q : ℝ) (A B : Law) :
    phi B (closed q A) + phi A (closed q B) =
      q * phi A B + miss B * A.J + miss A * B.J := by
  simp only [phi,closed,miss]
  ring

lemma closed_gain (q : ℝ) (B : Law) :
    dx B (closed q B) = B.Z * B.J - (1-q)*B.cov := by
  simp only [dx,closed,Law.Z,Law.X,Law.cov]
  ring

lemma pair_payment {q : ℝ} {A B K T : Law}
    (hK : K = closed q A) (hT : T = closed q B)
    (hq : 0 ≤ q) (h1 : q ≤ 1) (hAB : 0 ≤ phi A B)
    (hc : 0 ≤ B.cov) (hp : 0 < B.Z)
    (hA : 0 ≤ miss A) (hB : 0 ≤ miss B) (hJ : 0 ≤ A.J) :
    miss A * dx B T ≤ (phi B K + phi A T) * B.Z := by
  rw [hK,hT,closed_gain,closed_pair]
  calc
    _ ≤ miss A * (B.Z * B.J) := mul_le_mul_of_nonneg_left
      (sub_le_self _ (mul_nonneg (sub_nonneg.mpr h1) hc)) hA
    _ = miss A * B.J * B.Z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (add_nonneg (mul_nonneg hq hAB) (mul_nonneg hB hJ))) hp.le

lemma mixed_three {A B C K T : Law}
    (hb : 0 < B.Z) (hc : 0 < C.Z)
    (cb : 0 ≤ B.cov) (cc : 0 ≤ C.cov)
    (db : 0 ≤ dx B T) (dc : 0 ≤ dx C T)
    (u : ℝ) (hl : -miss A ≤ u) (hu : u ≤ miss A)
    (hd : dy B C = u * T.Z)
    (pb : miss A * dx B T ≤ (phi B K + phi A T) * B.Z)
    (pc : miss A * dx C T ≤ (phi C K + phi A T) * C.Z) :
    0 ≤ phi B C + phi B K + phi C K + 2 * phi A T := by
  have hp := mul_le_mul_of_nonneg_right pb hc.le
  have hq := mul_le_mul_of_nonneg_right pc hb.le
  have he : dx B C * dy B C + miss A * dx B T * C.Z + miss A * dx C T * B.Z =
      (miss A + u) * dx B T * C.Z + (miss A - u) * dx C T * B.Z := by
    rw [hd]
    unfold dx
    ring
  have h₁ := mul_nonneg (mul_nonneg (show 0 ≤ miss A + u by linarith only [hl]) db) hc.le
  have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) dc) hb.le
  apply nonneg_of_mul_nonneg_left _ (mul_pos hb hc)
  linarith only [hp,hq,he,h₁,h₂,polarization B C,
    mul_nonneg cb (sq_nonneg C.Z),mul_nonneg cc (sq_nonneg B.Z)]

lemma wiring (q : ℝ) (z : ℕ → ℝ) :
    w12 q z = closed q (w00 q z) ∧
    w13 q z = closed q (w05 q z) ∧
    w13 q z = closed q (w09 q z) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    apply law_ext <;> simp only [closed,w12,w00,w13,w05,w09] <;> ring

structure TripleFaces (A B C K T : Law) : Prop where
  ca : 0 ≤ A.cov
  cb : 0 ≤ B.cov
  cc : 0 ≤ C.cov
  ab : 0 ≤ phi A B
  ac : 0 ≤ phi A C
  ak : 0 ≤ phi A K
  atp : 0 ≤ phi A T
  bt : 0 ≤ phi B T
  ct : 0 ≤ phi C T
  bc : 0 ≤ phi B C + phi A T
  bk : 0 ≤ phi B K + phi A T
  ck : 0 ≤ phi C K + phi A T
  triple : 0 ≤ phi B C + phi B K + phi C K + 2 * phi A T

set_option maxHeartbeats 2000000 in
theorem triple_faces {q : ℝ} {z : ℕ → ℝ} (H : Eligible q z) :
    TripleFaces (w00 q z) (w05 q z) (w09 q z) (w12 q z) (w13 q z) := by
  obtain ⟨_,_,_,dB,dC,_,_⟩ := cross_facts H
  have fa := faces H
  have fc : 0 ≤ (w09 q z).cov ∧ 0 ≤ phi (w00 q z) (w09 q z) ∧
      0 ≤ phi (w09 q z) (w13 q z) := by
    have f := faces (H.rename sw23 (by decide +kernel))
    refine ⟨f.cg.trans_eq ?_,f.ag.trans_eq ?_,f.gt.trans_eq ?_⟩
    all_goals simp [phi,cov,w00,w05,w09,w13,permute,sw23,turn] <;> ring
  have hq := H.low
  have h0 := H.nn 0
  have h1 := H.nn 1
  have h2 := H.nn 2
  have h3 := H.nn 3
  have h4 := H.nn 4
  have h5 := H.nn 5
  have h6 := H.nn 6
  have h7 := H.nn 7
  have h8 := H.nn 8
  have h9 := H.nn 9
  have h10 := H.nn 10
  have h11 := H.nn 11
  have h12 := H.nn 12
  have h13 := H.nn 13
  have h14 := H.sep
  have hb : 0 < (w05 q z).Z := by simp only [Law.Z,w05]; positivity
  have hc : 0 < (w09 q z).Z := by simp only [Law.Z,w09]; positivity
  have hm : 0 ≤ miss (w00 q z) := by simp only [miss,w00]; positivity
  have hj : 0 ≤ (w00 q z).J := by simp only [w00]; positivity
  obtain ⟨hK,hT,hT'⟩ := wiring q z
  have pk : 0 ≤ phi (w00 q z) (w12 q z) := by
    rw [hK,closed_base]
    exact add_nonneg (mul_nonneg hq.le fa.ca) (mul_nonneg hm hj)
  have pb := pair_payment hK hT hq.le H.high.le fa.ag fa.cg hb hm
    (by simp only [miss,w05]; positivity) hj
  have pc := pair_payment hK hT' hq.le H.high.le fc.2.1 fc.1 hc hm
    (by simp only [miss,w09]; positivity) hj
  refine ⟨fa.ca,fa.cg,fc.1,fa.ag,fc.2.1,pk,fa.atp,fa.gt,fc.2.2,fa.mixed,
    nonneg_of_mul_nonneg_left ((mul_nonneg hm dB).trans pb) hb,
    nonneg_of_mul_nonneg_left ((mul_nonneg hm dC).trans pc) hc,
    mixed_three hb hc fa.cg fc.1 dB dC _ ?_ ?_ (y_difference q z) pb pc⟩
  all_goals simp only [miss,w00];linarith

end RC.Hub.Triple
