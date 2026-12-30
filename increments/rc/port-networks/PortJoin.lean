import PortForm

/-!
A certificate can use different left and right budgets. The product
condition at a join is on the square of the effective link strength.
The join is algebra on unnormalized five-mass records.
-/
noncomputable section
namespace RC.Mirror.Port
variable {q l b c r m : ℝ} {A B : Law}

def splice (q m : ℝ) (A B : Law) : Law where
  Z := A.Z*B.Z - (1-q)*m*A.S*B.P
  P := A.P*B.Z + m*(A.J-(1-q)*A.L)*B.P
  S := A.Z*B.S + m*A.S*(B.J-(1-q)*B.L)
  L := A.P*B.S + m*(A.J*B.L+A.L*B.J-(1-q)*A.L*B.L)
  J := m*A.J*B.J

def rev (A : Law) : Law := ⟨A.Z,A.S,A.P,A.L,A.J⟩
def scale (u : ℝ) (A : Law) : Law := ⟨u*A.Z,u*A.P,u*A.S,u*A.L,u*A.J⟩

lemma rev_quad (A : Law) (q l r : ℝ) :
    quad (rev A) q r l = quad A q l r := by
  simp only [quad,Law.cov,rev]
  ring

lemma scale_quad (A : Law) (q l r u : ℝ) :
    quad (scale u A) q l r = u^4 * quad A q l r := by
  simp only [quad,Law.cov,scale]
  ring

lemma mirror_as_splice (A : Law) (q : ℝ) {t : ℝ} (ht : 0 < t) :
    A.double q t = scale ((1+t)^2) (splice q (strength t) A (rev A)) := by
  have ht' : 0 < 1+t := by positivity
  simp only [Law.double,scale,splice,rev,strength,Law.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp <;> ring

lemma mul_den (A B : Law) (q b r m x y : ℝ) :
    den A q b (b * den B q r x y) (m * num B q r x y) =
      b * den (splice q m A B) q r x y := by
  simp only [den,num,splice]
  ring

lemma mul_num (A B : Law) (q b r m x y : ℝ) :
    num A q b (b * den B q r x y) (m * num B q r x y) =
      b * num (splice q m A B) q r x y := by
  simp only [den,num,splice]
  ring

set_option maxHeartbeats 1100000 in
theorem glue_identity (A B : Law) (q l b c r m x y : ℝ) :
    (b^2*c)*gap (splice q m A B) q l r x y =
      c * gap A q l b (b * den B q r x y) (m * num B q r x y) +
      l*b^2*m^2*A.J^2 * gap B q c r x y +
      l*b^2*A.J^2*(b*c-m^2)*(den B q r x y)^2 := by
  have eq : (splice q m A B).J = m*A.J*B.J := rfl
  unfold gap
  rw [mul_den,mul_num,eq]
  unfold dist
  ring

theorem glue (hl : 0 ≤ l) (hb : 0 < b) (hc : 0 < c)
    (hm : m^2 ≤ b*c) (ha : Safe A q l b) (hd : Safe B q c r) :
    Safe (splice q m A B) q l r := by
  intro x y
  apply nonneg_of_mul_nonneg_right _ (show 0 < b^2*c by positivity)
  rw [glue_identity]
  exact add_nonneg (add_nonneg (mul_nonneg hc.le (ha _ _))
    (mul_nonneg (by positivity) (hd _ _)))
    (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hm)) (sq_nonneg _))

theorem hetero (hq : q < 1) (hl : 0 < l) (hb : 0 < b) (hc : 0 < c)
    (hr : 0 < r) (hm : m^2 ≤ b*c)
    (a : 0 < lead A q l b) (d : 0 < lead B q c r)
    (ha : 0 ≤ quad A q l b) (hd : 0 ≤ quad B q c r) :
    0 ≤ quad (splice q m A B) q l r :=
  to_quad hq hl hr (glue hl.le hb hc hm (of_quad a hl.le ha) (of_quad d hc.le hd))

/-- The transition on a finite record also works with real graph inputs of
distinct sizes. This statement makes no graph realization assumption for the output. -/
theorem two_panels (p : Panel) (z : Panel) (hq : 0 < q) (hq' : q < 1)
    (hl : 0 < l) (hb : 0 < b) (hc : 0 < c) (hr : 0 < r)
    (hl' : l ≤ 1) (hc' : c ≤ 1) (hlb : l*b < 1) (hcr : c*r < 1)
    (hm : m^2 ≤ b*c)
    (ha : 0 ≤ quad (p.read q) q l b) (hd : 0 ≤ quad (z.read q) q c r) :
    0 ≤ quad (splice q m (p.read q) (z.read q)) q l r :=
  to_quad hq' hl hr (glue hl.le hb hc hm
    ((panel_iff p hq hq' hl hl' hb hlb).mpr ha)
    ((panel_iff z hq hq' hc hc' hr hcr).mpr hd))

end RC.Mirror.Port
