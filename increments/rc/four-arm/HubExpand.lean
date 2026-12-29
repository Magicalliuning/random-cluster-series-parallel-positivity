import HubAll

/-! Polynomial identity for the full covariance numerator. -/
noncomputable section
namespace RC.Hub

def sumAt (B : ℕ → Law) (y : Quad ℝ) (f : Law → ℝ) : ℝ :=
  f (B 0) +
  y 0 * f (B 0) +
  y 1 * f (B 0) +
  y 0 * y 1 * f (B 3) +
  y 2 * f (B 0) +
  y 0 * y 2 * f (B 5) +
  y 1 * y 2 * f (B 6) +
  y 0 * y 1 * y 2 * f (B 7) +
  y 3 * f (B 0) +
  y 0 * y 3 * f (B 9) +
  y 1 * y 3 * f (B 10) +
  y 0 * y 1 * y 3 * f (B 11) +
  y 2 * y 3 * f (B 12) +
  y 0 * y 2 * y 3 * f (B 13) +
  y 1 * y 2 * y 3 * f (B 14) +
  y 0 * y 1 * y 2 * y 3 * f (B 15)

def numerator (B : ℕ → Law) (y : Quad ℝ) : ℝ :=
  sumAt B y Law.D * sumAt B y Law.W - sumAt B y Law.U * sumAt B y Law.V

def monomial (y : Quad ℝ) (t : Term) : ℝ :=
  t.2 * (y 0)^t.1.1 * (y 1)^t.1.2.1 * (y 2)^t.1.2.2.1 * (y 3)^t.1.2.2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem expand_all (B : ℕ → Law) (y : Quad ℝ) :
    numerator B y = ((coefficients B).map (monomial y)).sum := by
  simp only [numerator,sumAt,coefficients,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,monomial,phi,Law.cov]
  ring

theorem arm_nonneg {q : ℝ} {z : ℕ → ℝ} (H : Eligible q z) (y : Quad ℝ)
    (hy : ∀ i, 0 ≤ y i) : 0 ≤ numerator (book q z) y := by
  rw [expand_all]
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (all_coefficients H t ht) (pow_nonneg (hy 0) _)) (pow_nonneg (hy 1) _))
      (pow_nonneg (hy 2) _)) (pow_nonneg (hy 3) _)

end RC.Hub
