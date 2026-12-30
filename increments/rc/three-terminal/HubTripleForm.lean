import HubTriplePay

/-!
The three pairwise bounds on the five partition masses suffice. In
particular no lower bound by the sum of all three products is assumed.
-/

noncomputable section
namespace RC.Hub.Triple

structure Boundary (n x y k t : ℝ) : Prop where
  nn : 0 ≤ n
  nx : 0 ≤ x
  ny : 0 ≤ y
  nk : 0 ≤ k
  nt : 0 ≤ t
  xy_xk : x*y + x*k ≤ n*t
  xy_yk : x*y + y*k ≤ n*t
  xk_yk : x*k + y*k ≤ n*t

lemma three_products (a b c d U V W P : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : a+b ≤ d) (hac : a+c ≤ d) (hbc : b+c ≤ d)
    (hP : 0 ≤ P) (hu : 0 ≤ U+P) (hv : 0 ≤ V+P) (hw : 0 ≤ W+P)
    (hjoint : 0 ≤ U+V+W+2*P) :
    0 ≤ a*U + b*V + c*W + d*P := by
  let e := min a (min b c)
  have he : 0 ≤ e := le_min ha (le_min hb hc)
  have h₁ : e ≤ a := min_le_left _ _
  have h₂ : e ≤ b := (min_le_right a _).trans (min_le_left _ _)
  have h₃ : e ≤ c := (min_le_right a _).trans (min_le_right _ _)
  have h₄ : a+b+c-d ≤ e := by
    apply le_min
    · linarith only [hbc]
    apply le_min
    · linarith only [hac]
    linarith only [hab]
  calc
    0 ≤ (a-e)*(U+P) + (b-e)*(V+P) + (c-e)*(W+P) +
        e*(U+V+W+2*P) + (e-(a+b+c-d))*P :=
      add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr h₁) hu)
        (mul_nonneg (sub_nonneg.mpr h₂) hv))
        (mul_nonneg (sub_nonneg.mpr h₃) hw)) (mul_nonneg he hjoint))
        (mul_nonneg (sub_nonneg.mpr h₄) hP)
    _ = _ := by ring

def combine (n x y k t : ℝ) (A B C K T : Law) : Law :=
  ⟨n*A.D+x*B.D+y*C.D+k*K.D+t*T.D,
   n*A.U+x*B.U+y*C.U+k*K.U+t*T.U,
   n*A.V+x*B.V+y*C.V+k*K.V+t*T.V,
   n*A.W+x*B.W+y*C.W+k*K.W+t*T.W,
   n*A.J+x*B.J+y*C.J+k*K.J+t*T.J⟩

lemma expansion (n x y k t : ℝ) (A B C K T : Law)
    (hk : K.D = 0 ∧ K.U = 0) (ht : T.D = 0 ∧ T.U = 0) :
    (combine n x y k t A B C K T).cov =
      n^2*A.cov + x^2*B.cov + y^2*C.cov +
      n*x*phi A B + n*y*phi A C + n*k*phi A K +
      x*t*phi B T + y*t*phi C T +
      (x*y*phi B C + x*k*phi B K + y*k*phi C K + n*t*phi A T) := by
  simp only [combine,Law.cov,phi,hk.1,hk.2,ht.1,ht.2]
  ring

theorem combine_nonneg {n x y k t : ℝ} {A B C K T : Law}
    (h : Boundary n x y k t) (f : TripleFaces A B C K T)
    (hk : K.D = 0 ∧ K.U = 0) (ht : T.D = 0 ∧ T.U = 0) :
    0 ≤ (combine n x y k t A B C K T).cov := by
  rw [expansion _ _ _ _ _ _ _ _ _ _ hk ht]
  refine add_nonneg ?_ (three_products _ _ _ _ _ _ _ _
    (mul_nonneg h.nx h.ny) (mul_nonneg h.nx h.nk) (mul_nonneg h.ny h.nk)
    h.xy_xk h.xy_yk h.xk_yk f.atp f.bc f.bk f.ck f.triple)
  refine add_nonneg ?_ (mul_nonneg (mul_nonneg h.ny h.nt) f.ct)
  refine add_nonneg ?_ (mul_nonneg (mul_nonneg h.nx h.nt) f.bt)
  refine add_nonneg ?_ (mul_nonneg (mul_nonneg h.nn h.nk) f.ak)
  refine add_nonneg ?_ (mul_nonneg (mul_nonneg h.nn h.ny) f.ac)
  refine add_nonneg ?_ (mul_nonneg (mul_nonneg h.nn h.nx) f.ab)
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg n) f.ca)
    (mul_nonneg (sq_nonneg x) f.cb)) (mul_nonneg (sq_nonneg y) f.cc)

theorem form_nonneg {q : ℝ} {z : ℕ → ℝ} {n x y k t : ℝ}
    (H : Eligible q z) (h : Boundary n x y k t) :
    0 ≤ (combine n x y k t (w00 q z) (w05 q z) (w09 q z) (w12 q z) (w13 q z)).cov :=
  combine_nonneg h (triple_faces H) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

end RC.Hub.Triple
