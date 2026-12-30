import PortUnbounded

/-! The endpoint m = 1 is allowed in the algebra, even though no positive
finite pair of links has that strength. This is useful for two-vertex gluing. -/
noncomputable section
namespace RC.Mirror.Port
open OMA.S_random_cluster_connectivity_positive_correlation
universe u
variable {q : ℝ} {A : Law}

lemma safe_one (hq : 0 < q) (p : Physical A) (h : 0 ≤ A.quartic q 1) :
    Safe A q 1 1 := by
  have hP := p.both.trans (sub_nonneg.mp p.first)
  have hS := p.both.trans (sub_nonneg.mp p.second)
  have hZ := p.z
  have hJ := p.j
  obtain ⟨hp,hs⟩ := p.bounds
  rcases (show A.J ≤ A.Z by linarith only [hp,hP]).eq_or_lt with he|hn
  · have ep : A.P = 0 := by linarith only [hp,hP,he]
    have es : A.S = 0 := by linarith only [hs,hS,he]
    have el : A.L = 0 := by linarith only [ep,p.both,p.first]
    intro x y
    unfold gap dist den num
    rw [ep,es,el,he]
    apply le_of_eq
    ring
  · have ha : 0 < lead A q 1 1 := by
      unfold lead
      rcases hP.eq_or_lt with ep|hp'
      · rw [← ep]
        linarith only [mul_pos (sub_pos.mpr hn) (add_pos_of_pos_of_nonneg hZ hJ)]
      · have h2 := pow_le_pow_left₀ (add_nonneg hP hJ) hp 2
        linarith only [h2,mul_nonneg hP hJ,mul_pos hq (sq_pos_of_pos hp')]
    exact of_quad ha zero_le_one (by rw [same];exact h)

lemma scaled_safe (A : Law) (d : ℝ) (h : Safe A q 1 1) : Safe (scale d A) q 1 1 := by
  intro x y
  have he : gap (scale d A) q 1 1 x y = d^2 * gap A q 1 1 x y := by
    simp only [gap,dist,den,num,scale];ring
  rw [he]
  exact mul_nonneg (sq_nonneg _) (h x y)

theorem endpoint {family : Panel.{u} → Prop} (hq : 0 < q) (hq' : q < 1)
    (init : ∀ p, family p → 0 ≤ (p.read q).quartic q 1)
    (h : Built family q 1 A) : Physical A ∧ Safe A q 1 1 := by
  induction h with
  | leaf p hp => exact ⟨graph p hq,safe_one hq (graph p hq) (init p hp)⟩
  | @turn a _ ih =>
    have hi := to_quad hq' zero_lt_one zero_lt_one ih.2
    refine ⟨ih.1.reverse,safe_one hq ih.1.reverse ?_⟩
    rwa [← same,rev_quad]
  | mul hd _ ih => exact ⟨ih.1.rescale hd,scaled_safe _ _ ih.2⟩
  | step hr hrs _ _ ia ib =>
    exact ⟨ia.1.join ib.1 hq hr hrs,
      glue zero_le_one zero_lt_one zero_lt_one (by nlinarith) ia.2 ib.2⟩

theorem preserve_one {family : Panel.{u} → Prop} (hq : 0 < q) (hq' : q < 1)
    (init : ∀ p, family p → 0 ≤ (p.read q).quartic q 1)
    (h : Built family q 1 A) : 0 ≤ A.quartic q 1 := by
  rw [← same]
  exact to_quad hq' zero_lt_one zero_lt_one (endpoint hq hq' init h).2

/-- Indecomposability concerns the five masses, with arbitrary positive
rescaling and reversal. It makes no assertion about vertex connectivity. -/
def Atomic (q : ℝ) (p : Panel.{u}) :=
  ¬ Built (fun z : Panel.{u} => z.n < p.n) q 1 (p.read q)

theorem smaller_bad (hq : 0 < q) (hq' : q < 1) (p : Panel.{u})
    (h : (p.read q).quartic q 1 < 0) (hc : ¬ Atomic q p) :
    ∃ z : Panel.{u}, z.n < p.n ∧ (z.read q).quartic q 1 < 0 := by
  by_contra! hn
  exact h.not_ge (preserve_one (family:=fun z => z.n < p.n) hq hq' hn (not_not.mp hc))

theorem reduce_panel (hq : 0 < q) (hq' : q < 1)
    (check : ∀ p : Panel.{u}, Atomic q p → 0 ≤ (p.read q).quartic q 1)
    (p : Panel.{u}) : 0 ≤ (p.read q).quartic q 1 := by
  induction p using WellFounded.induction (measure (fun z : Panel.{u} => z.n)).wf with
  | h p ih =>
    by_cases ha : Atomic q p
    · exact check p ha
    · exact preserve_one (family:=fun z => z.n < p.n) hq hq'
        (fun z hz => ih z hz) (not_not.mp ha)

/-- Exact reduction of the original four-point conjecture. The remaining
scalar sign on indecomposable graph laws is open. -/
theorem target_iff_atomic :
    Target.{u} ↔ ∀ (q : ℝ), 0 < q → q < 1 → ∀ p : Panel.{u},
      Atomic q p → 0 ≤ (p.read q).quartic q 1 := by
  rw [unbounded_iff]
  exact ⟨fun h q hq hq' p _ => h q hq hq' p,
    fun h q hq hq' => reduce_panel hq hq' (h q hq hq')⟩

lemma n_pos (p : Panel.{u}) : 0 < p.n := by
  let _ : Nonempty p.V := ⟨p.a⟩
  exact Fintype.card_pos

/-- In particular an actual heterogeneous two-link junction is never atomic. -/
theorem not_atomic_connect (p z : Panel.{u}) {x y : ℝ} (hq : 0 < q) (hx : 0 < x)
    (hy : 0 < y) : ¬Atomic q (RC.Bridge.connect p z hq hx hy) := by
  intro h
  apply h
  rw [RC.Bridge.read_connect,as_splice _ _ _ hx hy]
  refine .mul (by positivity) (.step (coupling_pos hx hy).le (any_links hx hy).le
    (.leaf p ?_) (.turn (.leaf z ?_)))
  · rw [RC.Bridge.size]
    exact Nat.lt_add_of_pos_right (n_pos z)
  · rw [RC.Bridge.size]
    exact Nat.lt_add_of_pos_left (n_pos p)

end RC.Mirror.Port
