import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset Real
namespace RC

variable {ι : Type*} [Fintype ι]

def entropy (p : ι → ℝ) : ℝ := ∑ i, negMulLog (p i)

def mass (u : ι → ℝ) := ∑ i, exp (u i)

def score (p u : ι → ℝ) := entropy p + ∑ i, p i * u i

lemma entropy_cont : Continuous (entropy (ι := ι)) := by unfold entropy; fun_prop

lemma entropy_concave : ConcaveOn ℝ (stdSimplex ℝ ι) entropy := by
  refine ⟨convex_stdSimplex _ _, ?_⟩
  intro p hp r hr a b ha hb hab
  simp only [entropy, smul_eq_mul, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply]
  exact sum_le_sum fun i _ =>
    concaveOn_negMulLog.2 (hp.1 i) (hr.1 i) ha hb hab

lemma mass_pos [Nonempty ι] (u : ι → ℝ) : 0 < mass u :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

lemma pointwise {x : ℝ} (hx : 0 ≤ x) (v : ℝ) :
    negMulLog x + x*v ≤ exp v - x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, (exp_pos v).le]
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (v - log x)) hx
  rw [exp_sub, exp_log h, div_mul_cancel₀ _ h.ne'] at he
  rw [negMulLog_def]
  linarith

lemma score_le [Nonempty ι] {p : ι → ℝ} (hp : p ∈ stdSimplex ℝ ι) (u : ι → ℝ) :
    score p u ≤ log (mass u) := by
  have h := sum_le_sum (s := univ) fun i _ => pointwise (hp.1 i) (u i - log (mass u))
  simp only [mul_sub, exp_sub, exp_log (mass_pos u), sum_add_distrib, sum_sub_distrib,
    div_eq_mul_inv, ← sum_mul, hp.2, one_mul] at h
  unfold score entropy
  rw [show (∑ i, exp (u i)) = mass u from rfl, mul_inv_cancel₀ (mass_pos u).ne'] at h
  linarith

lemma attain [Nonempty ι] (u : ι → ℝ) :
    ∃ p ∈ stdSimplex ℝ ι, score p u = log (mass u) := by
  let p := fun i => exp (u i) / mass u
  have hp : p ∈ stdSimplex ℝ ι :=
    ⟨fun i => (div_pos (exp_pos _) (mass_pos u)).le, by
      simp only [p, div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ (mass_pos u).ne'⟩
  refine ⟨p, hp, ?_⟩
  calc
    score p u = ∑ i, p i * log (mass u) := by
      unfold score entropy
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [negMulLog_def, show log (p i) = u i - log (mass u) by
        unfold p; rw [log_div (exp_pos _).ne' (mass_pos u).ne', log_exp]]
      ring
    _ = _ := by rw [← sum_mul, hp.2, one_mul]

theorem gibbs {κ : Type*} [Fintype κ] (u : ι → ℝ) (v : κ → ℝ) :
    mass u ≤ mass v ↔
      ∀ p ∈ stdSimplex ℝ ι, ∃ r ∈ stdSimplex ℝ κ, score p u ≤ score r v := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    simp only [stdSimplex_of_isEmpty_index, Set.notMem_empty, false_implies, implies_true,
      iff_true, mass, Fintype.sum_empty]
    exact sum_nonneg fun _ _ => (exp_pos _).le
  | inr h =>
    cases isEmpty_or_nonempty κ with
    | inl h' =>
      have hv : mass v = 0 := Fintype.sum_empty _
      obtain ⟨p,hp,_⟩ := attain u
      constructor
      · intro hle; exact False.elim ((mass_pos u).not_ge (hv ▸ hle))
      · intro H
        obtain ⟨r,hr,_⟩ := H p hp
        simp [stdSimplex_of_isEmpty_index] at hr
    | inr h' =>
      rw [← Real.log_le_log_iff (mass_pos u) (mass_pos v)]
      constructor
      · intro hle p hp
        obtain ⟨r,hr,he⟩ := attain v
        exact ⟨r,hr, (score_le hp u).trans (hle.trans he.ge)⟩
      · intro H
        obtain ⟨p,hp,he⟩ := attain u
        obtain ⟨r,hr,hle⟩ := H p hp
        exact he.ge.trans (hle.trans (score_le hr v))

end RC
