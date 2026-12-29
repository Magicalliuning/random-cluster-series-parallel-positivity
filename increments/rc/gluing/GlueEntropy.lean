import GlueFinite

/-!
The entropy of a finite gluing over a common deterministic observation.
The optimal joint law is conditionally independent given the observation.
The proof treats all zero masses without epsilon arguments.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace RC.Glue
variable {W X Y S : Type*} [Fintype W] [Fintype X] [Fintype Y] [Fintype S]
variable {l : W → X} {r : W → Y} {f : X → S} {g : Y → S}

lemma expected_log (f : W → X) (p : W → ℝ) (u : X → ℝ) (hu : push f p = u) :
    ∑ w, p w * log (u (f w)) = -entropy u := by
  rw [← integrate f p (fun x => log (u x)),hu,entropy,← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [negMulLog_def]
  ring

def logWeight (l : W → X) (r : W → Y) (f : X → S) (u : X → ℝ) (v : Y → ℝ) (w : W) : ℝ :=
  log (u (l w)) + log (v (r w)) - log (push f u (f (l w)))

lemma log_identity {p : W → ℝ} {u : X → ℝ} {v : Y → ℝ}
    (hl : push l p = u) (hr : push r p = v) (f : X → S) :
    ∑ w, p w * logWeight l r f u v w =
      -(entropy u + entropy v - entropy (push f u)) := by
  have hf : push (f ∘ l) p = push f u := by rw [← successive,hl]
  simp only [logWeight,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [expected_log l p u hl,expected_log r p v hr]
  have he := expected_log (f ∘ l) p (push f u) hf
  rw [show (∑ w, p w * log (push f u (f (l w)))) = _ from he]
  ring

omit [Fintype S] [Fintype Y] in
lemma logWeight_of_pos {p : W → ℝ} (hp : p ∈ stdSimplex ℝ W)
    (l : W → X) (r : W → Y) (f : X → S) {w : W} (hw : 0 < p w) :
    0 < bind l r f (push l p) (push r p) w ∧
    logWeight l r f (push l p) (push r p) w =
      log (bind l r f (push l p) (push r p) w) := by
  have hu := hw.trans_le (dominates l hp.1 w)
  have hv := hw.trans_le (dominates r hp.1 w)
  have hs := hu.trans_le (dominates f (law_push l hp).1 (l w))
  refine ⟨div_pos (mul_pos hu hv) hs,?_⟩
  rw [bind,log_div (mul_pos hu hv).ne' hs.ne',log_mul hu.ne' hv.ne',logWeight]

theorem Pull.entropy_bound (D : Pull l r f g) {p : W → ℝ} (hp : p ∈ stdSimplex ℝ W) :
    entropy p ≤ entropy (push l p) + entropy (push r p) - entropy (push f (push l p)) := by
  let u := push l p
  let v := push r p
  let q := bind l r f u v
  have hq : q ∈ stdSimplex ℝ W := D.law (law_push l hp) (law_push r hp) (D.matching p)
  have hs : ∀ w, negMulLog (p w) + p w * logWeight l r f u v w ≤ q w - p w := by
    intro w
    rcases (hp.1 w).eq_or_lt with h|h
    · simp only [← h,negMulLog_zero,zero_mul,add_zero,sub_zero]
      exact hq.1 _
    obtain ⟨h₁,h₂⟩ := logWeight_of_pos hp l r f h
    have he := pointwise (hp.1 w) (logWeight l r f u v w)
    change logWeight l r f u v w = log (q w) at h₂
    rwa [show exp (logWeight l r f u v w) = q w from h₂ ▸ exp_log h₁] at he
  have ht := sum_le_sum (s := univ) (fun w _ => hs w)
  rw [sum_add_distrib,sum_sub_distrib,hp.2,hq.2,log_identity (l:=l) (r:=r)
    (p:=p) (u:=u) (v:=v) rfl rfl f] at ht
  change entropy p + -(entropy u + entropy v - entropy (push f u)) ≤ 1-1 at ht
  change entropy p ≤ entropy u + entropy v - entropy (push f u)
  linarith

theorem Pull.entropy_bind (D : Pull l r f g) {u : X → ℝ} {v : Y → ℝ}
    (hu : u ∈ stdSimplex ℝ X) (hv : v ∈ stdSimplex ℝ Y) (h : push f u = push g v) :
    entropy (bind l r f u v) = entropy u + entropy v - entropy (push f u) := by
  let q := bind l r f u v
  have hq : q ∈ stdSimplex ℝ W := D.law hu hv h
  have hl : push l q = u := D.left hu h
  have hr : push r q = v := D.right hv h
  have he : entropy q = - ∑ w, q w * logWeight l r f u v w := by
    rw [entropy,← sum_neg_distrib]
    refine sum_congr rfl fun w _ => ?_
    rcases (hq.1 w).eq_or_lt with hw|hw
    · rw [← hw]; simp
    have he := (logWeight_of_pos hq l r f hw).2
    rw [hl,hr] at he
    rw [he,negMulLog_def]
    change -(q w) * log (q w) = -(q w * log (q w))
    ring
  rw [log_identity hl hr f,neg_neg] at he
  exact he

theorem Pull.optimal (D : Pull l r f g) (u : X → ℝ) (v : Y → ℝ) (h₀ : ℝ) :
    (∃ p ∈ stdSimplex ℝ W, push l p = u ∧ push r p = v ∧ h₀ ≤ entropy p) ↔
    u ∈ stdSimplex ℝ X ∧ v ∈ stdSimplex ℝ Y ∧ push f u = push g v ∧
      h₀ ≤ entropy u + entropy v - entropy (push f u) := by
  constructor
  · rintro ⟨p,hp,rfl,rfl,hh⟩
    exact ⟨law_push _ hp,law_push _ hp,D.matching p,hh.trans (D.entropy_bound hp)⟩
  · rintro ⟨hu,hv,h,hh⟩
    exact ⟨_,D.law hu hv h,D.left hu h,D.right hv h,
      hh.trans (D.entropy_bind hu hv h).symm.le⟩

end RC.Glue
