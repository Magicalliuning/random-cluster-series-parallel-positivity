import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
An interior test for finite signed sums of products of Bernstein
monomials. Every coordinate of every summand is damped at both endpoints.
The same point works for all directions and for the curvature test.
-/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace RC.Box

lemma min_second {F G : ℝ → ℝ} (h : ∀ s, F 0 ≤ F s)
    (hd : ∀ s, HasDerivAt F (G s) s) {k : ℝ} (h2 : HasDerivAt G k 0) :
    G 0 = 0 ∧ 0 ≤ k := by
  have hz := (show IsLocalMin F 0 from Filter.Eventually.of_forall h).hasDerivAt_eq_zero (hd 0)
  refine ⟨hz,?_⟩
  by_contra! hn
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (G (0+t) - G 0) < 0 :=
    h2.tendsto_slope_zero_right.eventually (gt_mem_nhds hn)
  obtain ⟨b,hb,hm⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope F G (show 0 < b from hb)
    hc.continuousOn (fun x _ => hd x)
  have hn' : c⁻¹ • (G (0+c) - G 0) < 0 := hm hc'
  rw [zero_add,hz,sub_zero,smul_eq_mul,he,sub_zero] at hn'
  exact hn'.not_ge (mul_nonneg (inv_nonneg.mpr hc'.1.le)
    (div_nonneg (sub_nonneg.mpr (h b)) (show 0 < b from hb).le))

def flow (p d s : ℝ) := p * Real.exp (d*s) / (1-p+p*Real.exp (d*s))

lemma flow_bounds {p : ℝ} (hp : 0 < p ∧ p < 1) (d s : ℝ) :
    0 < flow p d s ∧ flow p d s < 1 := by
  have he := mul_pos hp.1 (Real.exp_pos (d*s))
  have h1 := sub_pos.mpr hp.2
  exact ⟨div_pos he (add_pos h1 he),(div_lt_one (add_pos h1 he)).mpr
    (lt_add_of_pos_left _ h1)⟩

@[simp] lemma flow_zero (p d : ℝ) : flow p d 0 = p := by simp [flow]

lemma flow_deriv {p : ℝ} (hp : 0 < p ∧ p < 1) (d s : ℝ) :
    HasDerivAt (flow p d) (flow p d s * (1-flow p d s) * d) s := by
  have h := (((hasDerivAt_id' s).const_mul d).exp.const_mul p)
  have hpos := add_pos (sub_pos.mpr hp.2) (mul_pos hp.1 (Real.exp_pos (d*s)))
  have hd := h.div (h.const_add (1-p)) hpos.ne'
  convert! hd using 1
  unfold flow
  field_simp

lemma power_deriv {f : ℝ → ℝ} {x c : ℝ} (hf : HasDerivAt f (f x*c) x) (n : ℕ) :
    HasDerivAt (fun s => f s ^ n) (f x ^ n * ((n : ℝ)*c)) x := by
  induction n with
  | zero => simpa using (hasDerivAt_const x (1 : ℝ))
  | succ n ih =>
    simp only [pow_succ]
    convert! ih.mul hf using 1
    push_cast
    ring

variable {ι β : Type*}

def term (S : Finset ι) (a b : ι → ℕ) (p : ι → ℝ) :=
  ∏ i ∈ S, p i ^ a i * (1-p i) ^ b i

def score (S : Finset ι) (a b : ι → ℕ) (p v : ι → ℝ) :=
  ∑ i ∈ S, ((a i : ℝ)*(1-p i) - (b i : ℝ)*p i)*v i

def cost (S : Finset ι) (a b : ι → ℕ) (p v : ι → ℝ) :=
  ∑ i ∈ S, ((a i : ℝ) + b i)*p i*(1-p i)*(v i)^2

def path (p v : ι → ℝ) (s : ℝ) (i : ι) := flow (p i) (v i) s

def Inside (p : ι → ℝ) : Prop := ∀ i, 0 < p i ∧ p i < 1

@[simp] lemma path_zero (p v : ι → ℝ) : path p v 0 = p := by funext i; simp [path]

lemma unit_deriv {p : ℝ} (hp : 0 < p ∧ p < 1) (v s : ℝ) (a b : ℕ) :
    HasDerivAt (fun t => flow p v t ^ a * (1-flow p v t)^b)
      (flow p v s ^ a * (1-flow p v s)^b * ((a*(1-flow p v s) - b*flow p v s)*v)) s := by
  have hf := flow_deriv hp v s
  have h₁ : HasDerivAt (flow p v) (flow p v s * ((1-flow p v s)*v)) s := by
    rwa [← mul_assoc]
  have h₂ : HasDerivAt (fun t => 1-flow p v t)
      ((1-flow p v s)*(-flow p v s*v)) s := by
    convert! hf.const_sub (1 : ℝ) using 1
    ring
  have h₃ := (power_deriv h₁ a).mul (power_deriv (f := fun t => 1-flow p v t) h₂ b)
  convert! h₃ using 1
  ring

lemma term_deriv (S : Finset ι) (a b : ι → ℕ) {p : ι → ℝ}
    (hp : Inside p) (v : ι → ℝ) (s : ℝ) :
    HasDerivAt (fun t => term S a b (path p v t))
      (term S a b (path p v s) * score S a b (path p v s) v) s := by
  induction S using Finset.induction_on with
  | empty => simpa [term,score] using hasDerivAt_const s (1 : ℝ)
  | @insert i S hi ih =>
    simp only [term,score,prod_insert hi,sum_insert hi]
    convert! (unit_deriv (hp i) (v i) s (a i) (b i)).mul ih using 1
    simp only [term,score,path]
    ring

lemma score_deriv (S : Finset ι) (a b : ι → ℕ) {p : ι → ℝ}
    (hp : Inside p) (v : ι → ℝ) (s : ℝ) :
    HasDerivAt (fun t => score S a b (path p v t) v)
      (-cost S a b (path p v s) v) s := by
  unfold score cost
  rw [← sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h := flow_deriv (hp i) (v i) s
  convert! ((((h.const_sub 1).const_mul (a i : ℝ)).sub
    (h.const_mul (b i : ℝ))).mul_const (v i)) using 1
  simp only [path]
  ring

variable [Fintype ι]

def total (S : Finset β) (a b : β → ι → ℕ) (c : β → ℝ) (p : ι → ℝ) :=
  ∑ j ∈ S, c j * term univ (a j) (b j) p

def gradient (S : Finset β) (a b : β → ι → ℕ) (c : β → ℝ) (p v : ι → ℝ) :=
  ∑ j ∈ S, c j * term univ (a j) (b j) p * score univ (a j) (b j) p v

def curvature (S : Finset β) (a b : β → ι → ℕ) (c : β → ℝ) (p v : ι → ℝ) :=
  ∑ j ∈ S, c j * term univ (a j) (b j) p *
    ((score univ (a j) (b j) p v)^2 - cost univ (a j) (b j) p v)

lemma path_deriv (S : Finset β) (a b : β → ι → ℕ) (c : β → ℝ)
    {p : ι → ℝ} (hp : Inside p) (v : ι → ℝ) (s : ℝ) :
    HasDerivAt (fun t => total S a b c (path p v t))
      (gradient S a b c (path p v s) v) s := by
  unfold total gradient
  refine HasDerivAt.fun_sum fun j _ => ?_
  rw [mul_assoc]
  exact (term_deriv _ _ _ hp v s).const_mul _

lemma path_second (S : Finset β) (a b : β → ι → ℕ) (c : β → ℝ)
    {p : ι → ℝ} (hp : Inside p) (v : ι → ℝ) (s : ℝ) :
    HasDerivAt (fun t => gradient S a b c (path p v t) v)
      (curvature S a b c (path p v s) v) s := by
  unfold gradient curvature
  refine HasDerivAt.fun_sum fun j _ => ?_
  convert! ((term_deriv univ (a j) (b j) hp v s).const_mul (c j)).mul
    (score_deriv univ (a j) (b j) hp v s) using 1
  ring

theorem stationary (S : Finset β) (a b : β → ι → ℕ) (c : β → ℝ)
    (hpos : ∀ j ∈ S, ∀ i, 0 < a j i ∧ 0 < b j i)
    {x : ι → ℝ} (hx : Inside x) (hn : total S a b c x < 0) :
    ∃ p, Inside p ∧ total S a b c p ≤ total S a b c x ∧
      ∀ v, gradient S a b c p v = 0 ∧ 0 ≤ curvature S a b c p v := by
  let D : Set (ι → ℝ) := {p | ∀ i, p i ∈ Set.Icc (0 : ℝ) 1}
  have hD : IsCompact D := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hcont : Continuous (total S a b c) := by
    unfold total term
    fun_prop
  have hxD : x ∈ D := fun i => ⟨(hx i).1.le,(hx i).2.le⟩
  obtain ⟨p,hp,hm⟩ := hD.exists_isMinOn ⟨x,hxD⟩ hcont.continuousOn
  have hneg := (hm hxD).trans_lt hn
  have hi : Inside p := by
    intro i
    have hz : p i ≠ 0 ∧ p i ≠ 1 := by
      by_contra h
      have he : total S a b c p = 0 := by
        refine sum_eq_zero fun j hj => ?_
        rw [term,prod_eq_zero (mem_univ i) ?_,mul_zero]
        obtain ⟨ha,hb⟩ := hpos j hj i
        by_cases hi : p i = 0
        · simp [hi,zero_pow ha.ne']
        have hi' : p i = 1 := by by_contra h1;exact h ⟨hi,h1⟩
        simp [hi',zero_pow hb.ne']
      exact hneg.ne he
    exact ⟨lt_of_le_of_ne (hp i).1 hz.1.symm,lt_of_le_of_ne (hp i).2 hz.2⟩
  refine ⟨p,hi,hm hxD,fun v => ?_⟩
  have hflow (s : ℝ) : path p v s ∈ D := fun i =>
    ⟨(flow_bounds (hi i) (v i) s).1.le,(flow_bounds (hi i) (v i) s).2.le⟩
  have hbase : ∀ s, total S a b c (path p v 0) ≤ total S a b c (path p v s) := by
    rw [path_zero]
    exact fun s => hm (hflow s)
  have hh := min_second hbase (path_deriv S a b c hi v) (path_second S a b c hi v 0)
  simpa only [path_zero] using hh

end RC.Box
