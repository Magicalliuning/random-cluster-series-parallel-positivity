import SwitchCore
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Fundamental cuts, path flow and signed incidence minors for completions. -/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Switch
open RC.Rank
variable {V : Type*} {k : ℕ} {F : Edges V} {P : Ports V k}

def diff (ψ : V → ℤ) (p : Port V) := ψ p.1 - ψ p.2
def side (T : Edges V) (x : V) (y : V) : ℤ := if connectivityEvent x y T then 1 else 0
def cut (T : Edges V) (p : Port V) : V → ℤ := side (T.erase (edge p)) p.1
def flux (T : Edges V) (p z : Port V) := diff (cut T p) z

lemma side_const {x y : V} (h : connectivityEvent x y F) (v : V) :
    side F v x = side F v y := by
  have he : connectivityEvent v x F ↔ connectivityEvent v y F :=
    ⟨fun t => t.trans h,fun t => t.trans h.symm⟩
  simp only [side,he]

lemma flux_other {p z : Port V} (hz : edge z ∈ F) (h : edge z ≠ edge p) :
    flux F p z = 0 :=
  sub_eq_zero.mpr (side_const (mem_conn (mem_erase.mpr ⟨h,hz⟩)) p.1)

lemma diff_flip (ψ : V → ℤ) {p z : Port V} (h : edge p = edge z) :
    (diff ψ p = diff ψ z ∧ p = z) ∨
    (diff ψ p = -diff ψ z ∧ p.1 = z.2 ∧ p.2 = z.1) := by
  rcases Sym2.eq_iff.mp h with h|h
  · rw [Prod.ext h.1 h.2]
    exact Or.inl ⟨rfl,rfl⟩
  · right
    refine ⟨?_,h⟩
    rw [diff,diff,h.1,h.2,neg_sub]

lemma diff_zero_of_edge (ψ : V → ℤ) {p z : Port V} (h : edge p = edge z)
    (h0 : diff ψ p = 0) : diff ψ z = 0 := by
  rcases diff_flip ψ h with h|h <;> omega

lemma potential_const {ψ : V → ℤ} (h : ∀ e ∈ F, diff ψ (orient e) = 0)
    {a b : V} (hab : connectivityEvent a b F) : ψ a = ψ b := by
  refine walk_const ψ ?_ hab
  intro u v he
  exact sub_eq_zero.mp (diff_zero_of_edge ψ (z := (u,v)) (edge_orient _) (h _ he))

variable [Finite V]

lemma flux_self (h : Tree F) {p : Port V} (hp : edge p ∈ F) : flux F p p = 1 := by
  have h0 : connectivityEvent p.1 p.1 (F.erase (edge p)) := SimpleGraph.Reachable.rfl
  simp [flux,diff,cut,side,h0,h.separates p hp]

lemma flux_diagonal (h : Tree F) {p z : Port V} (hp : edge p ∈ F) (he : edge p = edge z)
    (ψ : V → ℤ) : flux F p z * diff ψ p = diff ψ z := by
  have h0 := flux_self h hp
  unfold flux at *
  rcases Sym2.eq_iff.mp he with h'|h'
  · rw [← Prod.ext h'.1 h'.2,h0,one_mul]
  · have h₁ : diff ψ z = -diff ψ p := by rw [diff,diff,← h'.1,← h'.2,neg_sub]
    have h₂ : diff (cut F p) z = -diff (cut F p) p := by
      rw [diff, diff,← h'.1,← h'.2,neg_sub]
    rw [h₁,h₂,h0,neg_mul,one_mul]

lemma Completes.flux_ij (h : Completes F P) (i j : Fin k) :
    flux (extend F P) (P i) (P j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j; rw [if_pos rfl]; exact flux_self h.tree (probe_mem _ _ _)
  · rw [if_neg hij]
    exact flux_other (probe_mem F P j) (fun he => hij (h.inj he.symm))

lemma Completes.probe_not (h : Completes F P) (i : Fin k) : edge (P i) ∉ F :=
  fun he => disjoint_left.mp h.disj he (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

lemma Completes.recover (h : Completes F P) (ψ : V → ℤ) (z : Port V) :
    (∑ e ∈ F, flux (extend F P) (orient e) z * diff ψ (orient e)) +
      (∑ i, flux (extend F P) (P i) z * diff ψ (P i)) = diff ψ z := by
  let T := extend F P
  let φ := fun v => ψ v - (∑ e ∈ F, cut T (orient e) v * diff ψ (orient e)) -
      (∑ i, cut T (P i) v * diff ψ (P i))
  have step (p : Port V) (hp : edge p ∈ T) :
      (∑ e ∈ F, flux T (orient e) p * diff ψ (orient e)) +
      (∑ i, flux T (P i) p * diff ψ (P i)) = diff ψ p := by
    rcases mem_extend.mp hp with ha|⟨j,hj⟩
    · rw [sum_eq_single_of_mem (edge p) ha, sum_eq_zero (s := univ),add_zero]
      · exact flux_diagonal h.tree (by rwa [edge_orient]) (edge_orient _) ψ
      · intro i _
        rw [flux_other hp (fun he => h.probe_not i (he ▸ ha)),zero_mul]
      · intro e _ he
        rw [flux_other hp (by rw [edge_orient]; exact Ne.symm he),zero_mul]
    · rw [sum_eq_zero (s := F),zero_add,sum_eq_single j]
      · exact flux_diagonal h.tree (probe_mem _ _ _) hj ψ
      · intro i _ hi
        rw [flux_other hp (fun hh => hi (h.inj (hh.symm.trans hj.symm))),zero_mul]
      · simp
      · intro e he
        rw [flux_other hp (by rw [edge_orient]; intro h'; exact h.probe_not j ((hj.trans h').symm ▸ he)),zero_mul]
  have hconst : φ z.1 = φ z.2 := by
    refine walk_const φ ?_ (conn_of_one h.2 _ _)
    intro u v he
    have ht := step (u,v) he
    simp only [φ,diff]
    simp only [flux,diff,sub_mul,sum_sub_distrib] at ht
    linarith only [ht]
  simp only [φ,diff] at hconst
  simp only [flux,diff,sub_mul,sum_sub_distrib]
  unfold T at hconst
  linarith only [hconst]

lemma Completes.recover_probe (h : Completes F P) (ψ : V → ℤ)
    (hψ : ∀ e ∈ F, diff ψ (orient e) = 0) (z : Port V) :
    ∑ i, flux (extend F P) (P i) z * diff ψ (P i) = diff ψ z := by
  have H := h.recover ψ z
  rw [sum_eq_zero (s := F) (fun e he => by rw [hψ e he,mul_zero]),zero_add] at H
  exact H

def response (F : Edges V) (P Z : Ports V k) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => flux (extend F P) (P i) (Z j)
def vol (F : Edges V) (P Z : Ports V k) : ℤ :=
  if Completes F P then (response F P Z).det else 0

variable {Z : Ports V k}
lemma response_cycle (hp : Completes F P) (hz : Completes F Z) :
    response F P Z * response F Z P = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hf : ∀ e ∈ F, diff (cut (extend F P) (P i)) (orient e) = 0 := by
    intro e he
    exact flux_other (by rw [edge_orient]; exact base_sub F P he)
      (by rw [edge_orient]; exact ne_of_mem_of_not_mem he (hp.probe_not i))
  have h := hz.recover_probe _ hf (P j)
  rw [← hp.flux_ij]
  simp only [response,Matrix.of_apply]
  exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans h

lemma det_bad (hp : Completes F P) (hn : ¬ Completes F Z) : (response F P Z).det = 0 := by
  have hn' : ¬ ∀ a b, connectivityEvent a b (extend F Z) := by
    intro h
    have hnV : 0 < Nat.card V := by rw [← hp.1]; omega
    let : Nonempty V := Nat.card_pos_iff.mp hnV |>.1
    exact hn ⟨hp.1,one_of_conn h⟩
  push Not at hn'
  obtain ⟨a,b,hab⟩ := hn'
  let ψ := side (extend F Z) a
  have hψ (p : Port V) (h : edge p ∈ extend F Z) : diff ψ p = 0 :=
    sub_eq_zero.mpr (side_const (mem_conn h) a)
  have hz : ∀ e ∈ F, diff ψ (orient e) = 0 := by
    intro e he
    exact hψ _ (by rw [edge_orient]; exact base_sub _ _ he)
  let v := fun i => diff ψ (P i)
  have hv : (response F P Z).transpose.mulVec v = 0 := by
    ext j
    change (∑ i, flux (extend F P) (P i) (Z j) * diff ψ (P i)) = 0
    exact (hp.recover_probe ψ hz _).trans (hψ _ (probe_mem _ _ _))
  have hn0 : ∃ i, v i ≠ 0 := by
    by_contra! h
    have he := hp.recover_probe ψ hz (a,b)
    change (∑ i, flux (extend F P) (P i) (a,b) * v i) = ψ a - ψ b at he
    have ha : connectivityEvent a a (extend F Z) := SimpleGraph.Reachable.rfl
    simp [h,ψ,side,ha,hab] at he
  obtain ⟨i,hi⟩ := hn0
  rw [← Matrix.det_transpose]
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hv
    (mem_nonZeroDivisors_of_ne_zero hi)

lemma vol_square (F : Edges V) (P Z : Ports V k) :
    vol F P Z ^ 2 = if Completes F P ∧ Completes F Z then 1 else 0 := by
  unfold vol
  by_cases hp : Completes F P
  · by_cases hz : Completes F Z
    · have h := congrArg Matrix.det (response_cycle hp hz)
      rw [Matrix.det_mul, Matrix.det_one] at h
      have hh : (response F P Z).det ∣ 1 := ⟨_,h.symm⟩
      have hd := Int.isUnit_iff.mp (isUnit_of_dvd_one hh)
      rcases hd with e|e <;> simp [hp,hz,e]
    · simp [hp,hz,det_bad hp hz]
  · simp [hp]

lemma vol_comm (F : Edges V) (P Z : Ports V k) : vol F P Z = vol F Z P := by
  have h₁ := vol_square F P Z
  have h₂ := vol_square F Z P
  by_cases h : Completes F P ∧ Completes F Z
  · have he := congrArg Matrix.det (response_cycle h.1 h.2)
    rw [Matrix.det_mul,Matrix.det_one] at he
    rw [if_pos h] at h₁
    have hh : vol F P Z * vol F Z P = 1 := by simp [vol,h.1,h.2,he]
    nlinarith only [h₁,hh,show vol F Z P ^ 2 = 1 by rw [h₂,if_pos ⟨h.2,h.1⟩]]
  · rw [if_neg h] at h₁
    rw [if_neg (fun hx => h ⟨hx.2,hx.1⟩)] at h₂
    exact (sq_eq_zero_iff.mp h₁).trans (sq_eq_zero_iff.mp h₂).symm

end RC.Switch
