import MirrorGraph
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Mirror

structure Law where
  Z : ℝ
  P : ℝ
  S : ℝ
  L : ℝ
  J : ℝ

def Law.cov (u : Law) : ℝ := u.L * u.Z - u.P * u.S
def Law.transfer (u : Law) (q : ℝ) : ℝ := u.J * u.Z - (1-q)*u.cov

def Law.double (u : Law) (q t : ℝ) : Law where
  Z := (1+t)^2*(u.Z*u.Z) - t^2*(1-q)*(u.S*u.S)
  P := (1+t)^2*(u.P*u.Z) + t^2*(u.J*u.S) - t^2*(1-q)*(u.L*u.S)
  S := (1+t)^2*(u.Z*u.P) + t^2*(u.S*u.J) - t^2*(1-q)*(u.S*u.L)
  L := (1+t)^2*(u.P*u.P) + t^2*(u.J*u.L) + t^2*(u.L*u.J) - t^2*(1-q)*(u.L*u.L)
  J := t^2*(u.J*u.J)

lemma transfer_double (u : Law) (q t : ℝ) :
    (u.double q t).transfer q = (1+t)^2 * t^2 * (u.transfer q)^2 := by
  unfold Law.transfer Law.cov Law.double
  dsimp only
  ring

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (z : Sym2 V → ℝ) (q : ℝ)
  (a b c d : V)

def law : Law where
  Z := ∑ A ∈ G.edgeFinset.powerset, weight q z A
  P := ∑ A ∈ G.edgeFinset.powerset, weight q z A * hit a b A
  S := ∑ A ∈ G.edgeFinset.powerset, weight q z A * hit c d A
  L := ∑ A ∈ G.edgeFinset.powerset, weight q z A * (hit a b A * hit c d A)
  J := ∑ A ∈ G.edgeFinset.powerset, weight q z A * jump a b c d A

lemma cov_iff : CorrelationInequality G q z a b c d ↔ 0 ≤ (law G z q a b c d).cov := by
  have marg (u v : V) :
      partitionSum G q z (connectivityEvent u v) =
        ∑ A ∈ G.edgeFinset.powerset, weight q z A * hit u v A := by
    unfold partitionSum
    rw [sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases h : connectivityEvent u v A <;> simp [hit,h]
  have joint :
      partitionSum G q z (fun A => connectivityEvent a b A ∧ connectivityEvent c d A) =
        ∑ A ∈ G.edgeFinset.powerset, weight q z A * (hit a b A * hit c d A) := by
    unfold partitionSum
    rw [sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases h : connectivityEvent a b A <;> by_cases k : connectivityEvent c d A <;> simp [hit,h,k]
  rw [CorrelationInequality,marg,marg,joint,Law.cov,sub_nonneg]
  simp [law,partitionSum]

lemma law_nonneg (hz : ∀ e ∈ G.edgeSet, 0 < z e) (hq : 0 < q) :
    0 ≤ (law G z q a b c d).Z ∧ 0 ≤ (law G z q a b c d).J := by
  have hw (A : Conf V) (h : A ∈ G.edgeFinset.powerset) : 0 ≤ weight q z A :=
    mul_nonneg (pow_nonneg hq.le _) (prod_nonneg (fun e he =>
      (hz e (SimpleGraph.mem_edgeFinset.mp (mem_powerset.mp h he))).le))
  exact ⟨sum_nonneg hw,sum_nonneg fun A h => mul_nonneg (hw A h) (jump_nn _ _ _ _ _)⟩

omit [Fintype V] in
lemma either_side (a b c d : V) (A : Conf V) :
    hit c d A = 0 ∨ jump a b c d A = 0 := mul_eq_zero.mp (jump_kill _ _ _ _ _)

variable (t : ℝ)
set_option maxHeartbeats 900000 in
theorem mirror_law (hcd : c ≠ d) :
    law (twin G c d) (activities G z q t) q (.inl a) (.inl b) (.inr a) (.inr b) =
      (law G z q a b c d).double q t := by
  have ext {u v : Law} (e₁ : u.Z = v.Z) (e₂ : u.P = v.P) (e₃ : u.S = v.S)
      (e₄ : u.L = v.L) (e₅ : u.J = v.J) : u = v := by
    cases u; cases v; congr
  apply ext
  all_goals
    simp only [law, Law.double]
    rw [sum_join _ _ _ hcd]
    simp only [sum_mul_sum]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun A hA => sum_congr rfl fun B hB => ?_
    have hw := fun m => wt_join G z q t c d m hcd (mem_powerset.mp hA) (mem_powerset.mp hB)
    simp only [hw,hit_l,hit_r,jump_join,slots,active]
    rcases either_side a b c d A with ha|ha <;> rcases either_side a b c d B with hb|hb <;>
      simp only [ha,hb,mul_zero,zero_mul,zero_add,add_zero,sub_zero] <;> ring
end RC.Mirror
