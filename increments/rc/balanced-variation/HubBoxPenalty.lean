import HubBoxGraph
import MirrorLaw

/-!
A signed objective for a specified nonnegative multiple of the crossing
mass. Its value, gradient and Hessian are defined on one graph.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Box
variable {V : Type*} [Fintype V]

def signed (a b c d : V) (s : ℝ) (r : Pair V) :=
  sign a b c d r + s * RC.Mirror.jump a b c d r.1

def allowance (u : RC.Mirror.Law) (s : ℝ) := u.cov + s*(u.J*u.Z)

lemma both_value (G : SimpleGraph V) (a b c d : V) (q : ℝ) (z : Sym2 V → ℝ) :
    residual G q z a b c d = (RC.Mirror.law G z q a b c d).cov := by
  have hh (x y : V) :
      partitionSum G q z (connectivityEvent x y) =
        ∑ A ∈ G.edgeFinset.powerset, weight q z A * RC.Mirror.hit x y A := by
    rw [partitionSum,sum_filter]
    refine sum_congr rfl fun A _ => ?_
    by_cases h : connectivityEvent x y A <;> simp [RC.Mirror.hit,h]
  have hj :
      partitionSum G q z (fun A => connectivityEvent a b A ∧ connectivityEvent c d A) =
        ∑ A ∈ G.edgeFinset.powerset, weight q z A * (RC.Mirror.hit a b A * RC.Mirror.hit c d A) := by
    rw [partitionSum,sum_filter]
    refine sum_congr rfl fun A _ => ?_
    by_cases hx : connectivityEvent a b A <;> by_cases hy : connectivityEvent c d A <;>
      simp [RC.Mirror.hit,hx,hy]
  have hz : partitionSum G q z (fun _ => True) = ∑ A ∈ G.edgeFinset.powerset, weight q z A := by
    simp [partitionSum]
  rw [residual,hj,hz,hh,hh]
  rfl

lemma signed_value (G : SimpleGraph V) (a b c d : V) (q s : ℝ) (z : Sym2 V → ℝ) :
    ∑ r ∈ states G, signed a b c d s r * weight q z r.1 * weight q z r.2 =
      allowance (RC.Mirror.law G z q a b c d) s := by
  simp only [signed,add_mul,sum_add_distrib]
  rw [sign_sum,both_value,allowance]
  congr 1
  simp only [RC.Mirror.law,states,sum_product]
  rw [sum_mul_sum]
  simp only [mul_sum]
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
  ring

lemma signed_exact (G : SimpleGraph V) (a b c d : V) (s : ℝ)
    {p : Index V → ℝ} (hp : Inside p)
    (z : Sym2 V → ℝ) (hz : ∀ e ∈ G.edgeSet, activities p e = z e) :
    total (states G) leftExp rightExp (signed a b c d s) p =
      multiplier p * allowance (RC.Mirror.law G z (p none) a b c d) s := by
  rw [total,← signed_value,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨ha,hb⟩ := mem_product.mp hr
  rw [term_activity r hp z (fun e he => hz e (SimpleGraph.mem_edgeFinset.mp (mem_powerset.mp ha he)))
    (fun e he => hz e (SimpleGraph.mem_edgeFinset.mp (mem_powerset.mp hb he)))]
  ring

lemma transfer_penalty (u : RC.Mirror.Law) {q : ℝ} (hq : q < 1) (s : ℝ) :
    allowance u s < 0 ↔ (1+(1-q)*s)*(u.J*u.Z) < u.transfer q := by
  rw [allowance,RC.Mirror.Law.transfer]
  have hh := sub_pos.mpr hq
  constructor
  · intro h
    linarith only [mul_neg_of_pos_of_neg hh h]
  intro h
  apply neg_of_mul_neg_right _ hh.le
  linarith only [h]

end RC.Box
