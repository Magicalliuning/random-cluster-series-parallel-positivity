import Original
import HubBox
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
A joint stationary criterion on the original graph. Write p_none=q, and
p_e=z_e/(1+z_e). The extra powers in the compact polynomial are strictly
positive for physical parameters. The same graph and tests are used on
both sides. Inspired by the one-variable damping in @TheBeems's R4.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming connectivityEvent → CE, componentCount → CC
namespace RC.Box

abbrev Configuration (V : Type*) := Finset (Sym2 V)
abbrev Pair (V : Type*) := Configuration V × Configuration V
abbrev Index (V : Type*) := Option (Sym2 V)

variable {V : Type*} [Fintype V]

def states (G : SimpleGraph V) : Finset (Pair V) :=
  G.edgeFinset.powerset ×ˢ G.edgeFinset.powerset

def leftExp (r : Pair V) : Index V → ℕ
  | none => CC r.1 + CC r.2 + 1
  | some e => (if e ∈ r.1 then 1 else 0) + (if e ∈ r.2 then 1 else 0) + 1

def rightExp (r : Pair V) : Index V → ℕ
  | none => 1
  | some e => (if e ∈ r.1 then 0 else 1) + (if e ∈ r.2 then 0 else 1) + 1

def sign (a b c d : V) (r : Pair V) : ℝ :=
  (if CE a b r.1 ∧ CE c d r.1 then 1 else 0) -
  (if CE a b r.1 ∧ CE c d r.2 then 1 else 0)

def activities (p : Index V → ℝ) (e : Sym2 V) : ℝ :=
  p (some e) / (1 - p (some e))

def encode (q : ℝ) (z : Sym2 V → ℝ) : Index V → ℝ
  | none => q
  | some e => if 0 < z e then z e / (1 + z e) else 1/2

def multiplier (p : Index V → ℝ) :=
  p none * (1-p none) * ∏ e : Sym2 V, p (some e) * (1-p (some e))^3

def residual (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ) (a b c d : V) :=
  partitionSum G q z (fun A => CE a b A ∧ CE c d A) * partitionSum G q z (fun _ => True)
    - partitionSum G q z (CE a b) * partitionSum G q z (CE c d)

def Critical (G : SimpleGraph V) (a b c d : V) (p : Index V → ℝ) :=
  Inside p ∧ ∀ v : Index V → ℝ,
    gradient (states G) leftExp rightExp (sign a b c d) p v = 0 ∧
      0 ≤ curvature (states G) leftExp rightExp (sign a b c d) p v

omit [Fintype V] in
lemma encode_inside {q : ℝ} (hq : 0 < q) (hq' : q < 1) (z : Sym2 V → ℝ) :
    Inside (encode q z) := by
  intro i
  cases i with
  | none => exact ⟨hq,hq'⟩
  | some e =>
    by_cases hz : 0 < z e
    · simp only [encode,if_pos hz]
      exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
    simp only [encode,if_neg hz]
    norm_num

omit [Fintype V] in
lemma recover {z : Sym2 V → ℝ} {e : Sym2 V} (q : ℝ) (hz : 0 < z e) :
    activities (encode q z) e = z e := by
  simp only [activities,encode,if_pos hz]
  have ht : 0 < 1+z e := by positivity
  have h : 1-z e/(1+z e) = 1/(1+z e) := by field_simp; ring
  rw [h]
  field_simp

omit [Fintype V] in
lemma activities_pos {p : Index V → ℝ} (hp : Inside p) (e : Sym2 V) :
    0 < activities p e :=
  div_pos (hp (some e)).1 (sub_pos.mpr (hp (some e)).2)

lemma multiplier_pos {p : Index V → ℝ} (hp : Inside p) : 0 < multiplier p := by
  refine mul_pos (mul_pos (hp none).1 (sub_pos.mpr (hp none).2)) ?_
  exact prod_pos fun i _ => mul_pos (hp (some i)).1 (pow_pos (sub_pos.mpr (hp (some i)).2) _)

lemma term_activity (r : Pair V) {p : Index V → ℝ} (hp : Inside p)
    (z : Sym2 V → ℝ) (ha : ∀ e ∈ r.1, activities p e = z e)
    (hb : ∀ e ∈ r.2, activities p e = z e) :
    term univ (leftExp r) (rightExp r) p =
      multiplier p * weight (p none) z r.1 * weight (p none) z r.2 := by
  have hs (e : Sym2 V) :
      p (some e) ^ leftExp r (some e) * (1-p (some e)) ^ rightExp r (some e) =
        p (some e) * (1-p (some e))^3 *
          (if e ∈ r.1 then z e else 1) * (if e ∈ r.2 then z e else 1) := by
    have hne := (sub_pos.mpr (hp (some e)).2).ne'
    by_cases he : e ∈ r.1
    · rw [← ha e he]
      by_cases he' : e ∈ r.2 <;> simp [he,he',leftExp,rightExp,activities] <;>
        field_simp
    by_cases he' : e ∈ r.2
    · rw [← hb e he']
      simp [he,he',leftExp,rightExp,activities]
      field_simp
    simp [he,he',leftExp,rightExp]
  rw [term,Fintype.prod_option]
  simp_rw [hs]
  simp only [prod_mul_distrib,prod_ite_mem_eq,leftExp,rightExp,pow_add,pow_one,multiplier,weight]
  ring

lemma sign_sum (G : SimpleGraph V) (a b c d : V) (q : ℝ) (z : Sym2 V → ℝ) :
    ∑ r ∈ states G, sign a b c d r * weight q z r.1 * weight q z r.2 =
      residual G q z a b c d := by
  rw [states,sum_product,residual]
  simp only [partitionSum,sum_filter,sum_mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
  by_cases hx : CE a b A <;> by_cases hy : CE c d A <;>
    by_cases hy' : CE c d B <;> simp [sign,hx,hy,hy']

lemma exact_value (G : SimpleGraph V) (a b c d : V) {p : Index V → ℝ} (hp : Inside p)
    (z : Sym2 V → ℝ) (hz : ∀ e ∈ G.edgeSet, activities p e = z e) :
    total (states G) leftExp rightExp (sign a b c d) p =
      multiplier p * residual G (p none) z a b c d := by
  rw [total,← sign_sum,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨ha,hb⟩ := mem_product.mp hr
  rw [term_activity r hp z (fun e he => hz e (SimpleGraph.mem_edgeFinset.mp (mem_powerset.mp ha he)))
    (fun e he => hz e (SimpleGraph.mem_edgeFinset.mp (mem_powerset.mp hb he)))]
  ring

theorem critical_witness (G : SimpleGraph V) (a b c d : V) (q : ℝ)
    (z : Sym2 V → ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (h : ¬ CorrelationInequality G q z a b c d) :
    ∃ p, Critical G a b c d p ∧
      ¬ CorrelationInequality G (p none) (activities p) a b c d := by
  have hp := encode_inside hq hq' z
  have hn : total (states G) leftExp rightExp (sign a b c d) (encode q z) < 0 := by
    rw [exact_value _ _ _ _ _ hp z (fun e he => recover q (hz e he))]
    exact mul_neg_of_pos_of_neg (multiplier_pos hp) (sub_neg.mpr (lt_of_not_ge h))
  have hpos : ∀ r ∈ states G, ∀ i, 0 < leftExp r i ∧ 0 < rightExp r i := by
    intro r _ i
    cases i <;> simp [leftExp,rightExp]
  obtain ⟨p,hi,hle,hcrit⟩ := stationary (states G) leftExp rightExp _ hpos hp hn
  have hneg := hle.trans_lt hn
  rw [exact_value _ _ _ _ _ hi (activities p) (fun _ _ => rfl)] at hneg
  exact ⟨p,⟨hi,hcrit⟩,fun hc => hneg.not_ge
    (mul_nonneg (multiplier_pos hi).le (sub_nonneg.mpr hc))⟩

theorem fixed_graph_iff (G : SimpleGraph V) (a b c d : V) :
    (∀ q : ℝ, ∀ z : Sym2 V → ℝ, 0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      CorrelationInequality G q z a b c d) ↔
    ∀ p, Critical G a b c d p →
      CorrelationInequality G (p none) (activities p) a b c d := by
  constructor
  · intro hall p hp
    exact hall _ _ (hp.1 none).1 (hp.1 none).2 (fun e _ => activities_pos hp.1 e)
  intro ht q z hq hq' hz
  by_contra hn
  obtain ⟨p,hp,hbad⟩ := critical_witness G a b c d q z hq hq' hz hn
  exact hbad (ht p hp)

end RC.Box
