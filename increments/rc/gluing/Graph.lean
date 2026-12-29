import Original
import Dual

noncomputable section
open Finset Real
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC

variable {V : Type*} [Fintype V]
abbrev Cfg (V : Type*) := Finset (Sym2 V)
abbrev Test (V : Type*) := Cfg V → Prop

def keep (G : SimpleGraph V) (P : Test V) : Finset (Cfg V) := G.edgeFinset.powerset.filter P

def inc (x : Cfg V) : Sym2 V → ℝ := ∑ e ∈ x, Pi.single e (1 : ℝ)

omit [Fintype V] in
lemma inc_eq (x : Cfg V) (e : Sym2 V) : inc x e = if e ∈ x then 1 else 0 := by
  simp [inc, Finset.sum_apply, Pi.single_apply]

def pair (G : SimpleGraph V) (P Q : Test V) :
    Family (↥(keep G P) × ↥(keep G Q)) (Sym2 V) where
  useEdge := fun x => inc x.1.val + inc x.2.val
  gain := fun x => -((componentCount x.1.val : ℝ) + componentCount x.2.val)

def edgePrice (z : Sym2 V → ℝ) : (Sym2 V → ℝ) →ₗ[ℝ] ℝ :=
  ∑ e, log (z e) • LinearMap.proj e

lemma price_basis (z : Sym2 V → ℝ) (e : Sym2 V) :
    edgePrice z (Pi.single e 1) = log (z e) := by
  simp [edgePrice, LinearMap.sum_apply, Pi.single_apply]

lemma one_weight (G : SimpleGraph V) (P : Test V) (f : (Sym2 V → ℝ) →ₗ[ℝ] ℝ)
    (b : ℝ) (z : Sym2 V → ℝ)
    (hz : ∀ e ∈ G.edgeSet, exp (f (Pi.single e 1)) = z e) (x : ↥(keep G P)) :
    exp (f (inc x.val) - b * componentCount x.val) = weight (exp (-b)) z x.val := by
  have hx := mem_powerset.mp (mem_filter.mp x.property).1
  have he : exp (f (inc x.val)) = ∏ e ∈ x.val, z e := by
    rw [inc, map_sum, Real.exp_sum]
    exact prod_congr rfl (fun e he => hz e (SimpleGraph.mem_edgeFinset.mp (hx he)))
  rw [sub_eq_add_neg, Real.exp_add, he, weight, ← Real.exp_nat_mul, mul_comm]
  congr 2
  ring

lemma pair_mass (G : SimpleGraph V) (P Q : Test V) (f : (Sym2 V → ℝ) →ₗ[ℝ] ℝ)
    (b : ℝ) (z : Sym2 V → ℝ)
    (hz : ∀ e ∈ G.edgeSet, exp (f (Pi.single e 1)) = z e) :
    mass ((pair G P Q).energy f b) =
      partitionSum G (exp (-b)) z P * partitionSum G (exp (-b)) z Q := by
  change mass _ = (∑ i ∈ keep G P, weight (exp (-b)) z i) *
    ∑ j ∈ keep G Q, weight (exp (-b)) z j
  rw [← sum_attach, ← sum_attach (keep G Q), sum_mul, mass, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← one_weight G P f b z hz i, ← one_weight G Q f b z hz j, ← Real.exp_add]
  simp only [Family.energy, pair, map_add]
  congr 1
  ring

def only (P Q : Test V) : Test V := fun x => P x ∧ ¬ Q x
def both (P Q : Test V) : Test V := fun x => P x ∧ Q x
def neither (P Q : Test V) : Test V := fun x => ¬ P x ∧ ¬ Q x

def exchange (G : SimpleGraph V) (P Q : Test V) :=
  (pair G (only P Q) (only Q P)).Transfer (pair G (both P Q) (neither P Q))

theorem parameter_free (G : SimpleGraph V) (P Q : Test V) :
    exchange G P Q ↔ ∀ q : ℝ, 0 < q → q < 1 →
      ∀ z : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, 0 < z e) →
        partitionSum G q z (only P Q) * partitionSum G q z (only Q P) ≤
        partitionSum G q z (both P Q) * partitionSum G q z (neither P Q) := by
  rw [exchange, Family.dual]
  constructor
  · intro H q hq hq' z hz
    have hs := H (edgePrice z) (-log q) (neg_pos.mpr (Real.log_neg hq hq'))
    have he : ∀ e ∈ G.edgeSet, exp (edgePrice z (Pi.single e 1)) = z e := by
      intro e h; rw [price_basis, exp_log (hz e h)]
    rwa [pair_mass _ _ _ _ _ _ he, pair_mass _ _ _ _ _ _ he, neg_neg, exp_log hq] at hs
  · intro H f b hb
    let z := fun e => exp (f (Pi.single e 1))
    have he : ∀ e ∈ G.edgeSet, exp (f (Pi.single e 1)) = z e := fun _ _ => rfl
    rw [pair_mass _ _ _ _ _ _ he, pair_mass _ _ _ _ _ _ he]
    exact H _ (exp_pos _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb)) z (fun _ _ => exp_pos _)

lemma split_sum (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ) (P Q : Test V) :
    partitionSum G q z P =
      partitionSum G q z (both P Q) + partitionSum G q z (only P Q) := by
  unfold partitionSum both only
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : P x <;> by_cases hy : Q x <;> simp [hx,hy]

lemma four_cells (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ) (P Q : Test V) :
    partitionSum G q z P * partitionSum G q z Q ≤
      partitionSum G q z (both P Q) * partitionSum G q z (fun _ => True) ↔
    partitionSum G q z (only P Q) * partitionSum G q z (only Q P) ≤
      partitionSum G q z (both P Q) * partitionSum G q z (neither P Q) := by
  let Z := partitionSum G q z
  have hc : Z (both Q P) = Z (both P Q) := congrArg Z (by ext; exact and_comm)
  have ht : Z (fun _ => True) = Z P + Z (only Q P) + Z (neither P Q) := by
    have h := split_sum G q z (fun _ => True) P
    have h' := split_sum G q z (fun x => ¬ P x) Q
    have he : both (fun x => ¬ P x) Q = only Q P := by ext; exact and_comm
    rw [he] at h'
    have he₁ : both (fun _ => True) P = P := by ext; exact ⟨fun h => h.2, fun h => ⟨trivial,h⟩⟩
    have he₂ : only (fun _ => True) P = (fun x => ¬ P x) := by ext; exact ⟨fun h => h.2, fun h => ⟨trivial,h⟩⟩
    rw [he₁,he₂,h',← add_assoc] at h
    exact h
  change Z P * Z Q ≤ Z (both P Q) * Z (fun _ => True) ↔ _
  rw [ht]
  have hp : Z P = Z (both P Q) + Z (only P Q) := split_sum G q z P Q
  have hq : Z Q = Z (both P Q) + Z (only Q P) := (split_sum G q z Q P).trans (congrArg (· + Z (only Q P)) hc)
  rw [hp,hq]
  change _ ↔ Z (only P Q) * Z (only Q P) ≤ Z (both P Q) * Z (neither P Q)
  constructor <;> intro h <;> linarith only [h]

theorem graph_iff (G : SimpleGraph V) (a b c d : V) :
    exchange G (connectivityEvent a b) (connectivityEvent c d) ↔
    ∀ q : ℝ, 0 < q → q < 1 → ∀ z, (∀ e ∈ G.edgeSet, 0 < z e) →
      CorrelationInequality G q z a b c d := by
  rw [parameter_free]
  simp only [← four_cells]
  rfl

def GraphTransfer : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (a b c d : V),
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    exchange G (connectivityEvent a b) (connectivityEvent c d)

universe u
theorem original_iff : Target.{u} ↔ GraphTransfer.{u} := by
  constructor
  · intro H V _ G a b c d ab ac ad bc bd cd
    exact (graph_iff G a b c d).mpr fun q hq hq' z hz => H V G q z hq hq' hz a b c d ab ac ad bc bd cd
  · intro H V _ G q z hq hq' hz a b c d ab ac ad bc bd cd
    exact (graph_iff G a b c d).mp (H V G a b c d ab ac ad bc bd cd) q hq hq' z hz

end RC
