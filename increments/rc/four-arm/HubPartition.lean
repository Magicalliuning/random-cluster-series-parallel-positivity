import HubLaws
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
Represent a configuration by the partition induced on its four marks.
No enumeration of internal vertices or edges is needed.
-/
noncomputable section
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

abbrev Quad (V : Type*) := Fin 4 → V
abbrev Labels := Quad ℕ

def repr4 : ℕ → Labels
  | 0 => ![0,0,0,0]
  | 1 => ![0,0,0,1]
  | 2 => ![0,0,1,0]
  | 3 => ![0,0,1,1]
  | 4 => ![0,0,1,2]
  | 5 => ![0,1,0,0]
  | 6 => ![0,1,0,1]
  | 7 => ![0,1,0,2]
  | 8 => ![0,1,1,0]
  | 9 => ![0,1,1,1]
  | 10 => ![0,1,1,2]
  | 11 => ![0,1,2,0]
  | 12 => ![0,1,2,1]
  | 13 => ![0,1,2,2]
  | _ => ![0,1,2,3]

def code {S : Type*} [DecidableEq S] (x : Quad S) : ℕ :=
  if x 0 = x 1 then
    if x 0 = x 2 then if x 0 = x 3 then 0 else 1
    else if x 0 = x 3 then 2 else if x 2 = x 3 then 3 else 4
  else if x 0 = x 2 then
    if x 0 = x 3 then 5 else if x 1 = x 3 then 6 else 7
  else if x 0 = x 3 then
    if x 1 = x 2 then 8 else 11
  else if x 1 = x 2 then
    if x 1 = x 3 then 9 else 10
  else if x 1 = x 3 then 12 else if x 2 = x 3 then 13 else 14

lemma code_lt {S : Type*} [DecidableEq S] (x : Quad S) : code x < 15 := by
  unfold code
  split_ifs <;> decide

set_option maxHeartbeats 1200000 in
lemma six_eq {S : Type*} [DecidableEq S] (x : Quad S) :
    let y := repr4 (code x)
    (x 0 = x 1 ↔ y 0 = y 1) ∧ (x 0 = x 2 ↔ y 0 = y 2) ∧
    (x 0 = x 3 ↔ y 0 = y 3) ∧ (x 1 = x 2 ↔ y 1 = y 2) ∧
    (x 1 = x 3 ↔ y 1 = y 3) ∧ (x 2 = x 3 ↔ y 2 = y 3) := by
  dsimp only [code]
  split_ifs <;> simp [repr4] <;> grind

lemma repr_eq {S : Type*} [DecidableEq S] (x : Quad S) (i j : Fin 4) :
    x i = x j ↔ repr4 (code x) i = repr4 (code x) j := by
  obtain ⟨a,b,c,d,e,f⟩ := six_eq x
  fin_cases i <;> fin_cases j <;>
    first | exact Iff.rfl | exact a | exact b | exact c | exact d | exact e | exact f |
      exact iff_of_true rfl rfl | exact eq_comm.trans (Iff.trans a eq_comm) |
      exact eq_comm.trans (Iff.trans b eq_comm) | exact eq_comm.trans (Iff.trans c eq_comm) |
      exact eq_comm.trans (Iff.trans d eq_comm) | exact eq_comm.trans (Iff.trans e eq_comm) |
      exact eq_comm.trans (Iff.trans f eq_comm)

lemma code_ext {S T : Type*} [DecidableEq S] [DecidableEq T] {x : Quad S} {y : Quad T}
    (h : ∀ i j, x i = x j ↔ y i = y j) : code x = code y := by
  simp only [code,h]

variable {V : Type*}

def partition (a : Quad V) (A : Ed V) : ℕ :=
  code ((spanningGraph A).connectedComponentMk ∘ a)

lemma partition_lt (a : Quad V) (A : Ed V) : partition a A < 15 := code_lt _

lemma links (a : Quad V) (A : Ed V) (i j : Fin 4) :
    CE (a i) (a j) A ↔ repr4 (partition a A) i = repr4 (partition a A) j :=
  Iff.trans SimpleGraph.ConnectedComponent.eq.symm
    (repr_eq ((spanningGraph A).connectedComponentMk ∘ a) i j)

lemma regroup (a : Quad V) (A : Ed V) (g : Quad (Fin 4)) :
    partition (a ∘ g) A = code (repr4 (partition a A) ∘ g) := by
  apply code_ext
  intro i j
  exact repr_eq ((spanningGraph A).connectedComponentMk ∘ a) (g i) (g j)

def sym : List (Quad (Fin 4)) :=
  [![0,1,2,3],
   ![0,1,3,2],
   ![1,0,2,3],
   ![1,0,3,2],
   ![2,3,0,1],
   ![2,3,1,0],
   ![3,2,0,1],
   ![3,2,1,0]]

def safe (i : ℕ) := if i < 15 then i else 0

set_option maxHeartbeats 1200000 in
lemma orientation (p : List ℕ) (hp : p ∈ perms) :
    ∃ g ∈ sym, ∀ i : ℕ, i < 15 → ∀ j, i = safe (turn p j) ↔
      code (repr4 i ∘ g) = safe j := by
  have h : ∀ p ∈ perms, ∃ g ∈ sym, p.length = 15 ∧
      ∀ i ∈ List.range 15, ∀ j ∈ List.range 16,
        i = safe (turn p j) ↔ code (repr4 i ∘ g) = safe j := by
    decide +kernel
  obtain ⟨g,hg,hl,h⟩ := h p hp
  refine ⟨g,hg,fun i hi j => ?_⟩
  by_cases hj : j < 16
  · exact h i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)
  have ht : turn p j = turn p 15 := by
    unfold turn
    rw [List.getElem?_eq_none (by omega : p.length ≤ j),List.getElem?_eq_none hl.le]
  rw [ht,show safe j = safe 15 by unfold safe;split_ifs <;> omega]
  exact h i (List.mem_range.mpr hi) 15 (List.mem_range.mpr (by omega))

variable [Finite V]

def masses (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) (i : ℕ) : ℝ :=
  ∑ A ∈ E.powerset, if partition a A = safe i then OMA.S_random_cluster_connectivity_positive_correlation.weight q z A else 0

lemma masses_rotate (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) (p : List ℕ)
    (hp : p ∈ perms) : ∃ g ∈ sym, permute p (masses E z q a) = masses E z q (a ∘ g) := by
  obtain ⟨g,hg,h⟩ := orientation p hp
  refine ⟨g,hg,?_⟩
  funext i
  refine sum_congr rfl fun A _ => ?_
  rw [regroup]
  exact if_congr (h _ (partition_lt a A) i) rfl rfl

lemma masses_nn (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hz : ∀ e ∈ E, 0 ≤ z e) (a : Quad V) (i : ℕ) : 0 ≤ masses E z q a i := by
  refine sum_nonneg fun A ha => ?_
  split
  · exact mul_nonneg (pow_nonneg hq.le _) (prod_nonneg fun e he => hz _ (mem_powerset.mp ha he))
  · exact le_rfl

lemma sep_positive (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hz : ∀ e ∈ E, 0 ≤ z e) (a : Quad V) (ha : Function.Injective a) :
    0 < masses E z q a 14 := by
  have he : partition a ∅ = 14 := by
    have h : partition a ∅ = code (id : Quad (Fin 4)) := by
      apply code_ext
      intro i j
      change (spanningGraph ∅).connectedComponentMk (a i) =
        (spanningGraph ∅).connectedComponentMk (a j) ↔ i = j
      rw [SimpleGraph.ConnectedComponent.eq]
      exact ⟨fun t => ha (walk_const id (by simp) t),fun hij => hij ▸ SimpleGraph.Reachable.rfl⟩
    rw [h];rfl
  apply sum_pos'
  · intro A hA
    split
    · exact mul_nonneg (pow_nonneg hq.le _) (prod_nonneg fun e hi => hz _ (mem_powerset.mp hA hi))
    · exact le_rfl
  · refine ⟨∅,mem_powerset.mpr (empty_subset _),?_⟩
    rw [if_pos (show partition a ∅ = safe 14 from he)]
    exact mul_pos (pow_pos hq _) (by simp)

end RC.Hub
