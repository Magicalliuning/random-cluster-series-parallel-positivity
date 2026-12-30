import HubPartition
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Fin

/-!
Component-sum-graded disjoint-pair correlation `C_list` for multigraphs
represented as lists of endpoint pairs on `Fin n`, together with:

1. Exact bridge `cov_eq_sum_C_acc` decomposing `2 * (gradedLaw E z q a).cov`
   into nonnegative weight monomials times `∑ k, q ^ k * C_acc ...`.
2. Exact symmetry invariances (`Equiv`, `List.Perm`, edge flip, `D₄` terminal
   symmetries, `A ↔ B` swap).
3. Exact multigraph and low-degree unmarked-vertex reduction identities:
   - self-loop: `C_list ((u, u) :: rest) k = 2 * C_list rest k`
   - parallel pair: `C_list ((u, v) :: (u, v) :: rest) k = C_list ((u, v) :: rest) k + 2 * C_list (contract u v rest) k`
   - unmarked isolated (`deg = 0`), leaf (`deg = 1`), and series (`deg = 2`) vertices
   - disconnected-terminal vanishing (`¬CE a b ∨ ¬CE c d ∨ ¬CE a c → C_list = 0`)
-/

noncomputable section
open Finset
namespace RC.Hub.Seven
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub RC.Hub.Base

/-- The unpinned four-cell table. This is definitionally the `baseLaw`
of the four-arm development. We only need its initial mass modules. -/
def gradedLaw {V : Type*} [Finite V] [DecidableEq V] (E : Ed V)
    (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) :=
  readLaw E z q ∅ (a 0) (a 1) (a 2) (a 3)

theorem graded_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℝ) (z : Sym2 V → ℝ) (a : Quad V) :
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3) ↔
      0 ≤ (gradedLaw G.edgeFinset z q a).cov := by
  have hempty (X : Event V) : μ G.edgeFinset z q ∅ X = partitionSum G q z X := by
    simp only [μ,empty_union,partitionSum,sum_filter,ite_mul,zero_mul,
      OMA.S_random_cluster_connectivity_positive_correlation.weight]
  unfold gradedLaw
  rw [Law.cov_eq,readLaw_X,readLaw_Y,readLaw_Z,sub_nonneg]
  simp only [readLaw,Z,hempty,CorrelationInequality]

section BasicGraph
variable {V : Type*} [DecidableEq V]

lemma spanningGraph_insert_self (A : Ed V) (u : V) :
    spanningGraph (insert s(u, u) A) = spanningGraph A := by
  ext x y
  simp only [spanningGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_insert,
    Sym2.eq_iff]
  constructor
  · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hA, hne⟩
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact ⟨hA, hne⟩
  · rintro ⟨hA, hne⟩
    exact ⟨Or.inr hA, hne⟩

lemma CC_insert_self [Finite V] (A : Ed V) (u : V) : CC (insert s(u, u) A) = CC A := by
  simp only [CC, spanningGraph_insert_self]

lemma CE_insert_self (A : Ed V) (u x y : V) : CE x y (insert s(u, u) A) ↔ CE x y A := by
  simp only [CE, spanningGraph_insert_self]

lemma spanningGraph_equiv {W : Type*} [DecidableEq W] (e : V ≃ W) (A : Ed V) :
    ∀ x y : V, CE x y A ↔ CE (e x) (e y) (A.image (Sym2.map e)) := by
  intro x y
  have h0 := contract_event (∅ : Ed V) A e e.surjective (fun a b => by
    constructor
    · intro hab; have := e.injective hab; subst this; exact SimpleGraph.Reachable.rfl
    · intro h; exact congrArg e (walk_const id (fun _ _ hm => by simp at hm) h)) x y
  simpa only [Finset.empty_union] using h0

lemma CC_equiv {W : Type*} [Finite V] [Finite W] [DecidableEq W] (e : V ≃ W) (A : Ed V) :
    CC (A.image (Sym2.map e)) = CC A :=
  (count_of_quot A (A.image (Sym2.map e)) e e.surjective (spanningGraph_equiv e A)).symm

end BasicGraph

section CAccDef

/-- Signed contribution of an ordered pair `(A, B)` of edge sets to the
four-point covariance `(W A ∧ D B ∨ D A ∧ W B) - (U A ∧ V B ∨ V A ∧ U B)`. -/
def splitSign {n : ℕ} (a b c d : Fin n) (A B : Ed (Fin n)) : ℤ :=
  let ab1 := CE a b A; let cd1 := CE c d A
  let ab2 := CE a b B; let cd2 := CE c d B
  if (ab1 ∧ cd1 ∧ ¬ ab2 ∧ ¬ cd2) ∨ (¬ ab1 ∧ ¬ cd1 ∧ ab2 ∧ cd2) then 1
  else if (ab1 ∧ ¬ cd1 ∧ ¬ ab2 ∧ cd2) ∨ (¬ ab1 ∧ cd1 ∧ ab2 ∧ ¬ cd2) then -1
  else 0

/-- Component-sum-graded disjoint-pair correlation with pre-accumulated edge sets `A, B`. -/
def C_acc {n : ℕ} (a b c d : Fin n) (k : ℕ) :
    List (Fin n × Fin n) → Ed (Fin n) → Ed (Fin n) → ℤ
  | [], A, B => if CC A + CC B = k then splitSign a b c d A B else 0
  | (u, v) :: rest, A, B =>
    C_acc a b c d k rest (insert s(u, v) A) B + C_acc a b c d k rest A (insert s(u, v) B)

/-- Component-sum-graded disjoint-pair correlation for a multigraph edge list `es`. -/
def C_list {n : ℕ} (a b c d : Fin n) (es : List (Fin n × Fin n)) (k : ℕ) : ℤ :=
  C_acc a b c d k es ∅ ∅

lemma splitSign_symm {n : ℕ} (a b c d : Fin n) (A B : Ed (Fin n)) :
    splitSign a b c d A B = splitSign a b c d B A := by
  unfold splitSign
  by_cases h1 : CE a b A <;> by_cases h2 : CE c d A <;>
    by_cases h3 : CE a b B <;> by_cases h4 : CE c d B <;> simp [h1, h2, h3, h4]

lemma splitSign_swap_ab {n : ℕ} (a b c d : Fin n) (A B : Ed (Fin n)) :
    splitSign b a c d A B = splitSign a b c d A B := by
  have hA : CE b a A ↔ CE a b A := ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩
  have hB : CE b a B ↔ CE a b B := ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩
  simp only [splitSign, hA, hB]

lemma splitSign_swap_cd {n : ℕ} (a b c d : Fin n) (A B : Ed (Fin n)) :
    splitSign a b d c A B = splitSign a b c d A B := by
  have hA : CE d c A ↔ CE c d A := ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩
  have hB : CE d c B ↔ CE c d B := ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩
  simp only [splitSign, hA, hB]

lemma splitSign_swap_pairs {n : ℕ} (a b c d : Fin n) (A B : Ed (Fin n)) :
    splitSign c d a b A B = splitSign a b c d A B := by
  unfold splitSign
  by_cases h1 : CE a b A <;> by_cases h2 : CE c d A <;>
    by_cases h3 : CE a b B <;> by_cases h4 : CE c d B <;> simp [h1, h2, h3, h4]

lemma C_acc_symm {n : ℕ} (a b c d : Fin n) (k : ℕ) (es : List (Fin n × Fin n)) (A B : Ed (Fin n)) :
    C_acc a b c d k es A B = C_acc a b c d k es B A := by
  induction es generalizing A B with
  | nil =>
    simp only [C_acc, add_comm (CC A) (CC B), splitSign_symm]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    simp only [C_acc]
    rw [ih (insert s(u, v) A) B, ih A (insert s(u, v) B), add_comm]

lemma C_acc_swap_ab {n : ℕ} (a b c d : Fin n) (k : ℕ) (es : List (Fin n × Fin n)) (A B : Ed (Fin n)) :
    C_acc b a c d k es A B = C_acc a b c d k es A B := by
  induction es generalizing A B with
  | nil => simp only [C_acc, splitSign_swap_ab]
  | cons e rest ih => rcases e with ⟨u, v⟩; simp only [C_acc, ih]

lemma C_acc_swap_cd {n : ℕ} (a b c d : Fin n) (k : ℕ) (es : List (Fin n × Fin n)) (A B : Ed (Fin n)) :
    C_acc a b d c k es A B = C_acc a b c d k es A B := by
  induction es generalizing A B with
  | nil => simp only [C_acc, splitSign_swap_cd]
  | cons e rest ih => rcases e with ⟨u, v⟩; simp only [C_acc, ih]

lemma C_acc_swap_pairs {n : ℕ} (a b c d : Fin n) (k : ℕ) (es : List (Fin n × Fin n)) (A B : Ed (Fin n)) :
    C_acc c d a b k es A B = C_acc a b c d k es A B := by
  induction es generalizing A B with
  | nil => simp only [C_acc, splitSign_swap_pairs]
  | cons e rest ih => rcases e with ⟨u, v⟩; simp only [C_acc, ih]

lemma C_acc_flip {n : ℕ} (a b c d : Fin n) (k : ℕ) (u v : Fin n) (rest : List (Fin n × Fin n))
    (A B : Ed (Fin n)) :
    C_acc a b c d k ((u, v) :: rest) A B = C_acc a b c d k ((v, u) :: rest) A B := by
  simp only [C_acc, Sym2.eq_swap]

lemma C_acc_perm {n : ℕ} (a b c d : Fin n) (k : ℕ) {es₁ es₂ : List (Fin n × Fin n)}
    (hp : es₁.Perm es₂) (A B : Ed (Fin n)) :
    C_acc a b c d k es₁ A B = C_acc a b c d k es₂ A B := by
  induction hp generalizing A B with
  | nil => rfl
  | cons e _ ih =>
    rcases e with ⟨u, v⟩
    simp only [C_acc, ih]
  | swap e₁ e₂ rest =>
    rcases e₁ with ⟨u₁, v₁⟩; rcases e₂ with ⟨u₂, v₂⟩
    simp only [C_acc, Finset.insert_comm]
    ring
  | trans _ _ ih₁ ih₂ => exact (ih₁ A B).trans (ih₂ A B)

lemma C_acc_congr_AB {n : ℕ} (a b c d : Fin n) (k : ℕ) (es : List (Fin n × Fin n))
    {A₁ A₂ B₁ B₂ : Ed (Fin n)}
    (hA : spanningGraph A₁ = spanningGraph A₂)
    (hB : spanningGraph B₁ = spanningGraph B₂) :
    C_acc a b c d k es A₁ B₁ = C_acc a b c d k es A₂ B₂ := by
  induction es generalizing A₁ A₂ B₁ B₂ with
  | nil =>
    have hccA : CC A₁ = CC A₂ :=
      congrArg (fun G : SimpleGraph (Fin n) => Nat.card G.ConnectedComponent) hA
    have hccB : CC B₁ = CC B₂ :=
      congrArg (fun G : SimpleGraph (Fin n) => Nat.card G.ConnectedComponent) hB
    have hceA : ∀ x y, CE x y A₁ ↔ CE x y A₂ := fun x y => by simp only [CE, hA]
    have hceB : ∀ x y, CE x y B₁ ↔ CE x y B₂ := fun x y => by simp only [CE, hB]
    simp only [C_acc, splitSign, hccA, hccB, hceA, hceB]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    have hstep (X₁ X₂ : Ed (Fin n)) (hX : spanningGraph X₁ = spanningGraph X₂) :
        spanningGraph (insert s(u, v) X₁) = spanningGraph (insert s(u, v) X₂) := by
      ext x y
      have hx := congrFun (congrFun (congrArg SimpleGraph.Adj hX) x) y
      simp only [spanningGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_insert] at hx ⊢
      tauto
    simp only [C_acc]
    rw [ih (hstep A₁ A₂ hA) hB, ih hA (hstep B₁ B₂ hB)]

lemma C_acc_insert_self_left {n : ℕ} (a b c d : Fin n) (k : ℕ) (es : List (Fin n × Fin n))
    (u : Fin n) (A B : Ed (Fin n)) :
    C_acc a b c d k es (insert s(u, u) A) B = C_acc a b c d k es A B :=
  C_acc_congr_AB a b c d k es (spanningGraph_insert_self A u) rfl

lemma C_acc_insert_self_right {n : ℕ} (a b c d : Fin n) (k : ℕ) (es : List (Fin n × Fin n))
    (u : Fin n) (A B : Ed (Fin n)) :
    C_acc a b c d k es A (insert s(u, u) B) = C_acc a b c d k es A B :=
  C_acc_congr_AB a b c d k es rfl (spanningGraph_insert_self B u)

lemma C_list_loop {n : ℕ} (a b c d u : Fin n) (rest : List (Fin n × Fin n)) (k : ℕ) :
    C_list a b c d ((u, u) :: rest) k = 2 * C_list a b c d rest k := by
  simp only [C_list, C_acc, C_acc_insert_self_left, C_acc_insert_self_right]
  ring

lemma C_list_cons_symm {n : ℕ} (a b c d u v : Fin n) (rest : List (Fin n × Fin n)) (k : ℕ) :
    C_list a b c d ((u, v) :: rest) k = 2 * C_acc a b c d k rest {s(u, v)} ∅ := by
  change C_acc a b c d k rest {s(u, v)} ∅ + C_acc a b c d k rest ∅ {s(u, v)} =
    2 * C_acc a b c d k rest {s(u, v)} ∅
  rw [C_acc_symm a b c d k rest ∅ {s(u, v)}]
  ring

lemma C_acc_equiv {n m : ℕ} (e : Fin n ≃ Fin m) (a b c d : Fin n) (k : ℕ)
    (es : List (Fin n × Fin n)) (A B : Ed (Fin n)) :
    C_acc (e a) (e b) (e c) (e d) k (es.map (Prod.map e e))
      (A.image (Sym2.map e)) (B.image (Sym2.map e)) =
    C_acc a b c d k es A B := by
  induction es generalizing A B with
  | nil =>
    simp only [List.map_nil, C_acc, CC_equiv, splitSign]
    simp only [← spanningGraph_equiv e]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [List.map_cons, Prod.map_apply, C_acc]
    have hA : insert s(e u, e v) (A.image (Sym2.map e)) = (insert s(u, v) A).image (Sym2.map e) := by
      rw [Finset.image_insert, Sym2.map_mk]
    have hB : insert s(e u, e v) (B.image (Sym2.map e)) = (insert s(u, v) B).image (Sym2.map e) := by
      rw [Finset.image_insert, Sym2.map_mk]
    rw [hA, hB, ih (insert s(u, v) A) B, ih A (insert s(u, v) B)]

lemma C_list_equiv {n m : ℕ} (e : Fin n ≃ Fin m) (a b c d : Fin n) (k : ℕ)
    (es : List (Fin n × Fin n)) :
    C_list (e a) (e b) (e c) (e d) (es.map (Prod.map e e)) k = C_list a b c d es k := by
  simpa only [C_list, Finset.image_empty] using C_acc_equiv e a b c d k es ∅ ∅

/-- General quotient contraction of an edge set `I` present in both `A` and `B`. -/
lemma C_acc_contract {n m : ℕ} (p : Fin n → Fin m) (hp : Function.Surjective p)
    (I : Ed (Fin n)) (hk : ∀ x y, p x = p y ↔ CE x y I)
    (a b c d : Fin n) (k : ℕ) (es : List (Fin n × Fin n)) (A B : Ed (Fin n)) :
    C_acc a b c d k es (I ∪ A) (I ∪ B) =
    C_acc (p a) (p b) (p c) (p d) k (es.map (Prod.map p p))
      (A.image (Sym2.map p)) (B.image (Sym2.map p)) := by
  induction es generalizing A B with
  | nil =>
    have hA : ∀ x y, CE x y (I ∪ A) ↔ CE (p x) (p y) (A.image (Sym2.map p)) :=
      contract_event I A p hp hk
    have hB : ∀ x y, CE x y (I ∪ B) ↔ CE (p x) (p y) (B.image (Sym2.map p)) :=
      contract_event I B p hp hk
    have hcA : CC (I ∪ A) = CC (A.image (Sym2.map p)) := count_of_quot _ _ p hp hA
    have hcB : CC (I ∪ B) = CC (B.image (Sym2.map p)) := count_of_quot _ _ p hp hB
    simp only [List.map_nil, C_acc, splitSign, hcA, hcB, hA, hB]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    simp only [List.map_cons, Prod.map_apply, C_acc]
    have h1 : insert s(u, v) (I ∪ A) = I ∪ insert s(u, v) A := by
      rw [Finset.union_insert]
    have h2 : insert s(u, v) (I ∪ B) = I ∪ insert s(u, v) B := by
      rw [Finset.union_insert]
    have h3 : insert s(p u, p v) (A.image (Sym2.map p)) = (insert s(u, v) A).image (Sym2.map p) := by
      rw [Finset.image_insert, Sym2.map_mk]
    have h4 : insert s(p u, p v) (B.image (Sym2.map p)) = (insert s(u, v) B).image (Sym2.map p) := by
      rw [Finset.image_insert, Sym2.map_mk]
    rw [h1, h2, h3, h4, ih (insert s(u, v) A) B, ih A (insert s(u, v) B)]

/-- Explicit surjective 1-edge contraction map `Fin (n + 1) → Fin n` merging `u ≠ v`. -/
lemma exists_merge_map {n : ℕ} {u v : Fin (n + 1)} (huv : u ≠ v) :
    ∃ p : Fin (n + 1) → Fin n, Function.Surjective p ∧
      ∀ x y, p x = p y ↔ CE x y {s(u, v)} := by
  let e : {x : Fin (n + 1) // x ≠ v} ≃ Fin n :=
    (Equiv.ofBijective (fun i : Fin n => (⟨v.succAbove i, v.succAbove_ne i⟩ : {x // x ≠ v}))
      ⟨fun i j h => v.succAbove_right_injective (congrArg Subtype.val h),
       fun ⟨x, hx⟩ => by
         obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hx
         exact ⟨i, Subtype.ext hi⟩⟩).symm
  let p : Fin (n + 1) → Fin n := fun x => if hx : x = v then e ⟨u, huv⟩ else e ⟨x, hx⟩
  refine ⟨p, ?_, ?_⟩
  · intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := e.surjective y
    exact ⟨x, dif_neg hx⟩
  · intro x y
    have hce : CE x y {s(u, v)} ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
      have h0 := conn_add_edge (∅ : Ed (Fin (n + 1))) x y u v
      change CE x y {s(u, v)} ↔ _ at h0
      rw [h0]
      have hempty (a b : Fin (n + 1)) : CE a b (∅ : Ed (Fin (n + 1))) ↔ a = b := by
        constructor
        · intro h; exact walk_const id (fun _ _ hm => by simp at hm) h
        · rintro rfl; exact SimpleGraph.Reachable.rfl
      simp only [hempty]
    rw [hce]
    unfold p
    split_ifs with hx hy hy
    · subst hx; subst hy; simp
    · constructor
      · intro h; have h1 := congrArg Subtype.val (e.injective h); right; right; exact ⟨hx, h1.symm⟩
      · rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
        · exact absurd (h.symm.trans hx) hy
        · exact absurd h2 hy
        · subst h2; rfl
    · constructor
      · intro h; have h1 := congrArg Subtype.val (e.injective h); right; left; exact ⟨h1, hy⟩
      · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact absurd (h.trans hy) hx
        · subst h1; rfl
        · exact absurd h1 hx
    · constructor
      · intro h; left; exact congrArg Subtype.val (e.injective h)
      · rintro (rfl | ⟨_, h2⟩ | ⟨h1, _⟩)
        · rfl
        · exact absurd h2 hy
        · exact absurd h1 hx

/-- Exact parallel-pair identity: deleting one copy plus twice contracting the pair. -/
lemma C_list_parallel {n : ℕ} {u v : Fin (n + 1)} (_huv : u ≠ v)
    (p : Fin (n + 1) → Fin n) (hp : Function.Surjective p)
    (hk : ∀ x y, p x = p y ↔ CE x y {s(u, v)})
    (a b c d : Fin (n + 1)) (rest : List (Fin (n + 1) × Fin (n + 1))) (k : ℕ) :
    C_list a b c d ((u, v) :: (u, v) :: rest) k =
      C_list a b c d ((u, v) :: rest) k +
      2 * C_list (p a) (p b) (p c) (p d) (rest.map (Prod.map p p)) k := by
  have hdup : insert s(u, v) ({s(u, v)} : Ed (Fin (n + 1))) = {s(u, v)} := by
    ext x; simp
  have hcon := C_acc_contract p hp {s(u, v)} hk a b c d k rest ∅ ∅
  simp only [Finset.union_empty, Finset.image_empty] at hcon
  change (C_acc a b c d k rest (insert s(u, v) {s(u, v)}) ∅ +
          C_acc a b c d k rest {s(u, v)} {s(u, v)}) +
         (C_acc a b c d k rest {s(u, v)} {s(u, v)} +
          C_acc a b c d k rest ∅ (insert s(u, v) {s(u, v)})) =
         (C_acc a b c d k rest {s(u, v)} ∅ + C_acc a b c d k rest ∅ {s(u, v)}) +
         2 * C_list (p a) (p b) (p c) (p d) (rest.map (Prod.map p p)) k
  rw [hdup, hcon]
  unfold C_list
  ring

end CAccDef

section LiftVertex
variable {n : ℕ}

def liftEd (A : Ed (Fin n)) : Ed (Fin (n + 1)) :=
  A.image (Sym2.map Fin.castSucc)

lemma not_mem_liftEd_last (A : Ed (Fin n)) (x : Fin (n + 1)) :
    s(Fin.last n, x) ∉ liftEd A := by
  intro hm
  obtain ⟨e, _, heq⟩ := Finset.mem_image.mp hm
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨h, _⟩ | ⟨_, h⟩
    · exact Fin.castSucc_ne_last u h
    · exact Fin.castSucc_ne_last v h

lemma not_CE_liftEd_last (A : Ed (Fin n)) (x : Fin n) :
    ¬ CE x.castSucc (Fin.last n) (liftEd A) := by
  intro h
  have hconst := walk_const (fun v : Fin (n + 1) => decide (v = Fin.last n)) (fun u v hm => by
    obtain ⟨e, _, heq⟩ := Finset.mem_image.mp hm
    induction e using Sym2.ind with
    | _ p q =>
      rw [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [Fin.castSucc_ne_last]) h
  simp [Fin.castSucc_ne_last] at hconst

lemma CE_liftEd (A : Ed (Fin n)) (x y : Fin n) :
    CE x.castSucc y.castSucc (liftEd A) ↔ CE x y A := by
  constructor
  · intro h
    let f : Fin (n + 1) → (spanningGraph A).ConnectedComponent := fun v =>
      if hv : v.val < n then (spanningGraph A).connectedComponentMk ⟨v.val, hv⟩
      else (spanningGraph A).connectedComponentMk x
    have hf : f x.castSucc = f y.castSucc := by
      refine walk_const f (fun u v hm => ?_) h
      obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hm
      induction e using Sym2.ind with
      | _ p q =>
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [f, Fin.val_castSucc, p.isLt, q.isLt, dite_true, Fin.eta]
          exact SimpleGraph.ConnectedComponent.sound (mem_conn he)
        · simp only [f, Fin.val_castSucc, p.isLt, q.isLt, dite_true, Fin.eta]
          exact SimpleGraph.ConnectedComponent.sound (mem_conn (by rwa [Sym2.eq_swap]))
    simp only [f, Fin.val_castSucc, x.isLt, y.isLt, dite_true, Fin.eta] at hf
    exact SimpleGraph.ConnectedComponent.exact hf
  · intro h
    apply SimpleGraph.ConnectedComponent.exact
    refine walk_const (fun v : Fin n => (spanningGraph (liftEd A)).connectedComponentMk v.castSucc)
      (fun u v hm => SimpleGraph.ConnectedComponent.sound
        (mem_conn (Finset.mem_image.mpr ⟨s(u, v), hm, Sym2.map_mk _ _ _⟩))) h

lemma CC_liftEd (A : Ed (Fin n)) : CC (liftEd A) = CC A + 1 := by
  let g : (spanningGraph (liftEd A)).ConnectedComponent → Option (spanningGraph A).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift
      (fun v : Fin (n + 1) =>
        if hv : v.val < n then some ((spanningGraph A).connectedComponentMk ⟨v.val, hv⟩)
        else none)
      (fun u v w _ => by
        have hr : CE u v (liftEd A) := w.reachable
        by_cases hu : u.val < n <;> by_cases hv : v.val < n
        · simp only [hu, hv, dite_true, Option.some.injEq]
          have hu' : u = (⟨u.val, hu⟩ : Fin n).castSucc := rfl
          have hv' : v = (⟨v.val, hv⟩ : Fin n).castSucc := rfl
          rw [hu', hv'] at hr
          exact SimpleGraph.ConnectedComponent.sound ((CE_liftEd A _ _).mp hr)
        · have hvlt := v.isLt
          have hvlast : v = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
          have hu' : u = (⟨u.val, hu⟩ : Fin n).castSucc := rfl
          rw [hu', hvlast] at hr
          exact absurd hr (not_CE_liftEd_last A _)
        · have hult := u.isLt
          have hulast : u = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
          have hv' : v = (⟨v.val, hv⟩ : Fin n).castSucc := rfl
          rw [hulast, hv'] at hr
          exact absurd hr.symm (not_CE_liftEd_last A _)
        · simp only [hu, hv, dite_false])
  have hbij : Function.Bijective g := by
    constructor
    · intro c₁ c₂ h
      refine SimpleGraph.ConnectedComponent.ind₂ (fun u v h => ?_) c₁ c₂ h
      change (if hu : u.val < n then some ((spanningGraph A).connectedComponentMk ⟨u.val, hu⟩) else none) =
             (if hv : v.val < n then some ((spanningGraph A).connectedComponentMk ⟨v.val, hv⟩) else none) at h
      by_cases hu : u.val < n <;> by_cases hv : v.val < n
      · simp only [hu, hv, dite_true, Option.some.injEq] at h
        have hr := (CE_liftEd A ⟨u.val, hu⟩ ⟨v.val, hv⟩).mpr (SimpleGraph.ConnectedComponent.exact h)
        exact SimpleGraph.ConnectedComponent.sound hr
      · simp [hu, hv] at h
      · simp [hu, hv] at h
      · have hult := u.isLt; have hvlt := v.isLt
        have : u = v := Fin.ext (by omega)
        rw [this]
    · intro y
      cases y with
      | none =>
        exact ⟨(spanningGraph (liftEd A)).connectedComponentMk (Fin.last n), by simp [g]⟩
      | some c =>
        obtain ⟨x, rfl⟩ := components_onto A c
        exact ⟨(spanningGraph (liftEd A)).connectedComponentMk x.castSucc, by simp [g, x.isLt]⟩
  have hfin : Finite (spanningGraph A).ConnectedComponent :=
    Finite.of_surjective _ (components_onto A)
  have hcard := Nat.card_congr (Equiv.ofBijective g hbij)
  let _ : Fintype (spanningGraph A).ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card (α := Option _), Fintype.card_option,
    ← Nat.card_eq_fintype_card (α := (spanningGraph A).ConnectedComponent)] at hcard
  exact hcard

lemma CE_liftEd_leaf (A : Ed (Fin n)) (u x y : Fin n) :
    CE x.castSucc y.castSucc (insert s(Fin.last n, u.castSucc) (liftEd A)) ↔ CE x y A := by
  rw [conn_add_edge, CE_liftEd]
  have h1 : ¬ CE x.castSucc (Fin.last n) (liftEd A) := not_CE_liftEd_last A x
  have h2 : ¬ CE y.castSucc (Fin.last n) (liftEd A) := not_CE_liftEd_last A y
  tauto

lemma CC_liftEd_leaf (A : Ed (Fin n)) (u : Fin n) :
    CC (insert s(Fin.last n, u.castSucc) (liftEd A)) = CC A := by
  have h := count_insert (liftEd A) (Fin.last n) u.castSucc
  have hnc : ¬ CE (Fin.last n) u.castSucc (liftEd A) :=
    fun hc => not_CE_liftEd_last A u hc.symm
  rw [if_neg hnc, CC_liftEd] at h
  omega

lemma CE_liftEd_deg2 (A : Ed (Fin n)) (u v x y : Fin n) :
    CE x.castSucc y.castSucc
      (insert s(Fin.last n, u.castSucc) (insert s(Fin.last n, v.castSucc) (liftEd A))) ↔
    CE x y (insert s(u, v) A) := by
  have hxl : CE x.castSucc (Fin.last n) (insert s(Fin.last n, v.castSucc) (liftEd A)) ↔ CE x v A := by
    rw [conn_add_edge]
    have h1 := not_CE_liftEd_last A x
    have h2 : CE (Fin.last n) (Fin.last n) (liftEd A) := SimpleGraph.Reachable.rfl
    have h3 : CE (Fin.last n) v.castSucc (liftEd A) ↔ False :=
      ⟨fun hc => not_CE_liftEd_last A v hc.symm, False.elim⟩
    rw [CE_liftEd]
    tauto
  have hyl : CE y.castSucc (Fin.last n) (insert s(Fin.last n, v.castSucc) (liftEd A)) ↔ CE y v A := by
    rw [conn_add_edge]
    have h1 := not_CE_liftEd_last A y
    have h2 : CE (Fin.last n) (Fin.last n) (liftEd A) := SimpleGraph.Reachable.rfl
    have h3 : CE (Fin.last n) v.castSucc (liftEd A) ↔ False :=
      ⟨fun hc => not_CE_liftEd_last A v hc.symm, False.elim⟩
    rw [CE_liftEd]
    tauto
  rw [conn_add_edge, hxl, hyl, CE_liftEd_leaf, CE_liftEd_leaf, CE_liftEd_leaf, conn_add_edge]
  tauto

lemma CC_liftEd_deg2 (A : Ed (Fin n)) (u v : Fin n) :
    CC (insert s(Fin.last n, u.castSucc) (insert s(Fin.last n, v.castSucc) (liftEd A))) =
      CC (insert s(u, v) A) := by
  have h1 := count_insert (insert s(Fin.last n, v.castSucc) (liftEd A)) (Fin.last n) u.castSucc
  have h2 := count_insert A u v
  have hce : CE (Fin.last n) u.castSucc (insert s(Fin.last n, v.castSucc) (liftEd A)) ↔ CE u v A := by
    rw [conn_add_edge]
    have h0 := not_CE_liftEd_last A u
    have h3 : CE (Fin.last n) u.castSucc (liftEd A) ↔ False := ⟨fun hc => h0 hc.symm, False.elim⟩
    have h4 : CE (Fin.last n) v.castSucc (liftEd A) ↔ False := ⟨fun hc => not_CE_liftEd_last A v hc.symm, False.elim⟩
    have h5 : CE (Fin.last n) (Fin.last n) (liftEd A) := SimpleGraph.Reachable.rfl
    have h6 : CE u.castSucc v.castSucc (liftEd A) ↔ CE u v A := CE_liftEd A u v
    have h7 : CE u.castSucc (Fin.last n) (liftEd A) ↔ False := ⟨h0, False.elim⟩
    tauto
  rw [hce, CC_liftEd_leaf] at h1
  omega

/-- Lifting `C_acc` with `Fin.last n` isolated (`deg = 0`). -/
lemma C_acc_lift_deg0 (a b c d : Fin n) (k : ℕ) (es : List (Fin n × Fin n)) (A B : Ed (Fin n)) :
    C_acc a.castSucc b.castSucc c.castSucc d.castSucc k
      (es.map (Prod.map Fin.castSucc Fin.castSucc)) (liftEd A) (liftEd B) =
    if 2 ≤ k then C_acc a b c d (k - 2) es A B else 0 := by
  induction es generalizing A B with
  | nil =>
    simp only [List.map_nil, C_acc, CC_liftEd, splitSign, CE_liftEd]
    split_ifs <;> first | rfl | omega
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [List.map_cons, Prod.map_apply, C_acc]
    have hA : insert s(u.castSucc, v.castSucc) (liftEd A) = liftEd (insert s(u, v) A) := by
      simp [liftEd, Finset.image_insert]
    have hB : insert s(u.castSucc, v.castSucc) (liftEd B) = liftEd (insert s(u, v) B) := by
      simp [liftEd, Finset.image_insert]
    rw [hA, hB, ih (insert s(u, v) A) B, ih A (insert s(u, v) B)]
    split_ifs <;> ring

lemma C_list_deg0 (a b c d : Fin n) (es : List (Fin n × Fin n)) (k : ℕ) :
    C_list a.castSucc b.castSucc c.castSucc d.castSucc
      (es.map (Prod.map Fin.castSucc Fin.castSucc)) k =
    if 2 ≤ k then C_list a b c d es (k - 2) else 0 := by
  simpa only [C_list, liftEd, Finset.image_empty] using C_acc_lift_deg0 a b c d k es ∅ ∅

/-- Lifting `C_acc` with `Fin.last n` attached as a leaf to `u` in `A` and isolated in `B`. -/
lemma C_acc_lift_leaf_left (a b c d u : Fin n) (k : ℕ) (es : List (Fin n × Fin n)) (A B : Ed (Fin n)) :
    C_acc a.castSucc b.castSucc c.castSucc d.castSucc k
      (es.map (Prod.map Fin.castSucc Fin.castSucc))
      (insert s(Fin.last n, u.castSucc) (liftEd A)) (liftEd B) =
    if 1 ≤ k then C_acc a b c d (k - 1) es A B else 0 := by
  induction es generalizing A B with
  | nil =>
    simp only [List.map_nil, C_acc, CC_liftEd_leaf, CC_liftEd, splitSign, CE_liftEd_leaf, CE_liftEd]
    split_ifs <;> first | rfl | omega
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    simp only [List.map_cons, Prod.map_apply, C_acc]
    have hA : insert s(x.castSucc, y.castSucc) (insert s(Fin.last n, u.castSucc) (liftEd A)) =
        insert s(Fin.last n, u.castSucc) (liftEd (insert s(x, y) A)) := by
      rw [Finset.insert_comm]; simp [liftEd, Finset.image_insert]
    have hB : insert s(x.castSucc, y.castSucc) (liftEd B) = liftEd (insert s(x, y) B) := by
      simp [liftEd, Finset.image_insert]
    rw [hA, hB, ih (insert s(x, y) A) B, ih A (insert s(x, y) B)]
    split_ifs <;> ring

lemma C_list_deg1 (a b c d u : Fin n) (es : List (Fin n × Fin n)) (k : ℕ) :
    C_list a.castSucc b.castSucc c.castSucc d.castSucc
      ((Fin.last n, u.castSucc) :: es.map (Prod.map Fin.castSucc Fin.castSucc)) k =
    if 1 ≤ k then 2 * C_list a b c d es (k - 1) else 0 := by
  rw [C_list_cons_symm]
  have h := C_acc_lift_leaf_left a b c d u k es ∅ ∅
  simp only [liftEd, Finset.image_empty] at h
  change 2 * C_acc a.castSucc b.castSucc c.castSucc d.castSucc k
      (es.map (Prod.map Fin.castSucc Fin.castSucc)) (insert s(Fin.last n, u.castSucc) ∅) ∅ = _
  rw [h]
  split_ifs <;> simp [C_list]

/-- Lifting `C_acc` with `Fin.last n` as a leaf on `u` in `A` AND a leaf on `v` in `B`. -/
lemma C_acc_lift_leaf_both (a b c d u v : Fin n) (k : ℕ) (es : List (Fin n × Fin n)) (A B : Ed (Fin n)) :
    C_acc a.castSucc b.castSucc c.castSucc d.castSucc k
      (es.map (Prod.map Fin.castSucc Fin.castSucc))
      (insert s(Fin.last n, u.castSucc) (liftEd A))
      (insert s(Fin.last n, v.castSucc) (liftEd B)) =
    C_acc a b c d k es A B := by
  induction es generalizing A B with
  | nil =>
    simp only [List.map_nil, C_acc, CC_liftEd_leaf, splitSign, CE_liftEd_leaf]
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    simp only [List.map_cons, Prod.map_apply, C_acc]
    have hA : insert s(x.castSucc, y.castSucc) (insert s(Fin.last n, u.castSucc) (liftEd A)) =
        insert s(Fin.last n, u.castSucc) (liftEd (insert s(x, y) A)) := by
      rw [Finset.insert_comm]; simp [liftEd, Finset.image_insert]
    have hB : insert s(x.castSucc, y.castSucc) (insert s(Fin.last n, v.castSucc) (liftEd B)) =
        insert s(Fin.last n, v.castSucc) (liftEd (insert s(x, y) B)) := by
      rw [Finset.insert_comm]; simp [liftEd, Finset.image_insert]
    rw [hA, hB, ih (insert s(x, y) A) B, ih A (insert s(x, y) B)]

/-- Lifting `C_acc` with both `(last, u)` and `(last, v)` in `A` and isolated `last` in `B`. -/
lemma C_acc_lift_deg2_left (a b c d u v : Fin n) (k : ℕ) (es : List (Fin n × Fin n)) (A B : Ed (Fin n)) :
    C_acc a.castSucc b.castSucc c.castSucc d.castSucc k
      (es.map (Prod.map Fin.castSucc Fin.castSucc))
      (insert s(Fin.last n, u.castSucc) (insert s(Fin.last n, v.castSucc) (liftEd A)))
      (liftEd B) =
    if 1 ≤ k then C_acc a b c d (k - 1) es (insert s(u, v) A) B else 0 := by
  induction es generalizing A B with
  | nil =>
    simp only [List.map_nil, C_acc, CC_liftEd_deg2, CC_liftEd, splitSign, CE_liftEd_deg2, CE_liftEd]
    split_ifs <;> first | rfl | omega
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    simp only [List.map_cons, Prod.map_apply, C_acc]
    have hA : insert s(x.castSucc, y.castSucc)
          (insert s(Fin.last n, u.castSucc) (insert s(Fin.last n, v.castSucc) (liftEd A))) =
        insert s(Fin.last n, u.castSucc) (insert s(Fin.last n, v.castSucc) (liftEd (insert s(x, y) A))) := by
      rw [Finset.insert_comm s(x.castSucc, y.castSucc) s(Fin.last n, u.castSucc),
          Finset.insert_comm s(x.castSucc, y.castSucc) s(Fin.last n, v.castSucc)]
      simp [liftEd, Finset.image_insert]
    have hB : insert s(x.castSucc, y.castSucc) (liftEd B) = liftEd (insert s(x, y) B) := by
      simp [liftEd, Finset.image_insert]
    rw [hA, hB, ih (insert s(x, y) A) B, ih A (insert s(x, y) B), Finset.insert_comm s(u, v) s(x, y)]
    split_ifs <;> ring

/-- Exact series identity for a degree-2 unmarked vertex `Fin.last n` with neighbors `u, v`. -/
lemma C_list_deg2 (a b c d u v : Fin n) (es : List (Fin n × Fin n)) (k : ℕ) :
    C_list a.castSucc b.castSucc c.castSucc d.castSucc
      ((Fin.last n, u.castSucc) :: (Fin.last n, v.castSucc) ::
        es.map (Prod.map Fin.castSucc Fin.castSucc)) k =
    (if 1 ≤ k then C_list a b c d ((u, v) :: es) (k - 1) else 0) +
      2 * C_list a b c d es k := by
  simp only [C_list, C_acc]
  have hl : C_acc a.castSucc b.castSucc c.castSucc d.castSucc k
      (es.map (Prod.map Fin.castSucc Fin.castSucc))
      (insert s(Fin.last n, v.castSucc) (insert s(Fin.last n, u.castSucc) ∅)) ∅ =
    if 1 ≤ k then C_acc a b c d (k - 1) es (insert s(u, v) ∅) ∅ else 0 := by
    rw [Finset.insert_comm]
    simpa only [liftEd, Finset.image_empty] using C_acc_lift_deg2_left a b c d u v k es ∅ ∅
  have hr : C_acc a.castSucc b.castSucc c.castSucc d.castSucc k
      (es.map (Prod.map Fin.castSucc Fin.castSucc))
      ∅ (insert s(Fin.last n, v.castSucc) (insert s(Fin.last n, u.castSucc) ∅)) =
    if 1 ≤ k then C_acc a b c d (k - 1) es (insert s(u, v) ∅) ∅ else 0 := by
    rw [C_acc_symm]; exact hl
  have hm1 := C_acc_lift_leaf_both a b c d u v k es ∅ ∅
  have hm2 := C_acc_lift_leaf_both a b c d v u k es ∅ ∅
  simp only [liftEd, Finset.image_empty] at hm1 hm2
  rw [hl, hr, hm1, hm2, C_acc_symm a b c d (k - 1) es ∅ (insert s(u, v) ∅)]
  split_ifs <;> ring

end LiftVertex

section TrivialAndDisconnected

lemma C_acc_eq_ab {n : ℕ} (a c d : Fin n) (k : ℕ) (es : List (Fin n × Fin n)) (A B : Ed (Fin n)) :
    C_acc a a c d k es A B = 0 := by
  induction es generalizing A B with
  | nil =>
    simp only [C_acc, splitSign]
    have h1 : CE a a A := SimpleGraph.Reachable.rfl
    have h2 : CE a a B := SimpleGraph.Reachable.rfl
    simp [h1, h2]
  | cons p rest ih => rcases p with ⟨u, v⟩; simp only [C_acc, ih, add_zero]

lemma C_acc_eq_cd {n : ℕ} (a b c : Fin n) (k : ℕ) (es : List (Fin n × Fin n)) (A B : Ed (Fin n)) :
    C_acc a b c c k es A B = 0 := by
  rw [C_acc_swap_pairs]; exact C_acc_eq_ab c a b k es A B

lemma C_acc_same_pair_nonneg {n : ℕ} (a b : Fin n) (k : ℕ) (es : List (Fin n × Fin n))
    (A B : Ed (Fin n)) :
    0 ≤ C_acc a b a b k es A B := by
  induction es generalizing A B with
  | nil =>
    simp only [C_acc, splitSign]
    by_cases h1 : CE a b A <;> by_cases h2 : CE a b B <;> simp [h1, h2] <;> split_ifs <;> norm_num
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [C_acc]
    exact add_nonneg (ih _ _) (ih _ _)

def listEd {n : ℕ} (es : List (Fin n × Fin n)) : Ed (Fin n) :=
  (es.map fun p => s(p.1, p.2)).toFinset

lemma C_acc_disconnected_ab {n : ℕ} (a b c d : Fin n) (k : ℕ) (es : List (Fin n × Fin n))
    (A B : Ed (Fin n)) (h : ¬ CE a b (A ∪ B ∪ listEd es)) :
    C_acc a b c d k es A B = 0 := by
  induction es generalizing A B with
  | nil =>
    simp only [listEd, List.map_nil, List.toFinset_nil, Finset.union_empty] at h
    have hA : ¬ CE a b A := fun hc => h (inc_conn Finset.subset_union_left hc)
    have hB : ¬ CE a b B := fun hc => h (inc_conn Finset.subset_union_right hc)
    simp [C_acc, splitSign, hA, hB]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    have h1 : A ∪ B ∪ listEd ((u, v) :: rest) =
        insert s(u, v) A ∪ B ∪ listEd rest := by
      ext x; simp only [listEd, List.map_cons, List.toFinset_cons, Finset.mem_union,
        Finset.mem_insert]; tauto
    have h2 : A ∪ B ∪ listEd ((u, v) :: rest) =
        A ∪ insert s(u, v) B ∪ listEd rest := by
      ext x; simp only [listEd, List.map_cons, List.toFinset_cons, Finset.mem_union,
        Finset.mem_insert]; tauto
    simp only [C_acc]
    rw [ih (insert s(u, v) A) B (h1 ▸ h), ih A (insert s(u, v) B) (h2 ▸ h), add_zero]

lemma C_acc_disconnected_cd {n : ℕ} (a b c d : Fin n) (k : ℕ) (es : List (Fin n × Fin n))
    (A B : Ed (Fin n)) (h : ¬ CE c d (A ∪ B ∪ listEd es)) :
    C_acc a b c d k es A B = 0 := by
  rw [C_acc_swap_pairs]; exact C_acc_disconnected_ab c d a b k es A B h

/-- Disjoint edge-set decomposition: if `E` splits across a vertex partition `S ⊔ Sᶜ` with
`a, b ∈ S` and `c, d ∈ Sᶜ`, then swapping `A` and `B` on the `Sᶜ`-side negates `splitSign`
while preserving `CC A + CC B`, forcing `C_list = 0`. -/
private lemma CC_split_disj {n : ℕ} (S : Finset (Fin n)) {A₁ A₂ : Ed (Fin n)}
    (h1 : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S)
    (h2 : ∀ x y, s(x, y) ∈ A₂ → x ∉ S ∧ y ∉ S) :
    CC (A₁ ∪ A₂) + n = CC A₁ + CC A₂ := by
  -- Use Finset.card_compl + isolated count on S and Sᶜ!
  -- Actually simpler: `C(A₁ ∪ A₂) ≃ {c ∈ C(A₁) | c meets S} ⊕ {c ∈ C(A₂) | c meets Sᶜ}`!
  -- Even simpler: direct induction on `A₂` using `count_insert`!
  induction A₂ using Finset.induction with
  | empty =>
    have hcc0 : CC (∅ : Ed (Fin n)) = n := by
      have : Nat.card (spanningGraph (∅ : Ed (Fin n))).ConnectedComponent = Nat.card (Fin n) :=
        (Nat.card_congr (Equiv.ofBijective (spanningGraph (∅ : Ed (Fin n))).connectedComponentMk
          ⟨fun x y h => walk_const id (fun _ _ hm => by simp at hm) (SimpleGraph.ConnectedComponent.exact h),
           components_onto ∅⟩)).symm
      simpa [CC, Nat.card_eq_fintype_card] using this
    simp [hcc0]
  | insert e A₂ he ih =>
    induction e using Sym2.ind with
    | _ u v =>
      have h2' : ∀ x y, s(x, y) ∈ A₂ → x ∉ S ∧ y ∉ S :=
        fun x y hm => h2 x y (Finset.mem_insert_of_mem hm)
      have huv : u ∉ S ∧ v ∉ S := h2 u v (Finset.mem_insert_self _ _)
      have hce : CE u v (A₁ ∪ A₂) ↔ CE u v A₂ := by
        constructor
        · intro hc
          rw [CE, SimpleGraph.reachable_iff_reflTransGen] at hc ⊢
          have hstay : ∀ w, Relation.ReflTransGen (spanningGraph (A₁ ∪ A₂)).Adj u w →
              w ∉ S ∧ Relation.ReflTransGen (spanningGraph A₂).Adj u w := by
            intro w hw
            induction hw with
            | refl => exact ⟨huv.1, .refl⟩
            | @tail y z _ hadj ihw =>
              rcases (SimpleGraph.fromEdgeSet_adj _).mp hadj with ⟨hmem, hne⟩
              rcases Finset.mem_union.mp (Finset.mem_coe.mp hmem) with hm1 | hm2
              · exact absurd (h1 y z hm1).1 ihw.1
              · exact ⟨(h2' y z hm2).2, ihw.2.tail ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨hm2, hne⟩)⟩
          exact (hstay v hc).2
        · exact inc_conn Finset.subset_union_right
      have hc1 := count_insert (A₁ ∪ A₂) u v
      have hc2 := count_insert A₂ u v
      rw [Finset.union_insert]
      rw [hce] at hc1
      have hih := ih h2'
      omega

private lemma CE_split_disj_left {n : ℕ} (S : Finset (Fin n)) {A₁ A₂ : Ed (Fin n)}
    (h1 : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S)
    (h2 : ∀ x y, s(x, y) ∈ A₂ → x ∉ S ∧ y ∉ S)
    {x y : Fin n} (hx : x ∈ S) :
    CE x y (A₁ ∪ A₂) ↔ CE x y A₁ := by
  constructor
  · intro hc
    rw [CE, SimpleGraph.reachable_iff_reflTransGen] at hc ⊢
    have hstay : ∀ w, Relation.ReflTransGen (spanningGraph (A₁ ∪ A₂)).Adj x w →
        w ∈ S ∧ Relation.ReflTransGen (spanningGraph A₁).Adj x w := by
      intro w hw
      induction hw with
      | refl => exact ⟨hx, .refl⟩
      | @tail p q _ hadj ihw =>
        rcases (SimpleGraph.fromEdgeSet_adj _).mp hadj with ⟨hmem, hne⟩
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hmem) with hm1 | hm2
        · exact ⟨(h1 p q hm1).2, ihw.2.tail ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨hm1, hne⟩)⟩
        · exact absurd ihw.1 (h2 p q hm2).1
    exact (hstay y hc).2
  · exact inc_conn Finset.subset_union_left

private lemma CE_split_disj_right {n : ℕ} (S : Finset (Fin n)) {A₁ A₂ : Ed (Fin n)}
    (h1 : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S)
    (h2 : ∀ x y, s(x, y) ∈ A₂ → x ∉ S ∧ y ∉ S)
    {x y : Fin n} (hx : x ∉ S) :
    CE x y (A₁ ∪ A₂) ↔ CE x y A₂ := by
  rw [Finset.union_comm]
  exact CE_split_disj_left Sᶜ (fun p q hm => by simp [h2 p q hm])
    (fun p q hm => by simp [h1 p q hm]) (by simp [hx])

/-- If `a` and `c` are in different connected components of `es`, then `C_list = 0`. -/
lemma C_list_disconnected_ac {n : ℕ} (a b c d : Fin n) (k : ℕ) (es : List (Fin n × Fin n))
    (hac : ¬ CE a c (listEd es)) :
    C_list a b c d es k = 0 := by
  let S : Finset (Fin n) := Finset.univ.filter fun v => CE a v (listEd es)
  have haS : a ∈ S := by simp [S]; exact SimpleGraph.Reachable.rfl
  have hcS : c ∉ S := by simp [S, hac]
  -- Every edge in `es` has both endpoints in `S` or both outside `S`!
  have hedges : ∀ p ∈ es, (p.1 ∈ S ∧ p.2 ∈ S) ∨ (p.1 ∉ S ∧ p.2 ∉ S) := by
    intro p hp
    have hpe : CE p.1 p.2 (listEd es) :=
      mem_conn (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
    by_cases h1 : p.1 ∈ S
    · left; refine ⟨h1, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
      exact h1.trans hpe
    · right; refine ⟨h1, ?_⟩
      intro h2; apply h1
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h2 ⊢
      exact h2.trans hpe.symm
  -- Prove a stronger accumulator identity: swapping `A₂ ↔ B₂` negates `C_acc`!
  have hswap : ∀ (L : List (Fin n × Fin n)),
      (∀ p ∈ L, (p.1 ∈ S ∧ p.2 ∈ S) ∨ (p.1 ∉ S ∧ p.2 ∉ S)) →
      ∀ (A₁ B₁ A₂ B₂ : Ed (Fin n)),
      (∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S) →
      (∀ x y, s(x, y) ∈ B₁ → x ∈ S ∧ y ∈ S) →
      (∀ x y, s(x, y) ∈ A₂ → x ∉ S ∧ y ∉ S) →
      (∀ x y, s(x, y) ∈ B₂ → x ∉ S ∧ y ∉ S) →
      C_acc a b c d k L (A₁ ∪ A₂) (B₁ ∪ B₂) = - C_acc a b c d k L (A₁ ∪ B₂) (B₁ ∪ A₂) := by
    intro L hL
    induction L with
    | nil =>
      intro A₁ B₁ A₂ B₂ hA₁ hB₁ hA₂ hB₂
      have hcc1 := CC_split_disj S hA₁ hA₂
      have hcc2 := CC_split_disj S hB₁ hB₂
      have hcc3 := CC_split_disj S hA₁ hB₂
      have hcc4 := CC_split_disj S hB₁ hA₂
      have hceq : (CC (A₁ ∪ A₂) + CC (B₁ ∪ B₂) = k) ↔ (CC (A₁ ∪ B₂) + CC (B₁ ∪ A₂) = k) := by
        omega
      have hab1 := CE_split_disj_left S hA₁ hA₂ haS (y := b)
      have hab2 := CE_split_disj_left S hB₁ hB₂ haS (y := b)
      have hab3 := CE_split_disj_left S hA₁ hB₂ haS (y := b)
      have hab4 := CE_split_disj_left S hB₁ hA₂ haS (y := b)
      have hcd1 := CE_split_disj_right S hA₁ hA₂ hcS (y := d)
      have hcd2 := CE_split_disj_right S hB₁ hB₂ hcS (y := d)
      have hcd3 := CE_split_disj_right S hA₁ hB₂ hcS (y := d)
      have hcd4 := CE_split_disj_right S hB₁ hA₂ hcS (y := d)
      simp only [C_acc, hceq, splitSign, hab1, hab2, hab3, hab4, hcd1, hcd2, hcd3, hcd4]
      by_cases h1 : CE a b A₁ <;> by_cases h2 : CE a b B₁ <;>
        by_cases h3 : CE c d A₂ <;> by_cases h4 : CE c d B₂ <;>
        simp [h1, h2, h3, h4] <;> split_ifs <;> norm_num
    | cons p rest ih =>
      intro A₁ B₁ A₂ B₂ hA₁ hB₁ hA₂ hB₂
      rcases p with ⟨u, v⟩
      have hrest : ∀ q ∈ rest, (q.1 ∈ S ∧ q.2 ∈ S) ∨ (q.1 ∉ S ∧ q.2 ∉ S) :=
        fun q hq => hL q (List.mem_cons_of_mem _ hq)
      simp only [C_acc]
      rcases hL (u, v) List.mem_cons_self with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hA₁' : ∀ x y, s(x, y) ∈ insert s(u, v) A₁ → x ∈ S ∧ y ∈ S := by
          intro x y hm; rcases Finset.mem_insert.mp hm with heq | hm
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hu, hv⟩
            · exact ⟨hv, hu⟩
          · exact hA₁ x y hm
        have hB₁' : ∀ x y, s(x, y) ∈ insert s(u, v) B₁ → x ∈ S ∧ y ∈ S := by
          intro x y hm; rcases Finset.mem_insert.mp hm with heq | hm
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hu, hv⟩
            · exact ⟨hv, hu⟩
          · exact hB₁ x y hm
        rw [← Finset.insert_union, ← Finset.insert_union, ← Finset.insert_union, ← Finset.insert_union]
        rw [ih hrest (insert s(u, v) A₁) B₁ A₂ B₂ hA₁' hB₁ hA₂ hB₂,
            ih hrest A₁ (insert s(u, v) B₁) A₂ B₂ hA₁ hB₁' hA₂ hB₂]
        ring
      · have hA₂' : ∀ x y, s(x, y) ∈ insert s(u, v) A₂ → x ∉ S ∧ y ∉ S := by
          intro x y hm; rcases Finset.mem_insert.mp hm with heq | hm
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hu, hv⟩
            · exact ⟨hv, hu⟩
          · exact hA₂ x y hm
        have hB₂' : ∀ x y, s(x, y) ∈ insert s(u, v) B₂ → x ∉ S ∧ y ∉ S := by
          intro x y hm; rcases Finset.mem_insert.mp hm with heq | hm
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hu, hv⟩
            · exact ⟨hv, hu⟩
          · exact hB₂ x y hm
        rw [← Finset.union_insert, ← Finset.union_insert, ← Finset.union_insert, ← Finset.union_insert]
        rw [ih hrest A₁ B₁ (insert s(u, v) A₂) B₂ hA₁ hB₁ hA₂' hB₂,
            ih hrest A₁ B₁ A₂ (insert s(u, v) B₂) hA₁ hB₁ hA₂ hB₂']
        ring
  have h0 := hswap es hedges ∅ ∅ ∅ ∅ (by simp) (by simp) (by simp) (by simp)
  simp only [Finset.union_empty] at h0
  unfold C_list
  omega

end TrivialAndDisconnected

section CovBridge

/-- Choose an ordered endpoint pair for each `Sym2 (Fin n)`. -/
def sym2Pair {n : ℕ} (e : Sym2 (Fin n)) : Fin n × Fin n :=
  Quot.out e

lemma mk_sym2Pair {n : ℕ} (e : Sym2 (Fin n)) : s((sym2Pair e).1, (sym2Pair e).2) = e := by
  have h := Quot.out_eq e
  exact h

/-- `C_acc` over a list `L` equals the sum over all sublists/subsets `A' ⊆ L.toFinset` when `L` is nodup. -/
lemma C_acc_eq_sum_powerset {n : ℕ} (a b c d : Fin n) (k : ℕ)
    (S₁ : Ed (Fin n)) (A₀ B₀ : Ed (Fin n)) :
    C_acc a b c d k (S₁.toList.map sym2Pair) A₀ B₀ =
      ∑ A' ∈ S₁.powerset,
        if CC (A' ∪ A₀) + CC ((S₁ \ A') ∪ B₀) = k
        then splitSign a b c d (A' ∪ A₀) ((S₁ \ A') ∪ B₀) else 0 := by
  -- Prove for any nodup list `L : List (Sym2 (Fin n))` by induction!
  suffices h : ∀ (L : List (Sym2 (Fin n))) (hnd : L.Nodup) (A₀ B₀ : Ed (Fin n)),
      C_acc a b c d k (L.map sym2Pair) A₀ B₀ =
        ∑ A' ∈ L.toFinset.powerset,
          if CC (A' ∪ A₀) + CC ((L.toFinset \ A') ∪ B₀) = k
          then splitSign a b c d (A' ∪ A₀) ((L.toFinset \ A') ∪ B₀) else 0 by
    simpa [Finset.toList_toFinset] using h S₁.toList (Finset.nodup_toList S₁) A₀ B₀
  intro L
  induction L with
  | nil =>
    intro _ A₀ B₀
    simp [C_acc]
  | cons e rest ih =>
    intro hnd A₀ B₀
    rw [List.nodup_cons] at hnd
    have hmem : e ∉ rest.toFinset := by simpa using hnd.1
    rw [List.map_cons, C_acc, mk_sym2Pair, ih hnd.2, ih hnd.2]
    rw [List.toFinset_cons, Finset.sum_powerset_insert hmem]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun A' hA' => ?_
      have heA' : e ∉ A' := fun hm => hmem (Finset.mem_powerset.mp hA' hm)
      have hs : insert e rest.toFinset \ A' = insert e (rest.toFinset \ A') := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hr, hna⟩; exact Or.inl rfl; exact Or.inr ⟨hr, hna⟩
        · rintro (rfl | ⟨hr, hna⟩); exact ⟨Or.inl rfl, heA'⟩; exact ⟨Or.inr hr, hna⟩
      rw [hs, Finset.insert_union, ← Finset.union_insert]
    · refine Finset.sum_congr rfl fun A' hA' => ?_
      have hs : insert e rest.toFinset \ insert e A' = rest.toFinset \ A' := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hr, hna⟩
          · exact absurd (Or.inl rfl) hna
          · exact ⟨hr, fun h => hna (Or.inr h)⟩
        · rintro ⟨hr, hna⟩
          refine ⟨Or.inr hr, ?_⟩
          rintro (rfl | h); exact hmem hr; exact hna h
      rw [hs, Finset.insert_union, ← Finset.union_insert]

/-- Exact bridge from `2 * (gradedLaw E z q ![a,b,c,d]).cov` to `C_acc` over `(S₂, S₁)` fibers. -/
theorem cov_eq_sum_C_acc {n : ℕ} (E : Ed (Fin n)) (z : Sym2 (Fin n) → ℝ) (q : ℝ)
    (a b c d : Fin n) :
    2 * (gradedLaw E z q ![a, b, c, d]).cov =
      ∑ S₂ ∈ E.powerset, ∑ S₁ ∈ (E \ S₂).powerset,
        (∏ e ∈ S₂, (z e) ^ 2) * (∏ e ∈ S₁, z e) *
          ∑ k ∈ Finset.range (2 * n + 1),
            q ^ k * (C_acc a b c d k (S₁.toList.map sym2Pair) S₂ S₂ : ℝ) := by
  -- Step 1: expand `2 * (D*W - U*V)` as double sum over `(A, B) ∈ E.powerset ×ˢ E.powerset`
  have h1 : 2 * (gradedLaw E z q ![a, b, c, d]).cov =
      ∑ p ∈ E.powerset ×ˢ E.powerset,
        (∏ e ∈ p.1, z e) * (∏ e ∈ p.2, z e) * q ^ (CC p.1 + CC p.2) *
          (splitSign a b c d p.1 p.2 : ℝ) := by
    have ha0 : (![a, b, c, d] : Quad (Fin n)) 0 = a := rfl
    have ha1 : (![a, b, c, d] : Quad (Fin n)) 1 = b := rfl
    have ha2 : (![a, b, c, d] : Quad (Fin n)) 2 = c := rfl
    have ha3 : (![a, b, c, d] : Quad (Fin n)) 3 = d := rfl
    simp only [Law.cov, gradedLaw, readLaw, μ, Finset.empty_union, ha0, ha1, ha2, ha3]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_product',
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    let F : Ed (Fin n) × Ed (Fin n) → ℝ := fun p =>
      ((if ¬CE a b p.1 ∧ ¬CE c d p.1 then q ^ CC p.1 else 0) * ∏ e ∈ p.1, z e) *
      ((if CE a b p.2 ∧ CE c d p.2 then q ^ CC p.2 else 0) * ∏ e ∈ p.2, z e) -
      ((if CE a b p.1 ∧ ¬CE c d p.1 then q ^ CC p.1 else 0) * ∏ e ∈ p.1, z e) *
      ((if ¬CE a b p.2 ∧ CE c d p.2 then q ^ CC p.2 else 0) * ∏ e ∈ p.2, z e)
    have hswap : ∑ p ∈ E.powerset ×ˢ E.powerset, F p =
        ∑ p ∈ E.powerset ×ˢ E.powerset, F (Prod.swap p) := by
      refine Finset.sum_bij (fun p _ => Prod.swap p)
        (fun p hp => Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp).2, (Finset.mem_product.mp hp).1⟩)
        (fun p₁ _ p₂ _ h => by simpa using congrArg Prod.swap h)
        (fun p hp => ⟨Prod.swap p, Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp).2, (Finset.mem_product.mp hp).1⟩, Prod.swap_swap p⟩)
        (fun _ _ => rfl)
    have h2 : (2 : ℝ) * ∑ p ∈ E.powerset ×ˢ E.powerset, F p =
        (∑ p ∈ E.powerset ×ˢ E.powerset, F p) + (∑ p ∈ E.powerset ×ˢ E.powerset, F (Prod.swap p)) := by
      rw [← hswap]; ring
    rw [← Finset.mul_sum]
    change (2 : ℝ) * ∑ p ∈ E.powerset ×ˢ E.powerset, F p = _
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [F, Prod.swap]
    unfold splitSign
    by_cases hb1 : CE a b p.1 <;> by_cases hc1 : CE c d p.1 <;>
      by_cases hb2 : CE a b p.2 <;> by_cases hc2 : CE c d p.2 <;>
      simp [hb1, hc1, hb2, hc2, pow_add] <;> ring
  rw [h1]
  -- Step 2: expand RHS using `C_acc_eq_sum_powerset` and reindex by bijection `(S₂, S₁, A') ↦ (A' ∪ S₂, (S₁ \ A') ∪ S₂)`!
  have hrhs : ∀ S₂ ∈ E.powerset, ∀ S₁ ∈ (E \ S₂).powerset,
      ∑ k ∈ Finset.range (2 * n + 1),
        q ^ k * (C_acc a b c d k (S₁.toList.map sym2Pair) S₂ S₂ : ℝ) =
      ∑ A' ∈ S₁.powerset,
        q ^ (CC (A' ∪ S₂) + CC ((S₁ \ A') ∪ S₂)) *
          (splitSign a b c d (A' ∪ S₂) ((S₁ \ A') ∪ S₂) : ℝ) := by
    intro S₂ _ S₁ _
    simp_rw [C_acc_eq_sum_powerset, Int.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A' _ => ?_
    have hlt : CC (A' ∪ S₂) + CC ((S₁ \ A') ∪ S₂) < 2 * n + 1 := by
      have hA := count_bound (A' ∪ S₂)
      have hB := count_bound ((S₁ \ A') ∪ S₂)
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hA hB
      omega
    rw [Finset.sum_eq_single (CC (A' ∪ S₂) + CC ((S₁ \ A') ∪ S₂))]
    · simp
    · intro k _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
  trans (∑ S₂ ∈ E.powerset, ∑ S₁ ∈ (E \ S₂).powerset, ∑ A' ∈ S₁.powerset,
      (∏ e ∈ A' ∪ S₂, z e) * (∏ e ∈ (S₁ \ A') ∪ S₂, z e) *
        q ^ (CC (A' ∪ S₂) + CC ((S₁ \ A') ∪ S₂)) *
        (splitSign a b c d (A' ∪ S₂) ((S₁ \ A') ∪ S₂) : ℝ))
  · -- Bijection `(A, B) ↔ (S₂ = A ∩ B, S₁ = (A \ B) ∪ (B \ A), A' = A \ B)`
    let T := E.powerset.sigma fun S₂ => (E \ S₂).powerset.sigma fun S₁ => S₁.powerset
    have hT : (∑ S₂ ∈ E.powerset, ∑ S₁ ∈ (E \ S₂).powerset, ∑ A' ∈ S₁.powerset,
        (∏ e ∈ A' ∪ S₂, z e) * (∏ e ∈ (S₁ \ A') ∪ S₂, z e) *
          q ^ (CC (A' ∪ S₂) + CC ((S₁ \ A') ∪ S₂)) *
          (splitSign a b c d (A' ∪ S₂) ((S₁ \ A') ∪ S₂) : ℝ)) =
      ∑ x ∈ T,
        (∏ e ∈ x.2.2 ∪ x.1, z e) * (∏ e ∈ (x.2.1 \ x.2.2) ∪ x.1, z e) *
          q ^ (CC (x.2.2 ∪ x.1) + CC ((x.2.1 \ x.2.2) ∪ x.1)) *
          (splitSign a b c d (x.2.2 ∪ x.1) ((x.2.1 \ x.2.2) ∪ x.1) : ℝ) := by
      simp only [T, Finset.sum_sigma]
    rw [hT]
    refine Finset.sum_bij
      (fun p _ => ⟨p.1 ∩ p.2, ⟨(p.1 \ p.2) ∪ (p.2 \ p.1), p.1 \ p.2⟩⟩)
      (fun p hp => by
        rcases Finset.mem_product.mp hp with ⟨hA, hB⟩
        rw [Finset.mem_powerset] at hA hB
        simp only [T, Finset.mem_sigma, Finset.mem_powerset]
        refine ⟨Finset.inter_subset_left.trans hA, ?_, Finset.subset_union_left⟩
        intro e he
        rw [Finset.mem_sdiff]
        rcases Finset.mem_union.mp he with h1 | h2
        · exact ⟨hA (Finset.mem_sdiff.mp h1).1, fun hi => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp hi).2⟩
        · exact ⟨hB (Finset.mem_sdiff.mp h2).1, fun hi => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp hi).1⟩)
      (fun p₁ _ p₂ _ heq => by
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨hi, hs, hd⟩
        ext e
        · constructor <;> intro h
          · by_cases hb : e ∈ p₁.2
            · have : e ∈ p₂.1 ∩ p₂.2 := hi ▸ Finset.mem_inter.mpr ⟨h, hb⟩
              exact (Finset.mem_inter.mp this).1
            · have : e ∈ p₂.1 \ p₂.2 := hd ▸ Finset.mem_sdiff.mpr ⟨h, hb⟩
              exact (Finset.mem_sdiff.mp this).1
          · by_cases hb : e ∈ p₂.2
            · have : e ∈ p₁.1 ∩ p₁.2 := hi.symm ▸ Finset.mem_inter.mpr ⟨h, hb⟩
              exact (Finset.mem_inter.mp this).1
            · have : e ∈ p₁.1 \ p₁.2 := hd.symm ▸ Finset.mem_sdiff.mpr ⟨h, hb⟩
              exact (Finset.mem_sdiff.mp this).1
        · constructor <;> intro h
          · by_cases ha : e ∈ p₁.1
            · have : e ∈ p₂.1 ∩ p₂.2 := hi ▸ Finset.mem_inter.mpr ⟨ha, h⟩
              exact (Finset.mem_inter.mp this).2
            · have hu : e ∈ (p₂.1 \ p₂.2) ∪ (p₂.2 \ p₂.1) := hs ▸ Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, ha⟩)
              rcases Finset.mem_union.mp hu with h1 | h2
              · exfalso
                have : e ∈ p₁.1 \ p₁.2 := hd.symm ▸ h1
                exact ha (Finset.mem_sdiff.mp this).1
              · exact (Finset.mem_sdiff.mp h2).1
          · by_cases ha : e ∈ p₂.1
            · have : e ∈ p₁.1 ∩ p₁.2 := hi.symm ▸ Finset.mem_inter.mpr ⟨ha, h⟩
              exact (Finset.mem_inter.mp this).2
            · have hu : e ∈ (p₁.1 \ p₁.2) ∪ (p₁.2 \ p₁.1) := hs.symm ▸ Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, ha⟩)
              rcases Finset.mem_union.mp hu with h1 | h2
              · exfalso
                have : e ∈ p₂.1 \ p₂.2 := hd ▸ h1
                exact ha (Finset.mem_sdiff.mp this).1
              · exact (Finset.mem_sdiff.mp h2).1)
      (fun x hx => by
        simp only [T, Finset.mem_sigma, Finset.mem_powerset] at hx
        rcases hx with ⟨hS₂, hS₁, hA'⟩
        refine ⟨(x.2.2 ∪ x.1, (x.2.1 \ x.2.2) ∪ x.1), ?_, ?_⟩
        · rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
          refine ⟨Finset.union_subset (hA'.trans (hS₁.trans Finset.sdiff_subset)) hS₂,
                  Finset.union_subset (Finset.sdiff_subset.trans (hS₁.trans Finset.sdiff_subset)) hS₂⟩
        · have hdisj : Disjoint x.2.1 x.1 := Finset.disjoint_of_subset_left hS₁ Finset.sdiff_disjoint
          have hdisjA : Disjoint x.2.2 x.1 := Finset.disjoint_of_subset_left hA' hdisj
          have hdisjB : Disjoint (x.2.1 \ x.2.2) x.1 := Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj
          have hi : (x.2.2 ∪ x.1) ∩ ((x.2.1 \ x.2.2) ∪ x.1) = x.1 := by
            ext e; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ⟨ha | h1, ⟨_, hna⟩ | h1⟩
              · exact absurd ha hna
              · exact h1
              · exact h1
              · exact h1
            · intro h1; exact ⟨Or.inr h1, Or.inr h1⟩
          have hd1 : (x.2.2 ∪ x.1) \ ((x.2.1 \ x.2.2) ∪ x.1) = x.2.2 := by
            ext e; simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
            constructor
            · rintro ⟨ha | h1, _, hn1⟩
              · exact ha
              · exact absurd h1 hn1
            · intro ha
              refine ⟨Or.inl ha, fun h => h.2 ha, fun h1 => Finset.disjoint_left.mp hdisjA ha h1⟩
          have hd2 : ((x.2.1 \ x.2.2) ∪ x.1) \ (x.2.2 ∪ x.1) = x.2.1 \ x.2.2 := by
            ext e; simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
            constructor
            · rintro ⟨hb | h1, hna, hn1⟩
              · exact hb
              · exact absurd h1 hn1
            · intro hb
              refine ⟨Or.inl hb, hb.2, fun h1 => Finset.disjoint_left.mp hdisjB (Finset.mem_sdiff.mpr hb) h1⟩
          have hu : x.2.2 ∪ (x.2.1 \ x.2.2) = x.2.1 := Finset.union_sdiff_of_subset hA'
          refine Sigma.ext hi ?_
          simp only [hd1, hd2, hu, heq_eq_eq])
      (fun p _ => by
        have h1 : (p.1 \ p.2) ∪ (p.1 ∩ p.2) = p.1 := Finset.sdiff_union_inter p.1 p.2
        have h2 : (((p.1 \ p.2) ∪ (p.2 \ p.1)) \ (p.1 \ p.2)) ∪ (p.1 ∩ p.2) = p.2 := by
          ext e; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          by_cases ha : e ∈ p.1 <;> by_cases hb : e ∈ p.2 <;> simp [ha, hb]
        simp only [h1, h2])
  · refine Finset.sum_congr rfl fun S₂ hS₂ => Finset.sum_congr rfl fun S₁ hS₁ => ?_
    rw [hrhs S₂ hS₂ S₁ hS₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A' hA' => ?_
    rw [Finset.mem_powerset] at hS₂ hS₁ hA'
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_of_subset_left hS₁ Finset.sdiff_disjoint
    have hd1 : Disjoint A' S₂ := Finset.disjoint_of_subset_left hA' hdisj
    have hd2 : Disjoint (S₁ \ A') S₂ := Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj
    have hd3 : Disjoint A' (S₁ \ A') := Finset.disjoint_sdiff
    rw [Finset.prod_union hd1, Finset.prod_union hd2]
    have hp1 : (∏ e ∈ A', z e) * (∏ e ∈ S₁ \ A', z e) = ∏ e ∈ S₁, z e := by
      rw [← Finset.prod_union hd3, Finset.union_sdiff_of_subset hA']
    have hp2 : (∏ e ∈ S₂, z e) * (∏ e ∈ S₂, z e) = ∏ e ∈ S₂, (z e) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun e _ => (sq (z e)).symm
    calc (∏ e ∈ A', z e) * (∏ e ∈ S₂, z e) * ((∏ e ∈ S₁ \ A', z e) * (∏ e ∈ S₂, z e)) *
          q ^ (CC (A' ∪ S₂) + CC ((S₁ \ A') ∪ S₂)) *
          (splitSign a b c d (A' ∪ S₂) ((S₁ \ A') ∪ S₂) : ℝ)
        = ((∏ e ∈ S₂, z e) * (∏ e ∈ S₂, z e)) * ((∏ e ∈ A', z e) * (∏ e ∈ S₁ \ A', z e)) *
          (q ^ (CC (A' ∪ S₂) + CC ((S₁ \ A') ∪ S₂)) *
          (splitSign a b c d (A' ∪ S₂) ((S₁ \ A') ∪ S₂) : ℝ)) := by ring
      _ = (∏ e ∈ S₂, (z e) ^ 2) * (∏ e ∈ S₁, z e) *
          (q ^ (CC (A' ∪ S₂) + CC ((S₁ \ A') ∪ S₂)) *
          (splitSign a b c d (A' ∪ S₂) ((S₁ \ A') ∪ S₂) : ℝ)) := by rw [hp1, hp2]

end CovBridge
end RC.Hub.Seven
