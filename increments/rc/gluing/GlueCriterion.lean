import GlueGraph

/-!
An exact finite-graph criterion. The pieces of the two configurations do
not need to be coupled across replicas in this formulation. Keep a joint
boundary law across the pieces for each individual replica.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace RC.Glue
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

namespace Plan
variable {I J S T E X Y : Type*} [Fintype X] [Fintype Y] [Fintype S] [Fintype T]
variable {P : Plan I S E} {Q : Plan J T E} {A : Family X E} {B : Family Y E} {s : X → S} {t : Y → T}

lemma unit_law (hP : P.Exact A s) (i : I) (hi : P.ok i) :
    push (fun _ => ()) (P.state i) = fun _ => 1 := by
  obtain ⟨p,hp,h,_,_,_⟩ := hP.2 i hi
  funext u
  rw [h,successive]
  simpa only [push,Function.comp_apply,Subsingleton.elim () u,if_true] using hp.2

lemma parallel_ok (hP : P.Exact A s) (hQ : Q.Exact B t) (i : I) (j : J) :
    (parallel P Q).ok (i,j) ↔ P.ok i ∧ Q.ok j := by
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,
    (unit_law hP i h.1).trans (unit_law hQ j h.2).symm⟩⟩

lemma parallel_ent (hP : P.Exact A s) (i : I) (hi : P.ok i) (j : J) :
    (parallel P Q).ent (i,j) = P.ent i + Q.ent j := by
  simp [parallel,attach,unit_law hP i hi,entropy]

end Plan

namespace Cut
variable (C : Cut G)

lemma pair_combine (G : SimpleGraph V) (P Q : Test V) :
    combine (wholePiece G P) (wholePiece G Q) Prod.fst Prod.snd = pair G P Q := by
  unfold combine wholePiece pair
  congr 1
  funext z
  simp only
  ring

def pairPlan (P Q : Test V) := parallel (C.plan P) (C.plan Q)

theorem pair_exact {P Q : Test V} (hp : Visible C.D P) (hq : Visible C.D Q) :
    (C.pairPlan P Q).Exact (pair G P Q) ((C.frame P hp).root ∘ Prod.fst) := by
  rw [← pair_combine]
  exact parallel_exact (C.exact_plan P hp) (C.exact_plan Q hq)

def criterion (P Q : Test V) :=
  (C.pairPlan (only P Q) (only Q P)).Moves (C.pairPlan (both P Q) (neither P Q))

theorem criterion_iff {P Q : Test V} (hp : Visible C.D P) (hq : Visible C.D Q) :
    C.criterion P Q ↔ exchange G P Q := by
  have h₁ : Visible C.D (only P Q) := hp.filter hq (fun a b => a ∧ ¬ b)
  have h₂ : Visible C.D (only Q P) := hq.filter hp (fun a b => a ∧ ¬ b)
  have h₃ : Visible C.D (both P Q) := hp.filter hq And
  have h₄ : Visible C.D (neither P Q) := hp.filter hq (fun a b => ¬ a ∧ ¬ b)
  exact (Plan.transfer_iff (C.pair_exact h₁ h₂) (C.pair_exact h₃ h₄)).symm

theorem marked_iff {a b c d : V} (ha : a ∈ C.D) (hb : b ∈ C.D) (hc : c ∈ C.D) (hd : d ∈ C.D) :
    C.criterion (CE a b) (CE c d) ↔
      ∀ q : ℝ, 0 < q → q < 1 → ∀ z, (∀ e ∈ G.edgeSet, 0 < z e) →
        CorrelationInequality G q z a b c d := by
  rw [C.criterion_iff (visible_test ha hb) (visible_test hc hd), graph_iff]

theorem adverse {a b c d : V} (ha : a ∈ C.D) (hb : b ∈ C.D) (hc : c ∈ C.D) (hd : d ∈ C.D)
    (h : ¬ C.criterion (CE a b) (CE c d)) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ z, (∀ e ∈ G.edgeSet, 0 < z e) ∧
      ¬ CorrelationInequality G q z a b c d := by
  rw [C.marked_iff ha hb hc hd] at h
  push Not at h
  exact h

def bag (A : Cfg V) (M : Finset V) := M ∪ univ.filter fun x => ∃ y, s(x,y) ∈ A

lemma bag_ok (A : Cfg V) (M : Finset V) : Inside (bag A M) A := by
  intro x y he
  exact ⟨mem_union_right _ (mem_filter.mpr ⟨mem_univ _,y,he⟩),
    mem_union_right _ (mem_filter.mpr ⟨mem_univ _,x,by rwa [Sym2.eq_swap]⟩)⟩

def fromSet (G : SimpleGraph V) (M : Finset V) (P : Cfg V) (hp : P ⊆ G.edgeFinset) : Cut G where
  P := P
  Q := G.edgeFinset \ P
  disjoint := disjoint_sdiff_self_right
  whole := by rw [union_comm,sdiff_union_of_subset hp]
  L := bag P M
  R := bag (G.edgeFinset \ P) M
  left := bag_ok _ _
  right := bag_ok _ _

theorem contains_marks (M : Finset V) {P : Cfg V} (hp : P ⊆ G.edgeFinset) :
    M ⊆ (fromSet G M P hp).D :=
  subset_inter subset_union_left subset_union_left

end Cut

/-- It suffices and is necessary to find just one equal or near-equal
partition of the edges with the local table property, for each marked
graph. The partition may be chosen without seeing any weights. -/
def BalancedTest : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (a b c d : V),
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∃ P : Cfg V, ∃ hp : P ⊆ G.edgeFinset, P.card = G.edgeFinset.card / 2 ∧
        (Cut.fromSet G {a,b,c,d} P hp).criterion (CE a b) (CE c d)

universe u

theorem balanced_iff : Target.{u} ↔ BalancedTest.{u} := by
  rw [original_iff]
  constructor
  · intro h W _ K a b c d ab ac ad bc bd cd
    obtain ⟨P,hp,hsize⟩ := exists_subset_card_eq (s := K.edgeFinset) (Nat.div_le_self _ 2)
    refine ⟨P,hp,hsize,?_⟩
    have hM := Cut.contains_marks {a,b,c,d} hp
    apply (Cut.criterion_iff _ (visible_test (hM (by simp)) (hM (by simp)))
      (visible_test (hM (by simp)) (hM (by simp)))).mpr
    exact h W K a b c d ab ac ad bc bd cd
  · intro h W _ K a b c d ab ac ad bc bd cd
    obtain ⟨P,hp,_,ht⟩ := h W K a b c d ab ac ad bc bd cd
    have hM := Cut.contains_marks {a,b,c,d} hp
    exact (Cut.criterion_iff _ (visible_test (hM (by simp)) (hM (by simp)))
      (visible_test (hM (by simp)) (hM (by simp)))).mp ht

end RC.Glue
