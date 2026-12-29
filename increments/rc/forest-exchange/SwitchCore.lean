import Rank
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
An ordered list of directed extra edges completing a forest to a tree.
The component counts and elementary cut argument follow @0thomas, R2
(Left to Solve #351913). Extra edges here are allowed to meet, and may
even repeat. A repeated edge cannot occur in a successful completion.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Switch
open RC.Rank
abbrev Edges (V : Type*) := Finset (Sym2 V)
abbrev Port (V : Type*) := V × V
abbrev Ports (V : Type*) (k : ℕ) := Fin k → Port V

variable {V : Type*} {k : ℕ}

def edge (p : Port V) : Sym2 V := s(p.1,p.2)
def add (F : Edges V) (p : Port V) : Edges V := insert (edge p) F
def extend (F : Edges V) (P : Ports V k) : Edges V :=
  F ∪ univ.image (fun i => edge (P i))
def orient (e : Sym2 V) : Port V := Classical.choose (show ∃ p : Port V, edge p = e by
  induction e using Sym2.ind with | _ a b => exact ⟨(a,b),rfl⟩)
lemma edge_orient (e : Sym2 V) : edge (orient e) = e := Classical.choose_spec
  (show ∃ p : Port V, edge p = e by
    induction e using Sym2.ind with | _ a b => exact ⟨(a,b),rfl⟩)

lemma mem_extend {F : Edges V} {P : Ports V k} {e : Sym2 V} :
    e ∈ extend F P ↔ e ∈ F ∨ ∃ i, edge (P i) = e := by simp [extend]
lemma base_sub (F : Edges V) (P : Ports V k) : F ⊆ extend F P := subset_union_left
lemma probe_mem (F : Edges V) (P : Ports V k) (i : Fin k) :
    edge (P i) ∈ extend F P := mem_extend.mpr (.inr ⟨i,rfl⟩)
lemma extend_zero (F : Edges V) (P : Ports V 0) : extend F P = F := by simp [extend]
lemma extend_cons (F : Edges V) (P : Ports V k) (p : Port V) :
    extend F (Fin.cons p P) = add (extend F P) p := by
  ext e
  simp only [add,mem_insert,mem_extend,Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ]
  grind
lemma extend_add (F : Edges V) (P : Ports V k) (p : Port V) :
    extend (add F p) P = add (extend F P) p := by simp [extend,add]
lemma erase_cons {F : Edges V} {e : Sym2 V} (he : e ∈ F) (P : Ports V k) :
    extend (F.erase e) (Fin.cons (orient e) P) = extend F P := by
  rw [extend_cons,← extend_add,add,edge_orient,insert_erase he]

variable [Finite V]

def Tree (A : Edges V) : Prop := A.card + 1 = Nat.card V ∧ componentCount A = 1
def Forest (A : Edges V) : Prop := A.card + componentCount A = Nat.card V
def Completes (F : Edges V) (P : Ports V k) : Prop :=
  F.card + k + 1 = Nat.card V ∧ componentCount (extend F P) = 1

lemma k_empty : componentCount (∅ : Edges V) = Nat.card V := by
  refine count_class ∅ id Function.surjective_id ?_
  intro x y
  constructor
  · intro h; change x = y at h; subst y; exact SimpleGraph.Reachable.rfl
  · exact walk_const id (by simp)

lemma rank_le (F : Edges V) : Nat.card V ≤ F.card + componentCount F := by
  induction F using Finset.induction_on with
  | empty => simp [k_empty]
  | @insert e F he ih =>
    rw [card_insert_of_notMem he]
    induction e using Sym2.ind with
    | _ u v =>
      have h := count_insert F u v
      split at h <;> omega

lemma count_add (F : Edges V) (p : Port V) :
    componentCount (add F p) + (if connectivityEvent p.1 p.2 F then 0 else 1) =
      componentCount F := count_insert F p.1 p.2

lemma rank_loss (F : Edges V) (P : Ports V k) :
    componentCount F ≤ componentCount (extend F P) + k := by
  induction k with
  | zero => rw [extend_zero, Nat.add_zero]
  | succ k ih =>
    obtain ⟨p,Q,rfl⟩ := Fin.exists_cons P
    rw [extend_cons]
    have h := count_add (extend F Q) p
    have h' := ih Q
    split at h <;> omega

lemma erase_iff {F : Edges V} {e : Sym2 V} (he : e ∈ F) (P : Ports V k) :
    Completes (F.erase e) (Fin.cons (orient e) P) ↔ Completes F P := by
  rw [Completes,Completes,erase_cons he,card_erase_of_mem he]
  have := card_pos.mpr (show F.Nonempty from ⟨e,he⟩)
  omega

variable {F : Edges V} {P : Ports V k}
lemma Completes.count (h : Completes F P) : componentCount F = k+1 := by
  obtain ⟨h,h'⟩ := h
  have := rank_loss F P
  have := rank_le F
  omega

lemma Completes.forest (h : Completes F P) : Forest F := by
  rw [Forest,h.count,← Nat.add_assoc]
  exact h.1

lemma Completes.cards (h : Completes F P) :
    (extend F P).card = F.card + k := by
  have hl := rank_le (extend F P)
  rw [h.2,← h.1] at hl
  have hh := card_union_le F (univ.image (fun i => edge (P i)))
  have hh' : (univ.image (fun i => edge (P i))).card ≤ k := by
    simpa using card_image_le (s := (univ : Finset (Fin k))) (f := fun i => edge (P i))
  unfold extend at hl ⊢
  omega

lemma Completes.tree (h : Completes F P) : Tree (extend F P) :=
  ⟨by rw [h.cards]; exact h.1,h.2⟩

lemma Completes.disj (h : Completes F P) :
    Disjoint F (univ.image fun i => edge (P i)) := by
  have hh := card_union_add_card_inter F (univ.image fun i => edge (P i))
  have hh' := card_image_le (s := (univ : Finset (Fin k))) (f := fun i => edge (P i))
  rw [card_univ,Fintype.card_fin] at hh'
  have hc := h.cards
  unfold extend at hc
  apply disjoint_iff_inter_eq_empty.mpr
  apply card_eq_zero.mp
  omega

lemma Completes.inj (h : Completes F P) : Function.Injective (fun i => edge (P i)) := by
  have hh := card_union_of_disjoint h.disj
  have hi := h.cards
  unfold extend at hi
  have he : (univ.image (fun i => edge (P i))).card = (univ : Finset (Fin k)).card := by
    rw [card_univ,Fintype.card_fin]; omega
  exact Set.injOn_univ.mp (by simpa only [coe_univ] using card_image_iff.mp he)

lemma count_pos (F : Edges V) [Nonempty V] : 0 < componentCount F := by
  let : Finite (spanningGraph F).ConnectedComponent := Finite.of_surjective _ (components_onto F)
  let : Nonempty (spanningGraph F).ConnectedComponent :=
    ⟨(spanningGraph F).connectedComponentMk (Classical.arbitrary _)⟩
  exact Nat.card_pos

lemma conn_of_one (h : componentCount F = 1) (a b : V) : connectivityEvent a b F := by
  by_contra hn
  have ht := count_insert F a b
  rw [if_neg hn] at ht
  let : Nonempty V := ⟨a⟩
  have := count_pos (insert s(a,b) F)
  omega

lemma one_of_conn [Nonempty V] (h : ∀ a b, connectivityEvent a b F) : componentCount F = 1 := by
  have hc : componentCount F = Nat.card Unit := by
    apply count_class F (fun _ => ())
    · exact fun _ => ⟨Classical.arbitrary V,rfl⟩
    · exact fun a b => ⟨fun _ => h a b,fun _ => rfl⟩
  simpa using hc

lemma Tree.separates (h : Tree F) (p : Port V) (he : edge p ∈ F) :
    ¬ connectivityEvent p.1 p.2 (F.erase (edge p)) := by
  intro h'
  have ht := count_insert (F.erase (edge p)) p.1 p.2
  rw [if_pos h'] at ht
  change componentCount (insert (edge p) _) + 0 = _ at ht
  rw [insert_erase he] at ht
  have hw := rank_le (F.erase (edge p))
  have hx := card_erase_lt_of_mem he
  obtain ⟨hf,hf'⟩ := h
  omega

end RC.Switch
