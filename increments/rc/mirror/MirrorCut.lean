import Rank
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-! Two disjoint copies and the exact cost of one or two links between them. -/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation

namespace RC.Mirror
open Rank
abbrev Conf (V : Type*) := Finset (Sym2 V)
universe u
variable {V : Type u}

def left : Sym2 V ↪ Sym2 (V ⊕ V) := Function.Embedding.inl.sym2Map
def right : Sym2 V ↪ Sym2 (V ⊕ V) := Function.Embedding.inr.sym2Map
def link (x : V) : Sym2 (V ⊕ V) := s(Sum.inl x,Sum.inr x)
def halves (A B : Conf V) := A.map left ∪ B.map right
def full (A B : Conf V) (c d : V) := insert (link d) (insert (link c) (halves A B))

@[simp] lemma left_mk (x y : V) : left s(x,y) = s(Sum.inl x,Sum.inl y) := rfl
@[simp] lemma right_mk (x y : V) : right s(x,y) = s(Sum.inr x,Sum.inr y) := rfl
@[simp] lemma link_inj {c d : V} : link c = link d ↔ c = d := by simp [link]

lemma no_links (A B : Conf V) (x : V) : link x ∉ halves A B := by
  intro h
  rcases mem_union.mp h with h|h <;> obtain ⟨e,_,he⟩ := mem_map.mp h <;>
    induction e using Sym2.ind <;> simp [link] at he

lemma disjoint_maps (A B : Conf V) : Disjoint (A.map left) (B.map right) := by
  rw [disjoint_left]
  intro e he hf
  obtain ⟨i,_,rfl⟩ := mem_map.mp he
  obtain ⟨j,_,h⟩ := mem_map.mp hf
  induction i using Sym2.ind
  induction j using Sym2.ind
  simp at h

lemma map_conn {A : Conf V} {x y : V} (h : connectivityEvent x y A)
    {W : Type*} (e : V ↪ W) {B : Conf W} (hs : A.map e.sym2Map ⊆ B) :
    connectivityEvent (e x) (e y) B := by
  apply SimpleGraph.ConnectedComponent.exact
  refine walk_const (fun u => (spanningGraph B).connectedComponentMk (e u)) ?_ h
  intro u v hu
  exact SimpleGraph.ConnectedComponent.sound (mem_conn (hs (mem_map.mpr ⟨s(u,v),hu,rfl⟩)))

lemma on_halves {A B : Conf V} {T : Type*} (f : V ⊕ V → T)
    (hl : ∀ x y, connectivityEvent x y A → f (.inl x) = f (.inl y))
    (hr : ∀ x y, connectivityEvent x y B → f (.inr x) = f (.inr y)) :
    ∀ u v, s(u,v) ∈ halves A B → f u = f v := by
  intro u v h
  rcases mem_union.mp h with h|h
  · obtain ⟨e,he,heq⟩ := mem_map.mp h
    induction e using Sym2.ind with
    | _ i j =>
      rcases Sym2.eq_iff.mp (show s(Sum.inl i, Sum.inl j) = s(u,v) from heq) with
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hl i j (mem_conn he)
      · exact (hl i j (mem_conn he)).symm
  · obtain ⟨e,he,heq⟩ := mem_map.mp h
    induction e using Sym2.ind with
    | _ i j =>
      rcases Sym2.eq_iff.mp (show s(Sum.inr i, Sum.inr j) = s(u,v) from heq) with
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hr i j (mem_conn he)
      · exact (hr i j (mem_conn he)).symm

lemma halves_conn (A B : Conf V) (u v : V ⊕ V) :
    let f := Sum.map (spanningGraph A).connectedComponentMk (spanningGraph B).connectedComponentMk
    f u = f v ↔ connectivityEvent u v (halves A B) := by
  intro f
  have hh : ∀ x y, s(x,y) ∈ halves A B → f x = f y :=
    on_halves f (fun _ _ h => congrArg Sum.inl (SimpleGraph.ConnectedComponent.sound h))
      (fun _ _ h => congrArg Sum.inr (SimpleGraph.ConnectedComponent.sound h))
  refine ⟨?_,walk_const f hh⟩
  cases u <;> cases v <;> simp only [f, Sum.map_inl,Sum.map_inr,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq, false_implies]
  · intro h
    exact map_conn (SimpleGraph.ConnectedComponent.exact h) Function.Embedding.inl subset_union_left
  · intro h
    exact map_conn (SimpleGraph.ConnectedComponent.exact h) Function.Embedding.inr subset_union_right

lemma across (A B : Conf V) (c d : V) :
    connectivityEvent (Sum.inl d) (Sum.inr d) (insert (link c) (halves A B)) ↔
      connectivityEvent c d A ∧ connectivityEvent c d B := by
  constructor
  · intro h
    let f : V ⊕ V → (spanningGraph A).ConnectedComponent :=
      Sum.elim (spanningGraph A).connectedComponentMk (fun _ => (spanningGraph A).connectedComponentMk c)
    let g : V ⊕ V → (spanningGraph B).ConnectedComponent :=
      Sum.elim (fun _ => (spanningGraph B).connectedComponentMk c) (spanningGraph B).connectedComponentMk
    have hfg {T : Type u} (t : V ⊕ V → T) (ht : t (.inl c) = t (.inr c))
        (hl : ∀ x y, connectivityEvent x y A → t (.inl x) = t (.inl y))
        (hr : ∀ x y, connectivityEvent x y B → t (.inr x) = t (.inr y)) :
        t (.inl d) = t (.inr d) := by
      apply walk_const t _ h
      intro u v he
      rcases mem_insert.mp he with he | he
      · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ht
        · exact ht.symm
      exact on_halves t hl hr _ _ he
    exact ⟨SimpleGraph.ConnectedComponent.exact
      (hfg f rfl (fun _ _ h => SimpleGraph.ConnectedComponent.sound h) (fun _ _ _ => rfl)).symm,
      SimpleGraph.ConnectedComponent.exact
      (hfg g rfl (fun _ _ _ => rfl) (fun _ _ h => SimpleGraph.ConnectedComponent.sound h))⟩
  · rintro ⟨ha,hb⟩
    have hl := map_conn ha Function.Embedding.inl
      (B := insert (link c) (halves A B)) (subset_union_left.trans (subset_insert _ _))
    have hr := map_conn hb Function.Embedding.inr
      (B := insert (link c) (halves A B)) (subset_union_right.trans (subset_insert _ _))
    have hc : connectivityEvent (Sum.inl c) (Sum.inr c) (insert (link c) (halves A B)) :=
      mem_conn (mem_insert_self _ _)
    exact hl.symm.trans (hc.trans hr)

variable [Fintype V]
lemma k_split (A B : Conf V) :
    componentCount (halves A B) = componentCount A + componentCount B := by
  let : Finite (spanningGraph A).ConnectedComponent := Finite.of_surjective _ (components_onto A)
  let : Finite (spanningGraph B).ConnectedComponent := Finite.of_surjective _ (components_onto B)
  refine (count_class (halves A B) (Sum.map (spanningGraph A).connectedComponentMk
    (spanningGraph B).connectedComponentMk) ?_ (halves_conn A B)).trans Nat.card_sum
  rintro (i | i)
  · obtain ⟨x,rfl⟩ := components_onto A i
    exact ⟨.inl x,rfl⟩
  · obtain ⟨x,rfl⟩ := components_onto B i
    exact ⟨.inr x,rfl⟩

lemma k_one (A B : Conf V) (c : V) :
    componentCount (insert (link c) (halves A B)) + 1 = componentCount A + componentCount B := by
  have hne : ¬ connectivityEvent (.inl c) (.inr c) (halves A B) := by
    intro h; have hm := (halves_conn A B _ _).mpr h; simp at hm
  have h := count_insert (halves A B) (.inl c) (.inr c)
  rw [if_neg hne,k_split] at h
  exact h

lemma k_full (A B : Conf V) (c d : V) :
    componentCount (full A B c d) + 2 = componentCount A + componentCount B +
      if connectivityEvent c d A ∧ connectivityEvent c d B then 1 else 0 := by
  have h := count_insert (insert (link c) (halves A B)) (.inl d) (.inr d)
  rw [across] at h
  change componentCount (full A B c d) + _ = _ at h
  have h₁ := k_one A B c
  split at h <;> rename_i htest <;> simp [htest] <;> omega

end RC.Mirror
