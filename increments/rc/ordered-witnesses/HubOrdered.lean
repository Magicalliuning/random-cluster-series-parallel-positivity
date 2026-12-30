import HubBridgeLaw

/-!
Fix the vertex order before sampling. A successful ordered witness
uses one subgraph on an initial segment for the first query and one
on the rest for the second. All the vertices of the first witness
must precede every vertex of the second, including the endpoints.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming connectivityEvent → CE
namespace RC.Ordered
open RC.Mirror (Conf Mode)
open RC.Bridge (left right link halves join full)
universe u
variable {V W : Type u}

/-- A strict total order on the given vertex type. -/
structure Order (V : Type u) where
  lt : V → V → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  total : ∀ x y, lt x y ∨ x = y ∨ lt y x

def anyOrder (V : Type u) [Fintype V] : Order V where
  lt x y := Fintype.equivFin V x < Fintype.equivFin V y
  irrefl _ := lt_irrefl _
  trans := lt_trans
  total x y := (lt_trichotomy (Fintype.equivFin V x) (Fintype.equivFin V y)).imp_right
    (Or.imp_left fun h => (Fintype.equivFin V).injective h)

def precedes (r : Order V) (s : Order W) : V ⊕ W → V ⊕ W → Prop
  | .inl i, .inl j => r.lt i j
  | .inr i, .inr j => s.lt j i
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False

def lay (r : Order V) (s : Order W) : Order (V ⊕ W) where
  lt := precedes r s
  irrefl
    | .inl i => r.irrefl i
    | .inr i => s.irrefl i
  trans := by
    intro x y z
    cases x <;> cases y <;> cases z <;> simp only [precedes] <;> try tauto
    · exact fun h k => r.trans h k
    · exact fun h k => s.trans k h
  total := by
    intro x y
    cases x <;> cases y <;> simp only [precedes,Sum.inl.injEq,Sum.inr.injEq] <;> try tauto
    · exact r.total _ _
    · exact (s.total _ _).imp_right (Or.imp_left Eq.symm)

def Inside (A : Conf V) (R : V → Prop) : Prop :=
  ∀ e ∈ A, ∀ x ∈ e, R x

def Route (A : Conf V) (a b : V) (R : V → Prop) : Prop :=
  R a ∧ R b ∧ ∃ F ⊆ A, CE a b F ∧ Inside F R

def Earlier (r : Order V) (a b c d : V) (A : Conf V) : Prop :=
  ∃ R S : V → Prop, Route A a b R ∧ Route A c d S ∧
    ∀ x y, R x → S y → r.lt x y

def Clash (r : Order V) (a b c d : V) (A : Conf V) : Prop :=
  CE a b A ∧ CE c d A ∧ ¬ Earlier r a b c d A

lemma Route.conn {A : Conf V} {a b : V} {R : V → Prop} (h : Route A a b R) :
    CE a b A := by
  obtain ⟨_,_,F,hs,he,_⟩ := h
  exact RC.Rank.inc_conn hs he

lemma Earlier.conn {r : Order V} {a b c d : V} {A : Conf V} (h : Earlier r a b c d A) :
    CE a b A ∧ CE c d A := by
  obtain ⟨_,_,h₁,h₂,_⟩ := h
  exact ⟨h₁.conn,h₂.conn⟩

lemma whole {A : Conf V} {a b : V} (h : CE a b A) :
    Route A a b (fun _ => True) :=
  ⟨trivial,trivial,A,Subset.refl _,h,fun _ _ _ _ => trivial⟩

lemma inside_map {F : Conf V} {R : V → Prop} (h : Inside F R) (e : V ↪ W)
    (S : W → Prop) (k : ∀ u, R u → S (e u)) : Inside (F.map e.sym2Map) S := by
  intro i hi x hx
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  induction j using Sym2.ind with
  | _ a b =>
    change x ∈ s(e a, e b) at hx
    rcases Sym2.mem_iff.mp hx with h₁|h₁
    · exact h₁ ▸ k a (h _ hj _ (by simp))
    · exact h₁ ▸ k b (h _ hj _ (by simp))

lemma route_map {A : Conf V} {B : Conf W} {R : V → Prop} {a b : V}
    (h : Route A a b R) (e : V ↪ W) (he : A.map e.sym2Map ⊆ B)
    (S : W → Prop) (k : ∀ u, R u → S (e u)) : Route B (e a) (e b) S := by
  obtain ⟨ha,hb,F,hs,hh,hi⟩ := h
  exact ⟨k _ ha,k _ hb,F.map e.sym2Map,(map_subset_map.mpr hs).trans he,
    RC.Mirror.map_conn hh e (Subset.refl _),inside_map hi e S k⟩

lemma join_sub (A : Conf V) (B : Conf W) (c d : V × W) (m : Mode) :
    halves A B ⊆ join m A B c d := by
  cases m <;> simp only [join,full] <;> intro e he <;> simp [he]

lemma local_both {A : Conf V} {B : Conf W} {a b : V} {i j : W}
    (r : Order V) (s : Order W) (c d : V × W) (m : Mode)
    (h : CE a b A) (k : CE i j B) :
    Earlier (lay r s) (.inl a) (.inl b) (.inr i) (.inr j) (join m A B c d) := by
  have hs := join_sub A B c d m
  refine ⟨Sum.elim (fun _ => True) (fun _ => False),Sum.elim (fun _ => False) (fun _ => True),
    route_map (whole h) Function.Embedding.inl (subset_union_left.trans hs) _ (fun _ _ => trivial),
    route_map (whole k) Function.Embedding.inr (subset_union_right.trans hs) _ (fun _ _ => trivial),?_⟩
  intro x y
  cases x <;> cases y <;> simp [lay,precedes]

end RC.Ordered
