import HubTripleCore
import MirrorReduction

/-!
The two-link mirror of a graph with four contacts joins all active
unmarked components together. This uses the same two finite activities
as the mirror calculation. Isolated vertices are harmless.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Hub.Single
open RC.Hub.Triple
open RC.Mirror
variable {V : Type*}

def Touched (E : Ed V) (S : Set V) := ∃ x ∈ S, ∃ y, s(x,y) ∈ E

def Ports (E : Ed V) (a : Quad V) :=
  ∀ i, ∃ x, Unmarked a x ∧ s(a i,x) ∈ E

structure Ready (E : Ed V) (a : Quad V) : Prop where
  distinct : Function.Injective a
  direct : NoMarkEdges E a
  contacts : FourContact E a
  ports : Ports E a

/-- A common unmarked vertex in every active union of unmarked components. -/
def OnePart (E : Ed V) (a : Quad V) : Prop :=
  ∃ u, Unmarked a u ∧ (∃ v, s(u,v) ∈ E) ∧ ∀ S, Piece E a S → Touched E S → u ∈ S

def side : Bool → V → V ⊕ V
  | false => Sum.inl
  | true => Sum.inr

def project : V ⊕ V → V := Sum.elim id id

def twinMarks (a : Quad V) : Quad (V ⊕ V) :=
  ![Sum.inl (a 0),Sum.inl (a 1),Sum.inr (a 0),Sum.inr (a 1)]

def twinEdges (E : Ed V) (a : Quad V) := full E E (a 2) (a 3)

@[simp] lemma project_side (b : Bool) (x : V) : project (side b x) = x := by
  cases b <;> rfl

lemma side_edge {E : Ed V} {x y : V} (he : s(x,y) ∈ E) (a : Quad V) (b : Bool) :
    s(side b x,side b y) ∈ twinEdges E a := by
  apply mem_insert_of_mem
  apply mem_insert_of_mem
  cases b
  · exact mem_union_left _ (mem_map.mpr ⟨_,he,rfl⟩)
  · exact mem_union_right _ (mem_map.mpr ⟨_,he,rfl⟩)

lemma side_free (a : Quad V) (b : Bool) (x : V) :
    Unmarked (twinMarks a) (side b x) ↔ a 0 ≠ x ∧ a 1 ≠ x := by
  constructor
  · intro h
    cases b
    · exact ⟨fun he => h 0 (congrArg Sum.inl he),fun he => h 1 (congrArg Sum.inl he)⟩
    · exact ⟨fun he => h 2 (congrArg Sum.inr he),fun he => h 3 (congrArg Sum.inr he)⟩
  rintro ⟨h0,h1⟩ i
  cases b <;> fin_cases i <;> simp [side,twinMarks,h0,h1]

lemma projects (E : Ed V) (a : Quad V) {x y : V ⊕ V} (he : s(x,y) ∈ twinEdges E a) :
    s(project x,project y) ∈ E ∨ project x = a 2 ∨ project x = a 3 := by
  rcases mem_insert.mp he with hl|he
  · right;right
    rcases Sym2.eq_iff.mp hl with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> rfl
  rcases mem_insert.mp he with hl|he
  · right;left
    rcases Sym2.eq_iff.mp hl with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> rfl
  left
  rcases mem_union.mp he with he|he
  · obtain ⟨i,hi,hh⟩ := mem_map.mp he
    induction i using Sym2.ind with
    | _ u v =>
      rcases Sym2.eq_iff.mp hh.symm with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
      · exact hi
      · exact (show s(v,u) ∈ E by rwa [Sym2.eq_swap])
  obtain ⟨i,hi,hh⟩ := mem_map.mp he
  induction i using Sym2.ind with
  | _ u v =>
    rcases Sym2.eq_iff.mp hh.symm with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
    · exact hi
    · exact (show s(v,u) ∈ E by rwa [Sym2.eq_swap])

lemma projected_tip (a : Quad V) (i : Fin 4) :
    ∃ j : Fin 4, (j = 0 ∨ j = 1) ∧ project (twinMarks a i) = a j := by
  fin_cases i
  · exact ⟨0,.inl rfl,rfl⟩
  · exact ⟨1,.inr rfl,rfl⟩
  · exact ⟨0,.inl rfl,rfl⟩
  · exact ⟨1,.inr rfl,rfl⟩

lemma twin_direct {E : Ed V} {a : Quad V} (h : Ready E a) :
    NoMarkEdges (twinEdges E a) (twinMarks a) := by
  intro i j he
  obtain ⟨u,hu,hui⟩ := projected_tip a i
  obtain ⟨v,_,hvj⟩ := projected_tip a j
  have hm := projects E a he
  rw [hui,hvj] at hm
  rcases hm with hm|hm|hm
  · exact h.direct u v hm
  · rcases hu with rfl|rfl <;> exact absurd (h.distinct hm) (by decide)
  · rcases hu with rfl|rfl <;> exact absurd (h.distinct hm) (by decide)

lemma twin_unique {a : Quad V} (h : Function.Injective a) : Function.Injective (twinMarks a) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [twinMarks,h.eq_iff]

def localSet (S : Set (V ⊕ V)) (a : Quad V) (b : Bool) : Set V :=
  {x | side b x ∈ S ∧ Unmarked a x}

lemma follows {K : Ed V} {a : Quad V} {T : Set V} (p : Piece K a T)
    {x y : V} (hx : x ∈ T) (hy : Unmarked a y) (he : s(x,y) ∈ K) : y ∈ T := by
  rcases p.closes x hx y he with h|⟨i,hi⟩
  · exact h
  · exact absurd hi (hy i)

variable {E : Ed V} {a : Quad V} {S : Set (V ⊕ V)}

lemma local_piece (p : Piece (twinEdges E a) (twinMarks a) S) (b : Bool) :
    Piece E a (localSet S a b) := by
  refine ⟨fun _ hx => hx.2,?_⟩
  intro x hx y he
  by_cases hy : y ∈ Set.range a
  · exact Or.inr hy
  have hu : Unmarked a y := fun i hi => hy ⟨i,hi⟩
  exact .inl ⟨follows p hx.1 ((side_free a b y).mpr ⟨hu 0,hu 1⟩) (side_edge he a b),hu⟩

lemma all_hits (h : Ready E a) (p : Piece (twinEdges E a) (twinMarks a) S)
    {b : Bool} (ht : Touched E (localSet S a b)) (i : Fin 4) :
    ∃ u ∈ localSet S a b, s(a i,u) ∈ E := by
  by_contra! hn
  obtain ⟨x,hx,y,he⟩ := ht
  exact h.contacts _ (local_piece p b) ⟨i,hn⟩ x hx y he

lemma tip_free (h : Ready E a) (b : Bool) (i : Fin 4) (hi : i = 2 ∨ i = 3) :
    Unmarked (twinMarks a) (side b (a i)) := by
  rw [side_free]
  rcases hi with rfl|rfl <;> exact ⟨h.distinct.ne (by decide),h.distinct.ne (by decide)⟩

lemma from_tip (h : Ready E a) (p : Piece (twinEdges E a) (twinMarks a) S)
    (b : Bool) (i : Fin 4) (hi : side b (a i) ∈ S) : Touched E (localSet S a b) := by
  obtain ⟨x,hx,he⟩ := h.ports i
  have hu := follows p hi ((side_free _ b x).mpr ⟨hx 0,hx 1⟩) (side_edge he _ _)
  exact ⟨x,⟨hu,hx⟩,a i,by rwa [Sym2.eq_swap]⟩

lemma reaches_side (h : Ready E a) (p : Piece (twinEdges E a) (twinMarks a) S)
    (ht : Touched (twinEdges E a) S) : ∃ b, Touched E (localSet S a b) := by
  obtain ⟨x,hx,y,he⟩ := ht
  obtain ⟨b,u,hu⟩ : ∃ (b : Bool) (u : V), side b u = x := by
    cases x with
    | inl u => exact ⟨false,u,rfl⟩
    | inr u => exact ⟨true,u,rfl⟩
  subst x
  have hp := projects E a he
  rw [project_side] at hp
  refine ⟨b,?_⟩
  by_cases hm : u ∈ Set.range a
  · obtain ⟨i,hi⟩ := hm
    rw [← hi] at hx
    exact from_tip h p b i hx
  rcases hp with hh|hh|hh
  · exact ⟨u,⟨hx,fun j hj => hm ⟨j,hj⟩⟩,_,hh⟩
  · exact absurd (show u ∈ Set.range a from ⟨2,hh.symm⟩) hm
  · exact absurd (show u ∈ Set.range a from ⟨3,hh.symm⟩) hm

lemma both_sides (h : Ready E a) (p : Piece (twinEdges E a) (twinMarks a) S)
    (ht : Touched (twinEdges E a) S) :
    ∀ b, Touched E (localSet S a b) := by
  obtain ⟨b,hb⟩ := reaches_side h p ht
  obtain ⟨u,hu,he⟩ := all_hits h p hb 2
  have hx : side b (a 2) ∈ S :=
    follows p hu.1 (tip_free h b 2 (.inl rfl)) (side_edge (by rwa [Sym2.eq_swap]) a b)
  have hlink : s(side b (a 2),side (!b) (a 2)) ∈ twinEdges E a := by
    cases b
    · exact mem_insert_of_mem (mem_insert_self _ _)
    · rw [Sym2.eq_swap]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hy := follows p hx (tip_free h (!b) 2 (.inl rfl)) hlink
  intro b'
  by_cases heq : b' = b
  · exact heq.symm ▸ hb
  have heq' : b' = !b := by cases b <;> cases b' <;> simp_all only [Bool.not_true,Bool.not_false]
  exact heq'.symm ▸ from_tip h p (!b) 2 hy

lemma touches_twin (h : Ready E a) (p : Piece (twinEdges E a) (twinMarks a) S)
    (ht : Touched (twinEdges E a) S) (i : Fin 4) :
    ∃ x ∈ S, s(twinMarks a i,x) ∈ twinEdges E a := by
  have pick (b : Bool) (j : Fin 4) : ∃ x ∈ S, s(side b (a j),x) ∈ twinEdges E a := by
    obtain ⟨y,hy,he⟩ := all_hits h p (both_sides h p ht b) j
    exact ⟨_,hy.1,side_edge he a b⟩
  fin_cases i
  · exact pick false 0
  · exact pick false 1
  · exact pick true 0
  · exact pick true 1

lemma twin_one (h : Ready E a) : OnePart (twinEdges E a) (twinMarks a) := by
  refine ⟨side false (a 2),tip_free h false 2 (.inl rfl),⟨side true (a 2),?_⟩,?_⟩
  · exact mem_insert_of_mem (mem_insert_self _ _)
  intro S p ht
  obtain ⟨u,hu,he⟩ := all_hits h p (both_sides h p ht false) 2
  exact follows p hu.1 (tip_free h false 2 (.inl rfl)) (side_edge (by rwa [Sym2.eq_swap]) a false)

lemma twin_ready (h : Ready E a) : Ready (twinEdges E a) (twinMarks a) := by
  refine ⟨twin_unique h.distinct,twin_direct h,?_,?_⟩
  · intro S p m u hu v hv
    obtain ⟨i,hi⟩ := m
    obtain ⟨x,hx,he⟩ := touches_twin h p ⟨u,hu,v,hv⟩ i
    exact hi x hx he
  intro i
  have pick (b : Bool) (j : Fin 4) : ∃ x, Unmarked (twinMarks a) x ∧
      s(side b (a j),x) ∈ twinEdges E a := by
    obtain ⟨x,hx,he⟩ := h.ports j
    exact ⟨_,(side_free a b x).mpr ⟨hx 0,hx 1⟩,side_edge he a b⟩
  fin_cases i
  · exact pick false 0
  · exact pick false 1
  · exact pick true 0
  · exact pick true 1

end RC.Hub.Single
