import HubTripleSelect
import HubPeel

/-!
An unconditional class of arbitrary order. Every component of the
unmarked graph that contains a two-edge path on three distinct vertices
must miss a mark. Components of orders one and two need not miss any.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Hub.Triple
open RC.Hub.Support
variable {V : Type*} [Fintype V]

def SparseInterior (E : Ed V) (a : Quad V) : Prop :=
  ∀ u, InternalTriple E a u → Light E a u

omit [Fintype V] in
lemma no_triple_after {E : Ed V} {a : Quad V} (h : SparseInterior E a) :
    ∀ u, ¬ InternalTriple (reduced E a) a u := by
  intro u hu
  have hh := h u (triple_mono (reduced_sub _ _) hu)
  obtain ⟨_,v,_,_,_,_,_,_,he,_⟩ := hu
  exact ((reduced_pair _ _ _ _).mp he).2.1 hh

lemma only_marks (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1)
    (hl : ∀ x, s(x,x) ∉ E) (hz : ∀ e ∈ E, 0 ≤ z e)
    (he : ∀ x y, s(x,y) ∈ E → x ∈ Set.range a ∧ y ∈ Set.range a) :
    0 ≤ (baseLaw E z q a).cov := by
  by_contra hbad
  have hb := remove_bad (E := E) (z := z) (a := a) ⟨ha,hbad⟩ hq hq' hz hl
  obtain ⟨x,hx⟩ := bad_incident hb 0
  simp only [removeDirect,mem_filter] at hx
  obtain ⟨j,hj⟩ := (he _ _ hx.1).2
  exact hx.2 0 j (by rw [hj])

theorem sparse_interior_cov (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1)
    (hl : ∀ x, s(x,x) ∉ E) (hz : ∀ e ∈ E, 0 ≤ z e)
    (h : SparseInterior E a) :
    0 ≤ (baseLaw E z q a).cov := by
  let D := reduced E a
  have hd : D ⊆ E := reduced_sub _ _
  have hn : ∀ u, ¬ InternalTriple D a u := no_triple_after h
  refine restore_reduced E z q a ha hq hq' hz ?_ E (Subset.refl _) hd
  apply restore_small D z q a ha hq hq'
    (fun x hx => hl _ (hd hx)) (fun e he => hz e (hd he))
  have hsub : induced D (keepVerts D a) ⊆ E := sub_induced.trans hd
  apply only_marks _ z q a ha hq hq' (fun x hx => hl _ (hsub hx))
    (fun e he => hz e (hsub he))
  have hh (x : V) (hx : x ∈ keepVerts D a) : x ∈ Set.range a := by
    simp only [keepVerts,activeInterior,mem_union,mem_image,mem_filter] at hx
    rcases hx with ⟨i,_,hi⟩|⟨_,hi⟩
    · exact ⟨i,hi⟩
    · exact absurd hi (hn x)
  intro x y he
  exact ⟨hh x (endpoints he).1,hh y (endpoints he).2⟩

theorem sparse_interior_correlation (G : SimpleGraph V) (z : Sym2 V → ℝ) (q : ℝ)
    (a : Quad V) (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ G.edgeSet, 0 < z e) (h : SparseInterior G.edgeFinset a) :
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3) := by
  rw [graph_iff]
  exact sparse_interior_cov _ z q a ha hq hq'
    (fun x hx => G.loopless.irrefl x (SimpleGraph.mem_edgeFinset.mp hx))
    (fun e he => (hz e (SimpleGraph.mem_edgeFinset.mp he)).le) h

end RC.Hub.Triple
