import HubPeel
import HubActiveCore

/-!
Testing only the order that remains after peeling. In particular the
bound can be smaller than the number of vertices that are incident to an
edge, even after isolated stars and two-vertex components are removed.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Hub.Support
universe u
variable {V : Type u} [Fintype V]

lemma bad_graph_exceeds {q : ℝ} {z : Sym2 V → ℝ} (H : SimpleGraph V) {b : Quad V}
    {N M : ℕ} (h : Bad H.edgeFinset z q b) (hq : 0 < q) (hw : ∀ e ∈ H.edgeSet, 0 < z e)
    (hM : H.edgeFinset.card ≤ M) (ht : Bounded.{u} q N M)
    (S : Finset V) (hS : ∀ x y, s(x,y) ∈ H.edgeFinset → x ∈ S ∧ y ∈ S) :
    N < S.card := by
  by_contra! hc
  have hm (i : Fin 4) : b i ∈ S := by
    obtain ⟨x,hx⟩ := bad_incident h i
    exact (hS _ _ hx).1
  let b' : Quad ↥(S : Set V) := fun i => ⟨b i,hm i⟩
  have hb : Function.Injective b' := fun _ _ he => h.1 (congrArg Subtype.val he)
  have hbnd := ht ↥(S : Set V) (H.induce (S : Set V)) (z ∘ Sym2.map Subtype.val) b'
    ((Fintype.card_coe S).le.trans hc)
    ((induce_card H S).trans hM) (induce_activity H S z hw) hb
  rw [graph_iff] at hbnd
  have heq := shifted_cov (Subtype.val : ↥(S : Set V) → V) Subtype.val_injective
    (H.induce (S : Set V)).edgeFinset z q b'
  rw [induce_edges H S hS] at heq
  apply h.2
  apply nonneg_of_mul_nonneg_right _ (show 0 < (q ^ Fintype.card ↥(S : Set V)) ^ 2 by positivity)
  exact heq.symm ▸ mul_nonneg (sq_nonneg _) hbnd

theorem bad_exceeds {q : ℝ} {z : Sym2 V → ℝ} {K : Ed V} {b : Quad V}
    {N M : ℕ} (h : Bad K z q b) (hq : 0 < q) (hz : ∀ e ∈ K, 0 < z e)
    (hl : ∀ x, s(x,x) ∉ K) (hM : K.card ≤ M) (ht : Bounded.{u} q N M)
    (S : Finset V) (hS : ∀ x y, s(x,y) ∈ K → x ∈ S ∧ y ∈ S) :
    N < S.card := by
  let H := SimpleGraph.fromEdgeSet (K : Set (Sym2 V))
  have hH : ∀ inst : Fintype H.edgeSet, @SimpleGraph.edgeFinset V H inst = K :=
    fun inst => @fromEdgeSet_edgeFinset_eq V K hl inst
  refine bad_graph_exceeds (b := b) (z := z) H ?_ hq ?_ ?_ ht S ?_
  · rw [hH _]; exact h
  · intro e he
    exact hz e (hH _ ▸ SimpleGraph.mem_edgeFinset.mpr he)
  · rw [hH _];exact hM
  · rw [hH _];exact hS

def widthSet (E : Ed V) (a : Quad V) (r : ℕ) :=
  surviving (rounds (firstGraph E a) r)

/-- Iterate pruning as far as desired. The testing budget on edge
counts may also be reduced to the number left at that particular round. -/
theorem by_width (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ) (a : Quad V)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (ha : Function.Injective a) (r N M : ℕ)
    (hN : (widthSet G.edgeFinset a r).card ≤ N)
    (hM : (rounds (firstGraph G.edgeFinset a) r).card ≤ M)
    (ht : Bounded.{u} q N M) :
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3) := by
  rw [graph_iff]
  by_contra hbad
  have hl : ∀ v, s(v,v) ∉ G.edgeFinset :=
    fun v hv => G.loopless.irrefl v (SimpleGraph.mem_edgeFinset.mp hv)
  obtain ⟨K,hK,b,hb,_,hr⟩ := peeled_bad (E := G.edgeFinset) (z := z) (a := a) ⟨ha,hbad⟩
    hq hq' (fun e he => (hz e (SimpleGraph.mem_edgeFinset.mp he)).le) hl
  exact hN.not_gt (bad_exceeds hb hq (fun e he => hz e (SimpleGraph.mem_edgeFinset.mp (hK he)))
    (fun x hx => hl x (hK hx)) ((card_le_card (hr r)).trans hM) ht _
    (fun _ _ he => endpoints (hr (r+1) he)))

theorem six_width (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ) (a : Quad V)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (ha : Function.Injective a) (r : ℕ)
    (hN : (widthSet G.edgeFinset a r).card ≤ 6) :
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3) := by
  apply by_width G q z a hq hq' hz ha r 6 _ hN le_rfl
  intro W _ H w b hn _ hw hb
  exact six_vertex_correlation H hn q w hq hq' hw (b 0) (b 1) (b 2) (b 3)
    (hb.ne (by decide)) (hb.ne (by decide)) (hb.ne (by decide))
    (hb.ne (by decide)) (hb.ne (by decide)) (hb.ne (by decide))

/-- A vertex retained for the first pruning round is either in the
active interior or is one of the marks. -/
lemma first_mem {E : Ed V} {a : Quad V} {x y : V} (he : s(x,y) ∈ firstGraph E a) :
    x ∈ keepVerts E a ∧ y ∈ keepVerts E a ∧ s(x,y) ∈ E ∧
    (∀ i j, s(x,y) ≠ s(a i,a j)) := by
  simp only [firstGraph, removeDirect, mem_filter] at he
  obtain ⟨hx,hy⟩ := endpoints he.1
  exact ⟨hx,hy,sub_induced he.1,he.2⟩

lemma width_zero_le (E : Ed V) (a : Quad V) : widthSet E a 0 ⊆ keepVerts E a := by
  intro v hv
  change v ∈ surviving (firstGraph E a) at hv
  simp only [surviving,mem_filter] at hv
  obtain ⟨x,_,_,hx,_⟩ := hv.2
  exact (first_mem hx).1

lemma mark_neighbor {E : Ed V} {a : Quad V} {i : Fin 4} {x : V}
    (h : s(a i,x) ∈ firstGraph E a) :
    x ∈ activeInterior E a ∧ Unmarked a x ∧ s(a i,x) ∈ E := by
  obtain ⟨_,hx,he,hn⟩ := first_mem h
  have hu : Unmarked a x := by
    intro j hj
    exact hn i j (by rw [hj])
  refine ⟨?_,hu,he⟩
  rcases mem_union.mp hx with hm|hm
  · obtain ⟨j,_,hj⟩ := mem_image.mp hm
    exact absurd hj (hu j)
  exact hm

/-- One mark with at most one active neighbour saves a vertex. All six
possible edges among the original marks are unrestricted. -/
theorem save_one (E : Ed V) (a : Quad V) (ha : Function.Injective a)
    (i : Fin 4) (hthin : ∀ x y, x ∈ activeInterior E a → y ∈ activeInterior E a →
      s(a i,x) ∈ E → s(a i,y) ∈ E → x = y) :
    (widthSet E a 0).card ≤ 3 + (activeInterior E a).card := by
  have hs : widthSet E a 0 ⊂ keepVerts E a := by
    refine (ssubset_iff_of_subset (width_zero_le _ _)).mpr ⟨a i,contains E a i,?_⟩
    intro hi
    change a i ∈ surviving (firstGraph E a) at hi
    simp only [surviving,mem_filter] at hi
    obtain ⟨x,y,hxy,hx,hy⟩ := hi.2
    exact hxy (hthin x y (mark_neighbor hx).1 (mark_neighbor hy).1
      (mark_neighbor hx).2.2 (mark_neighbor hy).2.2)
  have hlt := card_lt_card hs
  rw [keep_card _ _ ha] at hlt
  omega

end RC.Hub.Support
