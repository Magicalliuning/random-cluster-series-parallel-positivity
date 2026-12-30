import HubTripleSparse

/-!
One mark with a single external neighbour. This includes the original
four query endpoints in Heng Guo's counterexample to *edge* negative
correlation (Hexagon 2611.01368v1, (1.4)). The events here are vertex
connections. The distinction also applies after deleting either or
both of the two tested edges.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Hub.Triple
open RC.Hub.Support
variable {V : Type*} [Fintype V]

/-- Only the fourth mark is special, up to the symmetries of the tests.
The auxiliary component hypothesis is applied after moving it to v. -/
theorem apex (G : SimpleGraph V) (z : Sym2 V → ℝ) (q : ℝ)
    (a : Quad V) (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ G.edgeSet, 0 < z e) (v : V) (hv : Unmarked a v)
    (h1 : ∀ x, s(a 3,x) ∈ G.edgeFinset → Unmarked a x → x = v)
    (hsp : SparseInterior (trim (removeDirect G.edgeFinset a) (a 3)) ![a 0,a 1,a 2,v]) :
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3) := by
  rw [graph_iff]
  by_contra hn
  have hnn : ∀ e ∈ G.edgeFinset, 0 ≤ z e :=
    fun e he => (hz e (SimpleGraph.mem_edgeFinset.mp he)).le
  have hl : ∀ x, s(x,x) ∉ G.edgeFinset :=
    fun x hx => G.loopless.irrefl x (SimpleGraph.mem_edgeFinset.mp hx)
  let K := removeDirect G.edgeFinset a
  have hK : K ⊆ G.edgeFinset := keep_remove
  have hbad : Bad K z q a := remove_bad ⟨ha,hn⟩ hq hq' hnn hl
  obtain ⟨x,hx⟩ := bad_incident hbad 3
  have hone : ∀ x, s(a 3,x) ∈ K → x = v := by
    intro u hu
    refine h1 _ (hK hu) ?_
    simp only [K,removeDirect,mem_filter] at hu
    exact fun i hi => hu.2 3 i (by rw [hi])
  have he : s(a 3,v) ∈ K := by rw [hone x hx] at hx; exact hx
  have hsep := leaf_sep (hv 3) he hone
  have hi : Function.Injective (![a 0,a 1,a 2,v] : Quad V) := by
    have h0 := hv 0
    have h1' := hv 1
    have h2 := hv 2
    intro i j; fin_cases i <;> fin_cases j <;> simp [ha.eq_iff] <;> grind
  apply hbad.2
  refine one_sep_move_3_cov hsep z q a ?_ ?_ ?_ ?_ hq (fun e h => hnn e (hK h))
    (sparse_interior_cov _ z q _ hi hq hq'
      (fun u hu => hl _ (hK (trim_sub _ _ hu)))
      (fun e he => hnn _ (hK (trim_sub _ _ he))) hsp)
  · simp [ha.eq_iff]
  · simp [ha.eq_iff]
  · simp [ha.eq_iff]
  · simp

/-- Arbitrary positive edge activities, no bound on the number of
outside vertices, and arbitrary edges among the four marks. -/
theorem apex_cover (G : SimpleGraph V) (z : Sym2 V → ℝ) (q : ℝ)
    (a : Quad V) (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ G.edgeSet, 0 < z e) (v : V) (hv : Unmarked a v)
    (h1 : ∀ x, s(a 3,x) ∈ G.edgeFinset → Unmarked a x → x = v)
    (hc : ∀ x y, s(x,y) ∈ G.edgeFinset → Unmarked a x → Unmarked a y → x = v ∨ y = v) :
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3) := by
  apply apex G z q a ha hq hq' hz v hv h1
  intro u hu
  obtain ⟨hu,x,_,hx,_,_,_,_,he,_⟩ := hu
  simp only [trim,mem_filter,Sym2.mem_iff,not_or] at he
  have hm (t : V) (ht : Unmarked ![a 0,a 1,a 2,v] t) (h3 : a 3 ≠ t) : Unmarked a t := by
    intro i
    fin_cases i
    · exact ht 0
    · exact ht 1
    · exact ht 2
    · exact h3
  rcases hc _ _ (keep_remove he.1) (hm u hu he.2.1) (hm x hx he.2.2) with h|h
  · exact absurd h.symm (hu 3)
  · exact absurd h.symm (hx 3)

/-- Vertex order is u₁,u₂,u₃,w₁,w₂,w₃,x,y. -/
def guoEdges : Ed (Fin 8) :=
  {s(0,3),s(0,4),s(0,5),s(1,3),s(1,4),s(1,5),s(2,3),s(2,4),s(2,5),
   s(6,0),s(6,1),s(6,2),s(7,3),s(7,4),s(7,5),s(0,1),s(6,7)}

theorem guo_connections (G : SimpleGraph (Fin 8)) (hg : G.edgeFinset ⊆ guoEdges)
    (z : Sym2 (Fin 8) → ℝ) (q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ G.edgeSet, 0 < z e) :
    CorrelationInequality G q z 0 1 7 6 := by
  let a : Quad (Fin 8) := ![0,1,7,6]
  have ha : Function.Injective a := by
    intro i j;fin_cases i <;> fin_cases j <;> decide
  have hv : Unmarked a 2 := by unfold Unmarked;decide
  have h1 : ∀ x, s(a 3,x) ∈ guoEdges → Unmarked a x → x = 2 := by
    unfold Unmarked;decide +kernel
  have hc : ∀ x y, s(x,y) ∈ guoEdges → Unmarked a x → Unmarked a y → x = 2 ∨ y = 2 := by
    unfold Unmarked;decide +kernel
  exact apex_cover G z q a ha hq hq' hz 2 hv
    (fun x hx => h1 x (hg hx)) (fun x y hxy => hc x y (hg hxy))

end RC.Hub.Triple
