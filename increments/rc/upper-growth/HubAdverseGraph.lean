import HubAdverse
import HubMirrorContact

/-!
Extract an ordinary strict wrong response on a proper subgraph.
The edge being wired is absent from this subgraph and was a real
edge of the initial graph. All four vertices of the new panel are
distinct and the parameter q is unchanged.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming connectivityEvent → CE
namespace RC.Adverse
open RC.Hub RC.Hub.Base RC.Relative
open RC.Mirror (Panel law)
universe u

variable {V : Type u} [Fintype V] {q : ℝ} {z : Sym2 V → ℝ}

lemma separate {E I : Ed V} (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 < z i)
    (u v c d : V) (h : Decrease E I q z s(u,v) (CE c d)) :
    u ≠ c ∧ u ≠ d ∧ v ≠ c ∧ v ≠ d := by
  have exc (i j k l : V) (hn : Decrease E I q z s(i,j) (CE k l)) : i ≠ k := by
    intro h'
    exact (show ¬ μ E z q (insert s(i,j) I) (CE k l) * Z E z q I <
      μ E z q I (CE k l) * Z E z q (insert s(i,j) I) from
      not_lt_of_ge (pin_mono E z q hq hq' (fun a ha => (hz a ha).le)
        k l i j I (by rw [h'];exact SimpleGraph.Reachable.rfl))) hn
  have he : CE d c = CE c d := funext fun _ => propext
    ⟨SimpleGraph.Reachable.symm,SimpleGraph.Reachable.symm⟩
  exact ⟨exc u v c d h,exc u v d c (by rwa [he]),
    exc v u c d (by rwa [show s(v,u) = s(u,v) from Sym2.eq_swap]),exc v u d c (by rwa [he,show s(v,u) = s(u,v) from Sym2.eq_swap])⟩

lemma transfer_neg (G : SimpleGraph V) (hq : 0 < q) (u v c d : V)
    (h : Decrease G.edgeFinset ∅ q z s(u,v) (CE c d)) :
    (law G z q u v c d).transfer q < 0 := by
  let a : Quad V := ![u,v,c,d]
  let t := baseLaw G.edgeFinset z q a
  have ht : t.upper q < 0 := by
    change (readLaw G.edgeFinset z q ∅ u v c d).upper q < 0
    rw [upper_identity]
    exact mul_neg_of_pos_of_neg hq (sub_neg.mpr h)
  obtain ⟨hz,hj,hc⟩ := RC.Hub.Triple.tables_match G z q a
  change t.J*t.Z - (1-q)*t.cov < 0 at ht
  unfold t at ht
  rw [hz,hj,hc] at ht
  exact ht

theorem proper_subgraph (G : SimpleGraph V) (a b c d : V) (hcd : c ≠ d)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ G.edgeSet, 0 < z i)
    (hb : ¬ CorrelationInequality G q z a b c d) :
    ∃ (u v : V) (H : SimpleGraph V) (w : Sym2 V → ℝ),
      u ≠ v ∧ u ≠ c ∧ u ≠ d ∧ v ≠ c ∧ v ≠ d ∧ c ≠ d ∧
      s(u,v) ∈ G.edgeFinset ∧ s(u,v) ∉ H.edgeFinset ∧ H ≤ G ∧
      (∀ i ∈ H.edgeSet, 0 < w i) ∧ (law H w q u v c d).transfer q < 0 := by
  rw [sign_bridge] at hb
  have hz' : ∀ i ∈ G.edgeFinset, 0 < z i := fun i hi => hz i (SimpleGraph.mem_edgeFinset.mp hi)
  obtain ⟨K,J,f,hd,hK,hf,hn,hs,h⟩ := descend hq hq' (disjoint_empty_right _) hz'
    a b (conn_up c d) hb
  rw [union_empty] at hs
  obtain ⟨w,hw,_,hw'⟩ := unpin hd (fun _ hi => hz' _ (hK hi)) h
  let H := G.deleteEdges ↑(G.edgeFinset \ (K ∪ J))
  have he := gcut H G (K ∪ J) hs rfl
  have ht (T : SimpleGraph V) (hc : T.edgeFinset = K ∪ J) :
      ∀ i ∈ T.edgeSet, 0 < w i := fun i hi => hw i (hc ▸ SimpleGraph.mem_edgeFinset.mpr hi)
  induction f using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := fun hh => G.not_isDiag_of_mem_edgeFinset hf (Sym2.mk_isDiag_iff.mpr hh)
    obtain ⟨h₁,h₂,h₃,h₄⟩ := separate hq hq' hw u v c d hw'
    exact ⟨u,v,H,w,huv,h₁,h₂,h₃,h₄,hcd,hf,by rwa [he],SimpleGraph.deleteEdges_le _,
      ht H he,
      transfer_neg H hq u v c d (by rwa [he])⟩

theorem from_bad (p : Panel.{u}) (hq : 0 < q) (hq' : q < 1) (hb : ¬ p.Good q) :
    ∃ v : Panel.{u}, v.n = p.n ∧ (v.read q).transfer q < 0 := by
  obtain ⟨i,j,H,w,hij,hic,hid,hjc,hjd,hcd,_,_,_,hw,hn⟩ :=
    proper_subgraph p.G p.a p.b p.c p.d p.cd hq hq' p.pos hb
  exact ⟨⟨p.V,H,w,i,j,p.c,p.d,hw,hij,hic,hid,hjc,hjd,hcd⟩,rfl,hn⟩

end RC.Adverse
