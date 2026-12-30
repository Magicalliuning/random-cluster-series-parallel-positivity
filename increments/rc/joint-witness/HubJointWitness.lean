import HubSingleTest
import HubRelabel
import HubPrefix
import HubBoxGraph

/-!
A simultaneous reduction. The mirror enforces the structural conditions.
Optimization keeps that graph and its tests. The integer obstruction
is then extracted from that very same graph, without a size restriction.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Hub.Joint
open RC.Hub.Base RC.Hub.Support RC.Hub.Seven
open RC.Hub.Single RC.Mirror
universe u
variable {V : Type*} [Fintype V]

def InitialDip (G : SimpleGraph V) (a : Quad V) : Prop :=
  ∃ e : V ≃ Fin (Fintype.card V),
    let E := G.edgeFinset.image (Sym2.map e)
    ∃ I ⊆ E, ∃ T ⊆ E \ I, ∃ t, 0 < t ∧ t ≤ 2 * Fintype.card V + 1 ∧
      ∑ k ∈ range t, fiber (e (a 0)) (e (a 1)) (e (a 2)) (e (a 3)) I T k < 0

set_option maxHeartbeats 700000 in
theorem dip_of_failure (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ) (a : Quad V)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (h : ¬ CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)) :
    InitialDip G a := by
  let e := Fintype.equivFin V
  let E := G.edgeFinset.image (Sym2.map e)
  let z' := z ∘ Sym2.map e.symm
  have hn : ∀ i ∈ E, 0 ≤ z' i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have he : Sym2.map e.symm (Sym2.map e j) = j := by
      induction j using Sym2.ind
      simp
    rw [show z' (Sym2.map e j) = z j from congrArg z he]
    exact (hz _ (SimpleGraph.mem_edgeFinset.mp hj)).le
  rw [graph_iff] at h
  have he := relabel_to e G.edgeFinset z q a hq E (fun _ => mem_image) inferInstance
  have hc : (baseLaw E z' q (e ∘ a)).cov < 0 := he.trans_lt (lt_of_not_ge h)
  have hq4 : e ∘ a = ![e (a 0),e (a 1),e (a 2),e (a 3)] := by
    funext i;fin_cases i <;> rfl
  rw [hq4] at hc
  obtain ⟨I,hI,T,hT,hneg⟩ := negative_fiber E z' q (e (a 0)) (e (a 1)) (e (a 2)) (e (a 3)) hn hc
  exact ⟨e,I,hI,T,hT,negative_prefix q hq.le hq'.le _ _ hneg⟩

def JointTest : Prop :=
  ∀ (V : Type*) [Fintype V] (H : SimpleGraph V) (a : Quad V),
    Ready H.edgeFinset a →
    let G := twin H (a 2) (a 3)
    let b := twinMarks a
    Ready G.edgeFinset b → OnePart G.edgeFinset b → InitialDip G b →
    ∀ p : RC.Box.Index (V ⊕ V) → ℝ,
      RC.Box.Critical G (b 0) (b 1) (b 2) (b 3) p →
        CorrelationInequality G (p none) (RC.Box.activities p) (b 0) (b 1) (b 2) (b 3)

theorem original_iff : Target.{u} ↔ JointTest.{u} := by
  constructor
  · intro hall W _ H a _ G b hr _ _ p hp
    have hi := hr.distinct
    exact hall _ G _ _ (hp.1 none).1 (hp.1 none).2
      (fun e _ => RC.Box.activities_pos hp.1 e) (b 0) (b 1) (b 2) (b 3)
      (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
      (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  intro ht W _ G q z hq hq' hz a b c d hab hac had hbc hbd hcd
  let v : Panel.{u} := ⟨W,G,z,a,b,c,d,hz,hab,hac,had,hbc,hbd,hcd⟩
  by_contra hn
  obtain ⟨H,hle,hready,hbad⟩ := initial v hq hq' hn
  let w : Panel.{u} := ⟨W,H,z,a,b,c,d,fun e he => hz e (SimpleGraph.edgeSet_mono hle he),
    hab,hac,had,hbc,hbd,hcd⟩
  let l := w.copy hq (one_pos : (0:ℝ)<1)
  have hc : Restricted l q := copy_restricted w hq _ hready
  have hl : ¬ l.Good q := (l.beats_iff hq').mp (w.copy_beats hq _ hq' one_pos
    ((w.beats_iff hq').mpr hbad))
  obtain ⟨p,hp,hfail⟩ := RC.Box.critical_witness l.G l.a l.b l.c l.d q l.z hq hq' l.pos hl
  have hdp := dip_of_failure l.G (p none) (RC.Box.activities p) (marks l) (hp.1 none).1
    (hp.1 none).2 (fun e _ => RC.Box.activities_pos hp.1 e) hfail
  exact hfail (ht W H (marks v) hready hc.1 hc.2.1 hdp p hp)

end RC.Hub.Joint
