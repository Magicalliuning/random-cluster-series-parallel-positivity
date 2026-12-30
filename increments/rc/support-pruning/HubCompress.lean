import HubSupport
import HubResidual

/-!
Lifting from the actual induced subgraph on the marks and the unmarked
components of order at least three. The theorem preserves the given
activities, and does not need a bound on the number of removed components.
-/

noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Hub.Support
variable {V : Type*} [Fintype V]

lemma induce_filter (G : SimpleGraph V) (S : Finset V) :
    ((G.induce (S : Set V)).edgeFinset.image (Sym2.map (Subtype.val : ↥(S : Set V) → V))) =
      induced G.edgeFinset S := by
  ext e
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    induction i using Sym2.ind with
    | _ u v =>
      simp only [Sym2.map_mk,induced,mem_filter]
      refine ⟨?_,?_⟩
      · simpa only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.induce_adj]
          using hi
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl|rfl
      · exact u.property
      · exact v.property
  · intro he
    induction e using Sym2.ind with
    | _ u v =>
      have h := endpoints he
      refine mem_image.mpr ⟨s(⟨u,h.1⟩,⟨v,h.2⟩),?_,rfl⟩
      simpa only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.induce_adj]
        using (show s(u,v) ∈ G.edgeFinset from sub_induced he)

omit [Fintype V] in
lemma induce_activity (G : SimpleGraph V) (S : Finset V) (z : Sym2 V → ℝ)
    (hz : ∀ e ∈ G.edgeSet, 0 < z e) :
    ∀ e ∈ (G.induce (S : Set V)).edgeSet, 0 < (z ∘ Sym2.map Subtype.val) e := by
  intro e he
  apply hz
  induction e using Sym2.ind with
  | _ u v => exact he

lemma induce_card (G : SimpleGraph V) (S : Finset V) :
    (G.induce (S : Set V)).edgeFinset.card ≤ G.edgeFinset.card := by
  have h := card_le_card (sub_induced (E := G.edgeFinset) (S := S))
  rw [← induce_filter, card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)] at h
  exact h

def inside (E : Ed V) (a : Quad V) : Quad ↥(keepVerts E a : Set V) :=
  fun i => ⟨a i,contains E a i⟩

lemma inside_inj (E : Ed V) {a : Quad V} (ha : Function.Injective a) :
    Function.Injective (inside E a) :=
  fun _ _ h => ha (congrArg Subtype.val h)

theorem restore_induce (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a : Quad V) (ha : Function.Injective a) :
    let S := keepVerts G.edgeFinset a
    let b := inside G.edgeFinset a
    CorrelationInequality (G.induce (S : Set V)) q (z ∘ Sym2.map Subtype.val)
        (b 0) (b 1) (b 2) (b 3) →
      CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3) := by
  intro S b h
  rw [graph_iff] at h ⊢
  apply restore_small _ _ _ a ha hq hq'
    (fun x hx => G.loopless.irrefl x (SimpleGraph.mem_edgeFinset.mp hx))
    (fun e he => (hz e (SimpleGraph.mem_edgeFinset.mp he)).le)
  have heq := shifted_cov (Subtype.val : ↥(S : Set V) → V) Subtype.val_injective
    (G.induce (S : Set V)).edgeFinset z q b
  rw [induce_filter] at heq
  apply nonneg_of_mul_nonneg_right _ (show 0 < (q ^ Fintype.card ↥(S : Set V)) ^ 2 by positivity)
  exact heq.symm ▸ mul_nonneg (sq_nonneg _) h

end RC.Hub.Support
