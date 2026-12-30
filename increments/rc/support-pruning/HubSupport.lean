import HubDumbbellExt

/-!
Exact comparison after embedding the active graph into a larger vertex
set. The two sums of component counts change by a fixed amount, also
when one or both queries are impossible.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
namespace RC.Hub
open RC.Hub.Base

namespace Support
variable {V W : Type*}

lemma forward (f : V → W) (A : Ed V) (x y : V) (h : CE x y A) :
    CE (f x) (f y) (A.image (Sym2.map f)) := by
  apply SimpleGraph.ConnectedComponent.exact
  apply walk_const (fun i => (spanningGraph (A.image (Sym2.map f))).connectedComponentMk (f i)) _ h
  intro a b hab
  apply SimpleGraph.ConnectedComponent.sound
  exact mem_conn (mem_image_of_mem (Sym2.map f) hab)

lemma preserve (f : V → W) (hf : Function.Injective f) (A : Ed V) (x y : V) :
    CE x y A ↔ CE (f x) (f y) (A.image (Sym2.map f)) := by
  refine ⟨forward f A x y,fun h => ?_⟩
  let : Nonempty V := ⟨x⟩
  let g := Function.invFun f
  have hgf : Function.LeftInverse g f := Function.leftInverse_invFun hf
  have h' := forward g _ _ _ h
  have ha : (A.image (Sym2.map f)).image (Sym2.map g) = A := by
    rw [image_image]
    have hid : Sym2.map g ∘ Sym2.map f = id := by
      funext e
      induction e using Sym2.ind
      simp only [Function.comp_apply,Sym2.map_mk,hgf _,id_eq]
    rw [hid,image_id]
  rwa [ha,hgf x,hgf y] at h'

variable [Fintype V] [Fintype W]

lemma shifted_count (f : V → W) (hf : Function.Injective f) (A : Ed V) :
    CC (A.image (Sym2.map f)) + Fintype.card V = CC A + Fintype.card W := by
  induction A using Finset.induction_on with
  | empty => rw [image_empty,count_empty,count_empty,Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card,add_comm]
  | @insert e A _ ih =>
    induction e using Sym2.ind with
    | _ a b =>
      rw [image_insert,Sym2.map_mk]
      have h₁ := count_insert A a b
      have h₂ := count_insert (A.image (Sym2.map f)) (f a) (f b)
      simp only [preserve f hf A a b] at h₁
      omega

lemma shifted_mass (f : V → W) (hf : Function.Injective f)
    (E : Ed V) (z : Sym2 W → ℝ) (q : ℝ)
    (P : Ed V → Prop) (Q : Ed W → Prop)
    (h : ∀ A : Ed V, P A ↔ Q (A.image (Sym2.map f))) :
    q^(Fintype.card V) * μ (E.image (Sym2.map f)) z q ∅ Q =
    q^(Fintype.card W) * μ E (z ∘ Sym2.map f) q ∅ P := by
  have hinj := Sym2.map.injective hf
  have hin : Set.InjOn (fun A : Ed V => A.image (Sym2.map f)) ↑E.powerset := by
    exact (Finset.image_injective hinj).injOn
  unfold μ
  rw [powerset_image, sum_image hin,mul_sum,mul_sum]
  refine sum_congr rfl fun A _ => ?_
  simp only [empty_union,prod_image (fun x _ y _ h => hinj h),Function.comp_apply,← h]
  by_cases ha : P A
  · rw [if_pos ha,if_pos ha,← mul_assoc,← mul_assoc,← pow_add,← pow_add]
    have hc := shifted_count f hf A
    rw [show Fintype.card V + CC (A.image (Sym2.map f)) =
      Fintype.card W + CC A by omega]
  · simp [ha]

theorem shifted_cov (f : V → W) (hf : Function.Injective f)
    (E : Ed V) (z : Sym2 W → ℝ) (q : ℝ) (a : Quad V) :
    (q^(Fintype.card V))^2 * (baseLaw (E.image (Sym2.map f)) z q (f ∘ a)).cov =
      (q^(Fintype.card W))^2 * (baseLaw E (z ∘ Sym2.map f) q a).cov := by
  let R := baseLaw (E.image (Sym2.map f)) z q (f ∘ a)
  let L := baseLaw E (z ∘ Sym2.map f) q a
  have eq : R.scale (q^Fintype.card V) = L.scale (q^Fintype.card W) := by
    apply law_ext
    all_goals
      simp only [R,L,Law.scale,baseLaw,readLaw,Function.comp_apply]
      apply shifted_mass _ hf
      intro A
    all_goals simp only [preserve f hf,jump_iff]
  change _ * R.cov = _ * L.cov
  rw [← Law.scale_cov,← Law.scale_cov,eq]

lemma induce_edges (G : SimpleGraph W) (S : Finset W)
    (hs : ∀ u v, s(u,v) ∈ G.edgeFinset → u ∈ S ∧ v ∈ S) :
    ((G.induce (S : Set W)).edgeFinset.image (Sym2.map (Subtype.val : ↥(S : Set W) → W))) =
      G.edgeFinset := by
  ext e
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    induction i using Sym2.ind with
    | _ u v =>
      change s(u.val,v.val) ∈ G.edgeFinset
      simpa only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.induce_adj] using hi
  · intro he
    induction e using Sym2.ind with
    | _ u v =>
      have h := hs u v he
      refine mem_image.mpr ⟨s(⟨u,h.1⟩,⟨v,h.2⟩),?_,rfl⟩
      simpa only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.induce_adj] using he

end Support
end RC.Hub
