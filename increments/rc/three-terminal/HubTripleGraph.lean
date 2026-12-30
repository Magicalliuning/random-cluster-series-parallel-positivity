import HubTripleGlue
import HubStrongCore

/-!
Sign preservation when an arbitrary finite network meets the old
edges only at marks and avoids at least one of the four marks.
All new activities are allowed to be nonuniform. There is no planarity
or size assumption on either piece.
-/

noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Hub.Triple

lemma scaled_table (q r : ℝ) (m l : ℕ → ℝ) (h : ∀ i < 15, r * m i = l i) :
    (w00 q m).scale r = w00 q l := by
  apply law_ext
  all_goals simp (disch := decide) only [Law.scale,w00,mul_add,h]

variable {V : Type*}

def MeetsAtMarks (E F : Ed V) (a : Quad V) : Prop :=
  ∀ u v w, s(u,v) ∈ E → s(u,w) ∈ F → u ∈ Set.range a

def outsideEnds (E : Ed V) (a : Quad V) : Set V :=
  {u | Unmarked a u ∧ ∃ v, s(u,v) ∈ E}

lemma ends_outside (E : Ed V) (a : Quad V) (u v : V) (h : s(u,v) ∈ E) :
    u ∈ outsideEnds E a ∨ u ∈ Set.range a := by
  by_cases hu : u ∈ Set.range a
  · exact Or.inr hu
  exact Or.inl ⟨fun i hi => hu ⟨i,hi⟩,v,h⟩

lemma endpoints_outside (E : Ed V) (a : Quad V) (u v : V) (h : s(u,v) ∈ E) :
    (u ∈ outsideEnds E a ∨ u ∈ Set.range a) ∧
      (v ∈ outsideEnds E a ∨ v ∈ Set.range a) :=
  ⟨ends_outside E a u v h,ends_outside E a v u (by rwa [Sym2.eq_swap])⟩

lemma disjoint_outside {E F : Ed V} {a : Quad V} (h : MeetsAtMarks E F a) :
    Disjoint (outsideEnds E a) (outsideEnds F a) := by
  apply Set.disjoint_left.mpr
  rintro u ⟨hu,v,hv⟩ ⟨_,w,hw⟩
  obtain ⟨i,hi⟩ := h u v w hv hw
  exact hu i hi

variable [Fintype V]

lemma graph_law (E F : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hd : Disjoint E F) (hm : MeetsAtMarks E F a) :
    (w00 q (masses (E ∪ F) z q a)).scale (q ^ Nat.card V) =
      w00 q (glue4 q (masses E z q a) (masses F z q a)) := by
  apply scaled_table
  intro i hi
  exact masses_disjoint_union_eq_glue4 E F z q a ha hd (disjoint_outside hm)
    (fun _ hu j => (hu.1 j).symm) (fun _ hu j => (hu.1 j).symm)
    (endpoints_outside E a) (endpoints_outside F a) hi

theorem attach₁ (E F : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hd : Disjoint E F) (hm : MeetsAtMarks E F a)
    (h1 : ∀ x, s(a 1,x) ∉ F)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E ∪ F, 0 ≤ z e)
    (h : 0 ≤ (baseLaw E z q a).cov) :
    0 ≤ (baseLaw (E ∪ F) z q a).cov := by
  have he := eligible_graph E z q a ha hq hq' (fun e hi => hz e (mem_union_left _ hi)) h
  have hs := sparse_network F z q a ha h1
  have hb := boundary_network F z q a ha h1 hq hq' (fun e hi => hz e (mem_union_right _ hi))
  have out := glue_nonneg he hs hb
  rw [← graph_law E F z q a ha hd hm,Law.scale_cov,← read_base] at out
  exact nonneg_of_mul_nonneg_right out (by positivity)

/-- Reorient the two tests so the omitted mark is the second index. -/
lemma reorient (a : Quad V) (ha : Function.Injective a) (i : Fin 4) :
    ∃ b : Quad V, Function.Injective b ∧ b 1 = a i ∧ Set.range a ⊆ Set.range b ∧
      ∀ (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ), (baseLaw E z q b).cov = (baseLaw E z q a).cov := by
  have lift (p : Quad (Fin 4)) (hp : Function.Injective p) :
      Function.Injective (a ∘ p) ∧ Set.range a ⊆ Set.range (a ∘ p) := by
    refine ⟨ha.comp hp,?_⟩
    rintro _ ⟨j,rfl⟩
    obtain ⟨k,hk⟩ := Finite.injective_iff_surjective.mp hp j
    exact ⟨k,congrArg a hk⟩
  fin_cases i
  · obtain ⟨h₁,h₂⟩ := lift ![1,0,2,3] (by intro x y; fin_cases x <;> fin_cases y <;> decide)
    exact ⟨_,h₁,rfl,h₂,fun E z q => baseLaw_cov_swap01 E z q a⟩
  · exact ⟨a,ha,rfl,Set.Subset.rfl,fun _ _ _ => rfl⟩
  · obtain ⟨h₁,h₂⟩ := lift ![3,2,0,1] (by intro x y; fin_cases x <;> fin_cases y <;> decide)
    exact ⟨_,h₁,rfl,h₂,fun E z q =>
      (baseLaw_cov_swap01 E z q ![a 2,a 3,a 0,a 1]).trans (baseLaw_cov_swapPairs E z q a)⟩
  · obtain ⟨h₁,h₂⟩ := lift ![2,3,0,1] (by intro x y; fin_cases x <;> fin_cases y <;> decide)
    exact ⟨_,h₁,rfl,h₂,fun E z q => baseLaw_cov_swapPairs E z q a⟩

theorem attach (E F : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hd : Disjoint E F) (hm : MeetsAtMarks E F a)
    (ho : ∃ i, ∀ x, s(a i,x) ∉ F)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E ∪ F, 0 ≤ z e)
    (h : 0 ≤ (baseLaw E z q a).cov) :
    0 ≤ (baseLaw (E ∪ F) z q a).cov := by
  obtain ⟨i,hi⟩ := ho
  obtain ⟨b,hb,he,hs,hc⟩ := reorient a ha i
  rw [← hc] at h ⊢
  exact attach₁ E F z q b hb hd (fun u v w hx hy => hs (hm u v w hx hy))
    (by rw [he];exact hi) hq hq' hz h

/-- Graph version with the original partition sums and positive activities. -/
theorem attach_graph (G H : SimpleGraph V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hsub : G.edgeFinset ⊆ H.edgeFinset)
    (hm : MeetsAtMarks G.edgeFinset (H.edgeFinset \ G.edgeFinset) a)
    (ho : ∃ i, ∀ x, s(a i,x) ∉ H.edgeFinset \ G.edgeFinset)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ H.edgeSet, 0 < z e)
    (h : CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)) :
    CorrelationInequality H q z (a 0) (a 1) (a 2) (a 3) := by
  rw [graph_iff] at h ⊢
  have hu : G.edgeFinset ∪ (H.edgeFinset \ G.edgeFinset) = H.edgeFinset :=
    union_sdiff_of_subset hsub
  rw [← hu]
  apply attach _ _ z q a ha (disjoint_sdiff) hm ho hq hq' _ h
  rw [hu]
  exact fun e he => (hz e (SimpleGraph.mem_edgeFinset.mp he)).le

end RC.Hub.Triple
