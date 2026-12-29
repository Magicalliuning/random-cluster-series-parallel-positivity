import HubFaces
import HubGraph

/-!
# Sharp Barrier Theorem for the `Eligible` Cone under 4-Terminal Parallel Gluing

We prove two complementary results connecting the `Eligible q` cone of 4-terminal
random-cluster partition laws (`HubFaces.lean`) to actual 4-terminal parallel gluing
of finite graphs (`HubGraph.lean`):

1. **Exact 4-terminal parallel gluing identity (`masses_disjoint_union_eq_glue4`)**:
   If `E₁, E₂` are edge-disjoint edge sets on a finite vertex set `V` whose active
   non-terminal vertices lie in disjoint sets `S₁, S₂` disjoint from an injective
   terminal tuple `a : Fin 4 → V`, then for every partition code `k < 15`,
   `q ^ (Nat.card V) * masses (E₁ ∪ E₂) z q a k = glue4 q (masses E₁ z q a) (masses E₂ z q a) k`.
2. **Sharp barrier (`eligible_not_closed_under_glue4`)**:
   There exist explicit nonnegative integer-valued vectors `z1Barrier` and
   `z2Barrier = permute sw23 z1Barrier` both strictly inside `Eligible (1 / 2)` whose
   4-terminal parallel gluing `glue4 (1 / 2) z1Barrier z2Barrier` violates the four-point
   positive correlation inequality:
   `(w00 (1 / 2) (glue4 (1 / 2) z1Barrier z2Barrier)).cov = -1418551051 / 4 < 0`.
-/

noncomputable section
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

/-! ### Part 1: Bell-partition join and 4-terminal parallel gluing operator -/

def blocks4 : ℕ → ℕ
  | 0 => 1
  | 1 | 2 | 3 | 5 | 6 | 8 | 9 => 2
  | 4 | 7 | 10 | 11 | 12 | 13 => 3
  | _ => 4

def joinStep (i j : ℕ) (x y : Fin 4) : Bool :=
  decide (repr4 i x = repr4 i y) || decide (repr4 j x = repr4 j y)

def joinReach (i j : ℕ) (x y : Fin 4) : Bool :=
  let s := joinStep i j
  let s2 := fun a b => (List.finRange 4).any fun c => s a c && s c b
  (List.finRange 4).any fun c => s2 x c && s2 c y

def joinRep (i j : ℕ) (x : Fin 4) : ℕ :=
  (List.finRange 4).findIdx (fun y => joinReach i j x y)

def glue4Code (i j : ℕ) : ℕ :=
  code (joinRep i j)

def glue4Excess (i j : ℕ) : ℕ :=
  (4 - blocks4 i) + (4 - blocks4 j) - (4 - blocks4 (glue4Code i j))

def glue4 (q : ℝ) (z₁ z₂ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
    if glue4Code i j = k then q ^ glue4Excess i j * z₁ i * z₂ j else 0

/-! ### Part 2: Exact 4-terminal parallel gluing identity on finite graphs -/

private lemma joinReach_iff_eqvGen {i j : ℕ} (hi : i < 15) (hj : j < 15) (x y : Fin 4) :
    joinReach i j x y = true ↔
      Relation.ReflTransGen (fun u v : Fin 4 => repr4 i u = repr4 i v ∨ repr4 j u = repr4 j v) x y := by
  let step : Fin 4 → Fin 4 → Prop := fun u v => repr4 i u = repr4 i v ∨ repr4 j u = repr4 j v
  change joinReach i j x y = true ↔ Relation.ReflTransGen step x y
  constructor
  · intro h
    simp only [joinReach, joinStep, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with ⟨c, _, ⟨d, _, hxd, hdc⟩, ⟨e, _, hce, hey⟩⟩
    exact ((Relation.ReflTransGen.single (r := step) hxd).trans
      (Relation.ReflTransGen.single (r := step) hdc)).trans
      ((Relation.ReflTransGen.single (r := step) hce).trans
      (Relation.ReflTransGen.single (r := step) hey))
  · intro h
    induction h with
    | refl =>
      have hrefl : ∀ i ∈ List.range 15, ∀ j ∈ List.range 15, ∀ u : Fin 4,
          joinReach i j u u = true := by decide +kernel
      exact hrefl i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) x
    | @tail p q _ hpq ih =>
      have htrans : ∀ i ∈ List.range 15, ∀ j ∈ List.range 15,
          ∀ a b c : Fin 4, joinReach i j a b = true → joinStep i j b c = true →
            joinReach i j a c = true := by decide +kernel
      have hstep : joinStep i j p q = true := by
        simp only [joinStep, Bool.or_eq_true, decide_eq_true_eq]; exact hpq
      exact htrans i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) x p q ih hstep

private lemma joinRep_eq_iff {i j : ℕ} (hi : i < 15) (hj : j < 15) (x y : Fin 4) :
    joinRep i j x = joinRep i j y ↔ joinReach i j x y = true := by
  have h : ∀ i ∈ List.range 15, ∀ j ∈ List.range 15, ∀ x y : Fin 4,
      (joinRep i j x == joinRep i j y) = joinReach i j x y := by decide +kernel
  have := h i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) x y
  simpa [beq_iff_eq] using congrArg (· = true) this

private lemma blocks4_eq_card {i : ℕ} (hi : i < 15) :
    blocks4 i = (Finset.univ.image (repr4 i)).card := by
  have h : ∀ i ∈ List.range 15, blocks4 i = (Finset.univ.image (repr4 i)).card := by decide +kernel
  exact h i (List.mem_range.mpr hi)

private lemma glue4Excess_eq {i j : ℕ} (hi : i < 15) (hj : j < 15) :
    blocks4 i + blocks4 j + glue4Excess i j = blocks4 (glue4Code i j) + 4 := by
  have h : ∀ i ∈ List.range 15, ∀ j ∈ List.range 15,
      blocks4 i + blocks4 j + glue4Excess i j = blocks4 (glue4Code i j) + 4 := by decide +kernel
  exact h i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)

private lemma card_terminal_comps {V : Type*} (a : Quad V) (A : Ed V) :
    (Finset.univ.image (fun t : Fin 4 => (spanningGraph A).connectedComponentMk (a t))).card =
      blocks4 (partition a A) := by
  rw [blocks4_eq_card (partition_lt a A)]
  refine Finset.card_bij
    (fun c hc => repr4 (partition a A) (Classical.choose (Finset.mem_image.mp hc))) ?_ ?_ ?_
  · intro c hc
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    have h1 := Classical.choose_spec (Finset.mem_image.mp hc₁)
    have h2 := Classical.choose_spec (Finset.mem_image.mp hc₂)
    rw [← h1.2, ← h2.2, SimpleGraph.ConnectedComponent.eq]
    exact (links a A _ _).mpr heq
  · intro r hr
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr
    have hmem : (spanningGraph A).connectedComponentMk (a t) ∈
        Finset.univ.image (fun u : Fin 4 => (spanningGraph A).connectedComponentMk (a u)) :=
      Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
    refine ⟨(spanningGraph A).connectedComponentMk (a t), hmem, ?_⟩
    have ht := Classical.choose_spec (Finset.mem_image.mp hmem)
    exact ((links a A _ t).mp (SimpleGraph.ConnectedComponent.exact ht.2))

section Glue4Graph
variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma isolated_eq {A : Ed V} {x y : V}
    (hiso : ∀ w, s(x, w) ∉ A) (hxy : CE x y A) : x = y := by
  unfold connectivityEvent at hxy
  rw [SimpleGraph.reachable_iff_reflTransGen] at hxy
  induction hxy with
  | refl => rfl
  | @tail p q _ hpq ih =>
    subst ih
    exact (hiso q ((SimpleGraph.fromEdgeSet_adj _).mp hpq).1).elim

omit [Fintype V] in
private lemma ce_edge {A : Ed V} {u v : V} (h : s(u, v) ∈ A) : CE u v A := by
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨h, huv⟩)

omit [Fintype V] in
private lemma reach_stay (a : Quad V) {A : Ed V} {S : Set V}
    (hA : ∀ u v, s(u, v) ∈ A → (u ∈ S ∨ u ∈ Set.range a) ∧ (v ∈ S ∨ v ∈ Set.range a))
    {u v : V} (hu : u ∈ S) (hno : ∀ t, ¬ CE u (a t) A) (huv : CE u v A) : v ∈ S := by
  unfold connectivityEvent at huv
  rw [SimpleGraph.reachable_iff_reflTransGen] at huv
  have hrec : ∀ {w : V}, Relation.ReflTransGen (spanningGraph A).Adj u w → CE u w A ∧ w ∈ S := by
    intro w hw
    induction hw with
    | refl => exact ⟨SimpleGraph.Reachable.rfl, hu⟩
    | @tail p q _ hadj ih =>
      have hmem := ((SimpleGraph.fromEdgeSet_adj _).mp hadj).1
      have hq : CE u q A := ih.1.trans (ce_edge hmem)
      rcases (hA p q hmem).2 with hqS | ⟨t, rfl⟩
      · exact ⟨hq, hqS⟩
      · exact (hno t hq).elim
  exact (hrec huv).2

omit [Fintype V] in
private lemma partition_union_glue4 (a : Quad V) {S₁ S₂ : Set V}
    (hS12 : Disjoint S₁ S₂)
    (hS1a : ∀ x ∈ S₁, ∀ t : Fin 4, x ≠ a t)
    (hS2a : ∀ x ∈ S₂, ∀ t : Fin 4, x ≠ a t)
    {A₁ A₂ : Ed V}
    (hA1 : ∀ u v, s(u, v) ∈ A₁ → (u ∈ S₁ ∨ u ∈ Set.range a) ∧ (v ∈ S₁ ∨ v ∈ Set.range a))
    (hA2 : ∀ u v, s(u, v) ∈ A₂ → (u ∈ S₂ ∨ u ∈ Set.range a) ∧ (v ∈ S₂ ∨ v ∈ Set.range a)) :
    partition a (A₁ ∪ A₂) = glue4Code (partition a A₁) (partition a A₂) := by
  let R := Relation.ReflTransGen (fun i j : Fin 4 => CE (a i) (a j) A₁ ∨ CE (a i) (a j) A₂)
  have hno1 (x : V) (hx : x ∈ S₁) (w : V) : s(x, w) ∉ A₂ := fun h => by
    rcases (hA2 x w h).1 with h2 | ⟨t, ht⟩
    · exact Set.disjoint_left.mp hS12 hx h2
    · exact hS1a x hx t ht.symm
  have hno2 (x : V) (hx : x ∈ S₂) (w : V) : s(x, w) ∉ A₁ := fun h => by
    rcases (hA1 x w h).1 with h1 | ⟨t, ht⟩
    · exact Set.disjoint_right.mp hS12 hx h1
    · exact hS2a x hx t ht.symm
  have h12 : ∀ x y : Fin 4, CE (a x) (a y) (A₁ ∪ A₂) ↔ R x y := by
    intro x y
    constructor
    · intro hreach
      let P : V → Prop := fun v => ∃ t : Fin 4, R x t ∧ (CE v (a t) A₁ ∨ CE v (a t) A₂)
      have hP_step : ∀ {u v : V}, s(u, v) ∈ A₁ ∪ A₂ → P u → P v := by
        intro u v huv ⟨t, hRt, htu⟩
        rcases Finset.mem_union.mp huv with h1 | h2
        · rcases htu with hu1 | hu2
          · exact ⟨t, hRt, Or.inl ((ce_edge h1).symm.trans hu1)⟩
          · rcases (hA1 u v h1).1 with huS1 | ⟨i, rfl⟩
            · exact (hS1a u huS1 t (isolated_eq (hno1 u huS1) hu2)).elim
            · exact ⟨i, hRt.trans (Relation.ReflTransGen.single (Or.inr hu2.symm)),
                Or.inl (ce_edge h1).symm⟩
        · rcases htu with hu1 | hu2
          · rcases (hA2 u v h2).1 with huS2 | ⟨i, rfl⟩
            · exact (hS2a u huS2 t (isolated_eq (hno2 u huS2) hu1)).elim
            · exact ⟨i, hRt.trans (Relation.ReflTransGen.single (Or.inl hu1.symm)),
                Or.inr (ce_edge h2).symm⟩
          · exact ⟨t, hRt, Or.inr ((ce_edge h2).symm.trans hu2)⟩
      have hP_all : ∀ {v : V}, Relation.ReflTransGen (spanningGraph (A₁ ∪ A₂)).Adj (a x) v → P v := by
        intro v hv
        induction hv with
        | refl => exact ⟨x, Relation.ReflTransGen.refl, Or.inl SimpleGraph.Reachable.rfl⟩
        | @tail p q _ hpq ih => exact hP_step ((SimpleGraph.fromEdgeSet_adj _).mp hpq).1 ih
      unfold connectivityEvent at hreach
      rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
      rcases hP_all hreach with ⟨t, hRt, hyt | hyt⟩
      · exact hRt.trans (Relation.ReflTransGen.single (Or.inl hyt.symm))
      · exact hRt.trans (Relation.ReflTransGen.single (Or.inr hyt.symm))
    · intro hrt
      induction hrt with
      | refl => exact SimpleGraph.Reachable.rfl
      | @tail p q _ hpq ih =>
        refine ih.trans ?_
        rcases hpq with h1 | h2
        · exact SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (by simp)) h1
        · exact SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (by simp)) h2
  have h12' : ∀ x y : Fin 4, CE (a x) (a y) (A₁ ∪ A₂) ↔
      Relation.ReflTransGen
        (fun u v : Fin 4 => repr4 (partition a A₁) u = repr4 (partition a A₁) v ∨
          repr4 (partition a A₂) u = repr4 (partition a A₂) v) x y := by
    intro x y
    rw [h12 x y]
    constructor <;> intro h
    · induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail p q _ hpq ih => exact ih.tail (hpq.imp (links a A₁ p q).mp (links a A₂ p q).mp)
    · induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail p q _ hpq ih => exact ih.tail (hpq.imp (links a A₁ p q).mpr (links a A₂ p q).mpr)
  unfold glue4Code
  apply code_ext
  intro x y
  change (spanningGraph (A₁ ∪ A₂)).connectedComponentMk (a x) =
      (spanningGraph (A₁ ∪ A₂)).connectedComponentMk (a y) ↔
    joinRep (partition a A₁) (partition a A₂) x = joinRep (partition a A₁) (partition a A₂) y
  rw [SimpleGraph.ConnectedComponent.eq,
    joinRep_eq_iff (partition_lt a A₁) (partition_lt a A₂),
    joinReach_iff_eqvGen (partition_lt a A₁) (partition_lt a A₂)]
  exact h12' x y

private lemma cc_union_glue4 (a : Quad V) (ha : Function.Injective a) {S₁ S₂ : Set V}
    (hS12 : Disjoint S₁ S₂)
    (hS1a : ∀ x ∈ S₁, ∀ t : Fin 4, x ≠ a t)
    (hS2a : ∀ x ∈ S₂, ∀ t : Fin 4, x ≠ a t)
    {A₁ A₂ : Ed V}
    (hA1 : ∀ u v, s(u, v) ∈ A₁ → (u ∈ S₁ ∨ u ∈ Set.range a) ∧ (v ∈ S₁ ∨ v ∈ Set.range a))
    (hA2 : ∀ u v, s(u, v) ∈ A₂ → (u ∈ S₂ ∨ u ∈ Set.range a) ∧ (v ∈ S₂ ∨ v ∈ Set.range a)) :
    CC (A₁ ∪ A₂) + Nat.card V =
      CC A₁ + CC A₂ + glue4Excess (partition a A₁) (partition a A₂) := by
  have (A : Ed V) : Finite (spanningGraph A).ConnectedComponent :=
    Finite.of_surjective _ (fun c => Quot.exists_rep c)
  let (A : Ed V) : Fintype (spanningGraph A).ConnectedComponent := Fintype.ofFinite _
  have hno1 (x : V) (hx : x ∈ S₁) (w : V) : s(x, w) ∉ A₂ := fun h => by
    rcases (hA2 x w h).1 with h2 | ⟨t, ht⟩
    · exact Set.disjoint_left.mp hS12 hx h2
    · exact hS1a x hx t ht.symm
  have hno2 (x : V) (hx : x ∈ S₂) (w : V) : s(x, w) ∉ A₁ := fun h => by
    rcases (hA1 x w h).1 with h1 | ⟨t, ht⟩
    · exact Set.disjoint_right.mp hS12 hx h1
    · exact hS2a x hx t ht.symm
  let T (A : Ed V) : Finset (spanningGraph A).ConnectedComponent :=
    Finset.univ.image (fun t : Fin 4 => (spanningGraph A).connectedComponentMk (a t))
  let N (A : Ed V) : Finset (spanningGraph A).ConnectedComponent :=
    Finset.univ.filter (fun c => c ∉ T A)
  have hCC (A : Ed V) : CC A = blocks4 (partition a A) + (N A).card := by
    have hfin : Fintype.card (spanningGraph A).ConnectedComponent = (T A).card + (N A).card := by
      have hu : T A ∪ N A = Finset.univ := by
        ext c; simp only [N, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
      have hd : Disjoint (T A) (N A) := Finset.disjoint_right.mpr fun c hc hT => (mem_filter.mp hc).2 hT
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]
    rw [componentCount, Nat.card_eq_fintype_card, hfin, card_terminal_comps]
  let N1 : Finset (spanningGraph A₁).ConnectedComponent :=
    (N A₁).filter (fun c => ∃ v ∈ S₁, (spanningGraph A₁).connectedComponentMk v = c)
  let N2 : Finset (spanningGraph A₂).ConnectedComponent :=
    (N A₂).filter (fun c => ∃ v ∈ S₂, (spanningGraph A₂).connectedComponentMk v = c)
  let F1 : Finset V := Finset.univ.filter (fun v => v ∈ S₁)
  let F2 : Finset V := Finset.univ.filter (fun v => v ∈ S₂)
  let F0 : Finset V := Finset.univ.filter (fun v => v ∉ S₁ ∧ v ∉ S₂ ∧ v ∉ Set.range a)
  have hVcard : Nat.card V = F1.card + F2.card + F0.card + 4 := by
    let Fa : Finset V := Finset.univ.image a
    have hFa : Fa.card = 4 := by
      rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
    have hpart : F1 ∪ F2 ∪ F0 ∪ Fa = Finset.univ := by
      ext v; simp only [F1, F2, F0, Fa, mem_union, mem_filter, mem_image, mem_univ, true_and, iff_true]
      by_cases h1 : v ∈ S₁
      · exact Or.inl (Or.inl (Or.inl h1))
      · by_cases h2 : v ∈ S₂
        · exact Or.inl (Or.inl (Or.inr h2))
        · by_cases h3 : v ∈ Set.range a
          · rcases h3 with ⟨t, rfl⟩; exact Or.inr ⟨t, rfl⟩
          · exact Or.inl (Or.inr ⟨h1, h2, h3⟩)
    have hd12 : Disjoint F1 F2 := Finset.disjoint_left.mpr fun v h1 h2 =>
      Set.disjoint_left.mp hS12 (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hd120 : Disjoint (F1 ∪ F2) F0 := Finset.disjoint_left.mpr fun v h12 h0 => by
      rcases mem_union.mp h12 with h1 | h2
      · exact (mem_filter.mp h0).2.1 (mem_filter.mp h1).2
      · exact (mem_filter.mp h0).2.2.1 (mem_filter.mp h2).2
    have hd120a : Disjoint (F1 ∪ F2 ∪ F0) Fa := Finset.disjoint_left.mpr fun v h120 hfa => by
      obtain ⟨t, _, rfl⟩ := mem_image.mp hfa
      rcases mem_union.mp h120 with h12 | h0
      · rcases mem_union.mp h12 with h1 | h2
        · exact hS1a _ (mem_filter.mp h1).2 t rfl
        · exact hS2a _ (mem_filter.mp h2).2 t rfl
      · exact (mem_filter.mp h0).2.2.2 ⟨t, rfl⟩
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hpart,
      card_union_of_disjoint hd120a, card_union_of_disjoint hd120, card_union_of_disjoint hd12, hFa]
  have hiso1 (v : V) (hv : v ∈ F2 ∪ F0) (w : V) : s(v, w) ∉ A₁ := fun h => by
    rcases (hA1 v w h).1 with hv1 | hva
    · rcases mem_union.mp hv with h2 | h0
      · exact Set.disjoint_left.mp hS12 hv1 (mem_filter.mp h2).2
      · exact (mem_filter.mp h0).2.1 hv1
    · rcases hva with ⟨t, rfl⟩
      rcases mem_union.mp hv with h2 | h0
      · exact hS2a _ (mem_filter.mp h2).2 t rfl
      · exact (mem_filter.mp h0).2.2.2 ⟨t, rfl⟩
  have hiso2 (v : V) (hv : v ∈ F1 ∪ F0) (w : V) : s(v, w) ∉ A₂ := fun h => by
    rcases (hA2 v w h).1 with hv2 | hva
    · rcases mem_union.mp hv with h1 | h0
      · exact Set.disjoint_left.mp hS12 (mem_filter.mp h1).2 hv2
      · exact (mem_filter.mp h0).2.2.1 hv2
    · rcases hva with ⟨t, rfl⟩
      rcases mem_union.mp hv with h1 | h0
      · exact hS1a _ (mem_filter.mp h1).2 t rfl
      · exact (mem_filter.mp h0).2.2.2 ⟨t, rfl⟩
  have hiso0 (v : V) (hv : v ∈ F0) (w : V) : s(v, w) ∉ A₁ ∪ A₂ := fun h => by
    rcases mem_union.mp h with h1 | h2
    · exact hiso1 v (mem_union.mpr (Or.inr hv)) w h1
    · exact hiso2 v (mem_union.mpr (Or.inr hv)) w h2
  have hN1_card : (N A₁).card = N1.card + F2.card + F0.card := by
    let M1 : Finset (spanningGraph A₁).ConnectedComponent :=
      (F2 ∪ F0).image (spanningGraph A₁).connectedComponentMk
    have hdisj : Disjoint N1 M1 := Finset.disjoint_left.mpr fun c hc1 hcm => by
      obtain ⟨_, ⟨u, huS1, rfl⟩⟩ := mem_filter.mp hc1
      obtain ⟨v, hv, heq⟩ := mem_image.mp hcm
      have hvu : v = u := isolated_eq (hiso1 v hv) (SimpleGraph.ConnectedComponent.exact heq)
      subst hvu
      rcases mem_union.mp hv with h2 | h0
      · exact Set.disjoint_left.mp hS12 huS1 (mem_filter.mp h2).2
      · exact (mem_filter.mp h0).2.1 huS1
    have hunion : N1 ∪ M1 = N A₁ := by
      ext c
      constructor
      · intro hc
        rcases mem_union.mp hc with h1 | hm
        · exact (mem_filter.mp h1).1
        · obtain ⟨v, hv, rfl⟩ := mem_image.mp hm
          refine mem_filter.mpr ⟨mem_univ _, fun hT => ?_⟩
          obtain ⟨t, _, ht⟩ := mem_image.mp hT
          have heq := isolated_eq (hiso1 v hv) (SimpleGraph.ConnectedComponent.exact ht.symm)
          subst heq
          rcases mem_union.mp hv with h2 | h0
          · exact hS2a _ (mem_filter.mp h2).2 t rfl
          · exact (mem_filter.mp h0).2.2.2 ⟨t, rfl⟩
      · intro hcN
        obtain ⟨v, rfl⟩ := Quot.exists_rep c
        by_cases hv1 : v ∈ S₁
        · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hcN, v, hv1, rfl⟩))
        · refine mem_union.mpr (Or.inr (mem_image.mpr ⟨v, ?_, rfl⟩))
          by_cases hv2 : v ∈ S₂
          · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, hv2⟩))
          · by_cases hva : v ∈ Set.range a
            · rcases hva with ⟨t, rfl⟩
              exact ((mem_filter.mp hcN).2 (mem_image.mpr ⟨t, mem_univ _, rfl⟩)).elim
            · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, hv1, hv2, hva⟩))
    have hM1 : M1.card = F2.card + F0.card := by
      rw [Finset.card_image_of_injOn (fun x hx y hy hxy =>
        isolated_eq (hiso1 x hx) (SimpleGraph.ConnectedComponent.exact hxy))]
      exact card_union_of_disjoint (Finset.disjoint_left.mpr fun v h2 h0 =>
        (mem_filter.mp h0).2.2.1 (mem_filter.mp h2).2)
    rw [← hunion, card_union_of_disjoint hdisj, hM1, add_assoc]
  have hN2_card : (N A₂).card = N2.card + F1.card + F0.card := by
    let M2 : Finset (spanningGraph A₂).ConnectedComponent :=
      (F1 ∪ F0).image (spanningGraph A₂).connectedComponentMk
    have hdisj : Disjoint N2 M2 := Finset.disjoint_left.mpr fun c hc2 hcm => by
      obtain ⟨_, ⟨u, huS2, rfl⟩⟩ := mem_filter.mp hc2
      obtain ⟨v, hv, heq⟩ := mem_image.mp hcm
      have hvu : v = u := isolated_eq (hiso2 v hv) (SimpleGraph.ConnectedComponent.exact heq)
      subst hvu
      rcases mem_union.mp hv with h1 | h0
      · exact Set.disjoint_left.mp hS12 (mem_filter.mp h1).2 huS2
      · exact (mem_filter.mp h0).2.2.1 huS2
    have hunion : N2 ∪ M2 = N A₂ := by
      ext c
      constructor
      · intro hc
        rcases mem_union.mp hc with h2 | hm
        · exact (mem_filter.mp h2).1
        · obtain ⟨v, hv, rfl⟩ := mem_image.mp hm
          refine mem_filter.mpr ⟨mem_univ _, fun hT => ?_⟩
          obtain ⟨t, _, ht⟩ := mem_image.mp hT
          have heq := isolated_eq (hiso2 v hv) (SimpleGraph.ConnectedComponent.exact ht.symm)
          subst heq
          rcases mem_union.mp hv with h1 | h0
          · exact hS1a _ (mem_filter.mp h1).2 t rfl
          · exact (mem_filter.mp h0).2.2.2 ⟨t, rfl⟩
      · intro hcN
        obtain ⟨v, rfl⟩ := Quot.exists_rep c
        by_cases hv2 : v ∈ S₂
        · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hcN, v, hv2, rfl⟩))
        · refine mem_union.mpr (Or.inr (mem_image.mpr ⟨v, ?_, rfl⟩))
          by_cases hv1 : v ∈ S₁
          · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, hv1⟩))
          · by_cases hva : v ∈ Set.range a
            · rcases hva with ⟨t, rfl⟩
              exact ((mem_filter.mp hcN).2 (mem_image.mpr ⟨t, mem_univ _, rfl⟩)).elim
            · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, hv1, hv2, hva⟩))
    have hM2 : M2.card = F1.card + F0.card := by
      rw [Finset.card_image_of_injOn (fun x hx y hy hxy =>
        isolated_eq (hiso2 x hx) (SimpleGraph.ConnectedComponent.exact hxy))]
      exact card_union_of_disjoint (Finset.disjoint_left.mpr fun v h1 h0 =>
        (mem_filter.mp h0).2.1 (mem_filter.mp h1).2)
    rw [← hunion, card_union_of_disjoint hdisj, hM2, add_assoc]
  have hstay1 : ∀ {u v : V}, u ∈ S₁ → (∀ t, ¬ CE u (a t) A₁) →
      (CE u v (A₁ ∪ A₂) ↔ CE u v A₁) := by
    intro u v hu hno
    constructor
    · intro h
      unfold connectivityEvent at h
      rw [SimpleGraph.reachable_iff_reflTransGen] at h
      have hrec : ∀ {w : V}, Relation.ReflTransGen (spanningGraph (A₁ ∪ A₂)).Adj u w →
          CE u w A₁ ∧ w ∈ S₁ := by
        intro w hw
        induction hw with
        | refl => exact ⟨SimpleGraph.Reachable.rfl, hu⟩
        | @tail p q _ hpq ih =>
          have hmem := ((SimpleGraph.fromEdgeSet_adj _).mp hpq).1
          rcases mem_union.mp hmem with h1 | h2
          · have hq1 : CE u q A₁ := ih.1.trans (ce_edge h1)
            rcases (hA1 p q h1).2 with hqS1 | ⟨t, rfl⟩
            · exact ⟨hq1, hqS1⟩
            · exact (hno t hq1).elim
          · exact (hno1 p ih.2 q h2).elim
      exact (hrec h).1
    · exact SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (by simp))
  have hstay2 : ∀ {u v : V}, u ∈ S₂ → (∀ t, ¬ CE u (a t) A₂) →
      (CE u v (A₁ ∪ A₂) ↔ CE u v A₂) := by
    intro u v hu hno
    constructor
    · intro h
      unfold connectivityEvent at h
      rw [SimpleGraph.reachable_iff_reflTransGen] at h
      have hrec : ∀ {w : V}, Relation.ReflTransGen (spanningGraph (A₁ ∪ A₂)).Adj u w →
          CE u w A₂ ∧ w ∈ S₂ := by
        intro w hw
        induction hw with
        | refl => exact ⟨SimpleGraph.Reachable.rfl, hu⟩
        | @tail p q _ hpq ih =>
          have hmem := ((SimpleGraph.fromEdgeSet_adj _).mp hpq).1
          rcases mem_union.mp hmem with h1 | h2
          · exact (hno2 p ih.2 q h1).elim
          · have hq2 : CE u q A₂ := ih.1.trans (ce_edge h2)
            rcases (hA2 p q h2).2 with hqS2 | ⟨t, rfl⟩
            · exact ⟨hq2, hqS2⟩
            · exact (hno t hq2).elim
      exact (hrec h).1
    · exact SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (by simp))
  let U1 : Finset (spanningGraph (A₁ ∪ A₂)).ConnectedComponent :=
    (N (A₁ ∪ A₂)).filter (fun c => ∃ v ∈ S₁, (spanningGraph (A₁ ∪ A₂)).connectedComponentMk v = c)
  let U2 : Finset (spanningGraph (A₁ ∪ A₂)).ConnectedComponent :=
    (N (A₁ ∪ A₂)).filter (fun c => ∃ v ∈ S₂, (spanningGraph (A₁ ∪ A₂)).connectedComponentMk v = c)
  let U0 : Finset (spanningGraph (A₁ ∪ A₂)).ConnectedComponent :=
    F0.image (spanningGraph (A₁ ∪ A₂)).connectedComponentMk
  have hU1_card : U1.card = N1.card := by
    refine Finset.card_bij
      (fun c hc => (spanningGraph A₁).connectedComponentMk
        (Classical.choose (mem_filter.mp hc).2)) ?_ ?_ ?_
    · intro c hc
      obtain ⟨hcN, hex⟩ := mem_filter.mp hc
      obtain ⟨hvS1, hveq⟩ := Classical.choose_spec hex
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun hT => ?_⟩, _, hvS1, rfl⟩
      obtain ⟨t, _, ht⟩ := mem_image.mp hT
      have hreach1 : CE (Classical.choose hex) (a t) A₁ := SimpleGraph.ConnectedComponent.exact ht.symm
      have hreachU : CE (Classical.choose hex) (a t) (A₁ ∪ A₂) :=
        SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (by simp)) hreach1
      exact (mem_filter.mp hcN).2 (mem_image.mpr ⟨t, mem_univ _, by
        rw [← hveq]; exact SimpleGraph.ConnectedComponent.sound hreachU.symm⟩)
    · intro c₁ hc₁ c₂ hc₂ heq
      obtain ⟨_, hex1⟩ := mem_filter.mp hc₁
      obtain ⟨_, hex2⟩ := mem_filter.mp hc₂
      obtain ⟨_, h1eq⟩ := Classical.choose_spec hex1
      obtain ⟨_, h2eq⟩ := Classical.choose_spec hex2
      rw [← h1eq, ← h2eq, SimpleGraph.ConnectedComponent.eq]
      exact SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (by simp))
        (SimpleGraph.ConnectedComponent.exact heq)
    · intro c hc
      obtain ⟨hcN, u, huS1, rfl⟩ := mem_filter.mp hc
      have hno : ∀ t, ¬ CE u (a t) A₁ := fun t h =>
        (mem_filter.mp hcN).2 (mem_image.mpr ⟨t, mem_univ _, SimpleGraph.ConnectedComponent.sound h.symm⟩)
      have hcU : (spanningGraph (A₁ ∪ A₂)).connectedComponentMk u ∈ U1 := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun hT => ?_⟩, u, huS1, rfl⟩
        obtain ⟨t, _, ht⟩ := mem_image.mp hT
        exact hno t ((hstay1 huS1 hno).mp (SimpleGraph.ConnectedComponent.exact ht.symm))
      refine ⟨(spanningGraph (A₁ ∪ A₂)).connectedComponentMk u, hcU, ?_⟩
      obtain ⟨_, hveq⟩ := Classical.choose_spec (mem_filter.mp hcU).2
      rw [SimpleGraph.ConnectedComponent.eq]
      exact ((hstay1 huS1 hno).mp (SimpleGraph.ConnectedComponent.exact hveq.symm)).symm
  have hU2_card : U2.card = N2.card := by
    refine Finset.card_bij
      (fun c hc => (spanningGraph A₂).connectedComponentMk
        (Classical.choose (mem_filter.mp hc).2)) ?_ ?_ ?_
    · intro c hc
      obtain ⟨hcN, hex⟩ := mem_filter.mp hc
      obtain ⟨hvS2, hveq⟩ := Classical.choose_spec hex
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun hT => ?_⟩, _, hvS2, rfl⟩
      obtain ⟨t, _, ht⟩ := mem_image.mp hT
      have hreach2 : CE (Classical.choose hex) (a t) A₂ := SimpleGraph.ConnectedComponent.exact ht.symm
      have hreachU : CE (Classical.choose hex) (a t) (A₁ ∪ A₂) :=
        SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (by simp)) hreach2
      exact (mem_filter.mp hcN).2 (mem_image.mpr ⟨t, mem_univ _, by
        rw [← hveq]; exact SimpleGraph.ConnectedComponent.sound hreachU.symm⟩)
    · intro c₁ hc₁ c₂ hc₂ heq
      obtain ⟨_, hex1⟩ := mem_filter.mp hc₁
      obtain ⟨_, hex2⟩ := mem_filter.mp hc₂
      obtain ⟨_, h1eq⟩ := Classical.choose_spec hex1
      obtain ⟨_, h2eq⟩ := Classical.choose_spec hex2
      rw [← h1eq, ← h2eq, SimpleGraph.ConnectedComponent.eq]
      exact SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (by simp))
        (SimpleGraph.ConnectedComponent.exact heq)
    · intro c hc
      obtain ⟨hcN, u, huS2, rfl⟩ := mem_filter.mp hc
      have hno : ∀ t, ¬ CE u (a t) A₂ := fun t h =>
        (mem_filter.mp hcN).2 (mem_image.mpr ⟨t, mem_univ _, SimpleGraph.ConnectedComponent.sound h.symm⟩)
      have hcU : (spanningGraph (A₁ ∪ A₂)).connectedComponentMk u ∈ U2 := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun hT => ?_⟩, u, huS2, rfl⟩
        obtain ⟨t, _, ht⟩ := mem_image.mp hT
        exact hno t ((hstay2 huS2 hno).mp (SimpleGraph.ConnectedComponent.exact ht.symm))
      refine ⟨(spanningGraph (A₁ ∪ A₂)).connectedComponentMk u, hcU, ?_⟩
      obtain ⟨_, hveq⟩ := Classical.choose_spec (mem_filter.mp hcU).2
      rw [SimpleGraph.ConnectedComponent.eq]
      exact ((hstay2 huS2 hno).mp (SimpleGraph.ConnectedComponent.exact hveq.symm)).symm
  have hU0_card : U0.card = F0.card :=
    Finset.card_image_of_injOn fun x hx y hy hxy =>
      isolated_eq (hiso0 x hx) (SimpleGraph.ConnectedComponent.exact hxy)
  have hNU_card : (N (A₁ ∪ A₂)).card = N1.card + N2.card + F0.card := by
    have hd12 : Disjoint U1 U2 := Finset.disjoint_left.mpr fun c hc1 hc2 => by
      obtain ⟨hcN, u, huS1, rfl⟩ := mem_filter.mp hc1
      obtain ⟨_, v, hvS2, hveq⟩ := mem_filter.mp hc2
      have hno : ∀ t, ¬ CE u (a t) A₁ := fun t h =>
        (mem_filter.mp hcN).2 (mem_image.mpr ⟨t, mem_univ _, SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (by simp)) h).symm⟩)
      have huv1 : CE u v A₁ := (hstay1 huS1 hno).mp (SimpleGraph.ConnectedComponent.exact hveq.symm)
      have hvS1 : v ∈ S₁ := reach_stay a hA1 huS1 hno huv1
      exact Set.disjoint_left.mp hS12 hvS1 hvS2
    have hd120 : Disjoint (U1 ∪ U2) U0 := Finset.disjoint_left.mpr fun c hc12 hc0 => by
      obtain ⟨w, hw0, rfl⟩ := mem_image.mp hc0
      rcases mem_union.mp hc12 with hc1 | hc2
      · obtain ⟨_, u, huS1, heq⟩ := mem_filter.mp hc1
        have := isolated_eq (hiso0 w hw0) (SimpleGraph.ConnectedComponent.exact heq.symm)
        subst this; exact (mem_filter.mp hw0).2.1 huS1
      · obtain ⟨_, u, huS2, heq⟩ := mem_filter.mp hc2
        have := isolated_eq (hiso0 w hw0) (SimpleGraph.ConnectedComponent.exact heq.symm)
        subst this; exact (mem_filter.mp hw0).2.2.1 huS2
    have hunion : U1 ∪ U2 ∪ U0 = N (A₁ ∪ A₂) := by
      ext c
      constructor
      · intro hc
        rcases mem_union.mp hc with h12 | h0
        · rcases mem_union.mp h12 with h1 | h2
          · exact (mem_filter.mp h1).1
          · exact (mem_filter.mp h2).1
        · obtain ⟨w, hw0, rfl⟩ := mem_image.mp h0
          refine mem_filter.mpr ⟨mem_univ _, fun hT => ?_⟩
          obtain ⟨t, _, ht⟩ := mem_image.mp hT
          have := isolated_eq (hiso0 w hw0) (SimpleGraph.ConnectedComponent.exact ht.symm)
          subst this; exact (mem_filter.mp hw0).2.2.2 ⟨t, rfl⟩
      · intro hcN
        obtain ⟨v, rfl⟩ := Quot.exists_rep c
        by_cases hv1 : v ∈ S₁
        · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hcN, v, hv1, rfl⟩))))
        · by_cases hv2 : v ∈ S₂
          · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hcN, v, hv2, rfl⟩))))
          · by_cases hva : v ∈ Set.range a
            · rcases hva with ⟨t, rfl⟩
              exact ((mem_filter.mp hcN).2 (mem_image.mpr ⟨t, mem_univ _, rfl⟩)).elim
            · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv1, hv2, hva⟩, rfl⟩))
    rw [← hunion, card_union_of_disjoint hd120, card_union_of_disjoint hd12, hU1_card, hU2_card, hU0_card]
  have hpU := partition_union_glue4 a hS12 hS1a hS2a hA1 hA2
  have hex := glue4Excess_eq (partition_lt a A₁) (partition_lt a A₂)
  rw [hCC (A₁ ∪ A₂), hCC A₁, hCC A₂, hN1_card, hN2_card, hNU_card, hpU, hVcard]
  omega

/-- Exact 4-terminal parallel gluing law for random-cluster partition masses on finite graphs. -/
theorem masses_disjoint_union_eq_glue4 (E₁ E₂ : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (a : Quad V) (ha : Function.Injective a) {S₁ S₂ : Set V}
    (hdisj : Disjoint E₁ E₂) (hS12 : Disjoint S₁ S₂)
    (hS1a : ∀ x ∈ S₁, ∀ t : Fin 4, x ≠ a t)
    (hS2a : ∀ x ∈ S₂, ∀ t : Fin 4, x ≠ a t)
    (hE1 : ∀ u v, s(u, v) ∈ E₁ → (u ∈ S₁ ∨ u ∈ Set.range a) ∧ (v ∈ S₁ ∨ v ∈ Set.range a))
    (hE2 : ∀ u v, s(u, v) ∈ E₂ → (u ∈ S₂ ∨ u ∈ Set.range a) ∧ (v ∈ S₂ ∨ v ∈ Set.range a))
    {k : ℕ} (hk : k < 15) :
    q ^ Nat.card V * masses (E₁ ∪ E₂) z q a k =
      glue4 q (masses E₁ z q a) (masses E₂ z q a) k := by
  unfold masses glue4
  have hsafe : safe k = k := by simp [safe, hk]
  rw [hsafe, Finset.mul_sum]
  have hbij :
      (∑ A ∈ (E₁ ∪ E₂).powerset,
        q ^ Nat.card V * if partition a A = k then
          OMA.S_random_cluster_connectivity_positive_correlation.weight q z A else 0) =
      ∑ p ∈ E₁.powerset ×ˢ E₂.powerset,
        if glue4Code (partition a p.1) (partition a p.2) = k then
          q ^ glue4Excess (partition a p.1) (partition a p.2) *
            OMA.S_random_cluster_connectivity_positive_correlation.weight q z p.1 *
            OMA.S_random_cluster_connectivity_positive_correlation.weight q z p.2
        else 0 := by
    symm
    refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases mem_product.mp hp with ⟨h1, h2⟩
      exact mem_powerset.mpr (union_subset_union (mem_powerset.mp h1) (mem_powerset.mp h2))
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases mem_product.mp hp₁ with ⟨h11, h12⟩
      rcases mem_product.mp hp₂ with ⟨h21, h22⟩
      have h1sub1 := mem_powerset.mp h11; have h1sub2 := mem_powerset.mp h12
      have h2sub1 := mem_powerset.mp h21; have h2sub2 := mem_powerset.mp h22
      ext x
      · constructor <;> intro hx
        · have hxU : x ∈ p₂.1 ∪ p₂.2 := heq ▸ mem_union_left _ hx
          rcases mem_union.mp hxU with h | h
          · exact h
          · exact (Finset.disjoint_left.mp hdisj (h1sub1 hx) (h2sub2 h)).elim
        · have hxU : x ∈ p₁.1 ∪ p₁.2 := heq.symm ▸ mem_union_left _ hx
          rcases mem_union.mp hxU with h | h
          · exact h
          · exact (Finset.disjoint_left.mp hdisj (h2sub1 hx) (h1sub2 h)).elim
      · constructor <;> intro hx
        · have hxU : x ∈ p₂.1 ∪ p₂.2 := heq ▸ mem_union_right _ hx
          rcases mem_union.mp hxU with h | h
          · exact (Finset.disjoint_left.mp hdisj (h2sub1 h) (h1sub2 hx)).elim
          · exact h
        · have hxU : x ∈ p₁.1 ∪ p₁.2 := heq.symm ▸ mem_union_right _ hx
          rcases mem_union.mp hxU with h | h
          · exact (Finset.disjoint_left.mp hdisj (h1sub1 h) (h2sub2 hx)).elim
          · exact h
    · intro A hA
      have hAsub := mem_powerset.mp hA
      refine ⟨(A ∩ E₁, A ∩ E₂), mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
        mem_powerset.mpr inter_subset_right⟩, ?_⟩
      ext x; simp only [mem_union, mem_inter]
      exact ⟨by rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx,
        fun hx => (mem_union.mp (hAsub hx)).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)⟩
    · intro p hp
      rcases mem_product.mp hp with ⟨h1, h2⟩
      have h1sub := mem_powerset.mp h1
      have h2sub := mem_powerset.mp h2
      have hA1 : ∀ u v, s(u, v) ∈ p.1 → (u ∈ S₁ ∨ u ∈ Set.range a) ∧ (v ∈ S₁ ∨ v ∈ Set.range a) :=
        fun u v h => hE1 u v (h1sub h)
      have hA2 : ∀ u v, s(u, v) ∈ p.2 → (u ∈ S₂ ∨ u ∈ Set.range a) ∧ (v ∈ S₂ ∨ v ∈ Set.range a) :=
        fun u v h => hE2 u v (h2sub h)
      have hpU := partition_union_glue4 a hS12 hS1a hS2a hA1 hA2
      have hccU := cc_union_glue4 a ha hS12 hS1a hS2a hA1 hA2
      have hd12 : Disjoint p.1 p.2 := Disjoint.mono h1sub h2sub hdisj
      rw [hpU]
      split_ifs with h
      · unfold OMA.S_random_cluster_connectivity_positive_correlation.weight
        rw [Finset.prod_union hd12]
        have hpow : q ^ glue4Excess (partition a p.1) (partition a p.2) * (q ^ CC p.1 * q ^ CC p.2) =
            q ^ Nat.card V * q ^ CC (p.1 ∪ p.2) := by
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1; omega
        calc q ^ glue4Excess (partition a p.1) (partition a p.2) *
              (q ^ CC p.1 * ∏ e ∈ p.1, z e) * (q ^ CC p.2 * ∏ e ∈ p.2, z e)
            = (q ^ glue4Excess (partition a p.1) (partition a p.2) * (q ^ CC p.1 * q ^ CC p.2)) *
              ((∏ e ∈ p.1, z e) * (∏ e ∈ p.2, z e)) := by ring
          _ = (q ^ Nat.card V * q ^ CC (p.1 ∪ p.2)) * ((∏ e ∈ p.1, z e) * (∏ e ∈ p.2, z e)) := by
              rw [hpow]
          _ = q ^ Nat.card V * (q ^ CC (p.1 ∪ p.2) * ((∏ e ∈ p.1, z e) * (∏ e ∈ p.2, z e))) := by ring
      · simp
  rw [hbij]
  have hswap : ∀ i ∈ Finset.range 15,
      (∑ j ∈ Finset.range 15,
        if glue4Code i j = k then
          q ^ glue4Excess i j *
            (∑ A₁ ∈ E₁.powerset, if partition a A₁ = safe i then
              OMA.S_random_cluster_connectivity_positive_correlation.weight q z A₁ else 0) *
            (∑ A₂ ∈ E₂.powerset, if partition a A₂ = safe j then
              OMA.S_random_cluster_connectivity_positive_correlation.weight q z A₂ else 0)
        else 0) =
      ∑ p ∈ E₁.powerset ×ˢ E₂.powerset, ∑ j ∈ Finset.range 15,
        if glue4Code i j = k ∧ partition a p.1 = i ∧ partition a p.2 = j then
          q ^ glue4Excess i j *
            OMA.S_random_cluster_connectivity_positive_correlation.weight q z p.1 *
            OMA.S_random_cluster_connectivity_positive_correlation.weight q z p.2
        else 0 := by
    intro i hi
    have hsi : safe i = i := by simp [safe, mem_range.mp hi]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hsj : safe j = j := by simp [safe, mem_range.mp hj]
    rw [hsi, hsj, Finset.sum_product]
    split_ifs with hc
    · simp only [hc, true_and]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A₁ _ => Finset.sum_congr rfl fun A₂ _ => ?_
      by_cases h1 : partition a A₁ = i <;> by_cases h2 : partition a A₂ = j <;> simp [h1, h2]
    · simp [hc]
  have hrhs :
      (∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
        if glue4Code i j = k then
          q ^ glue4Excess i j *
            (∑ A₁ ∈ E₁.powerset, if partition a A₁ = safe i then
              OMA.S_random_cluster_connectivity_positive_correlation.weight q z A₁ else 0) *
            (∑ A₂ ∈ E₂.powerset, if partition a A₂ = safe j then
              OMA.S_random_cluster_connectivity_positive_correlation.weight q z A₂ else 0)
        else 0) =
      ∑ p ∈ E₁.powerset ×ˢ E₂.powerset,
        ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
          if glue4Code i j = k ∧ partition a p.1 = i ∧ partition a p.2 = j then
            q ^ glue4Excess i j *
              OMA.S_random_cluster_connectivity_positive_correlation.weight q z p.1 *
              OMA.S_random_cluster_connectivity_positive_correlation.weight q z p.2
          else 0 := by
    calc (∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15, _)
        = ∑ i ∈ Finset.range 15, ∑ p ∈ E₁.powerset ×ˢ E₂.powerset, ∑ j ∈ Finset.range 15, _ :=
          Finset.sum_congr rfl hswap
      _ = ∑ p ∈ E₁.powerset ×ˢ E₂.powerset, ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15, _ :=
          Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hi : partition a p.1 ∈ Finset.range 15 := mem_range.mpr (partition_lt a p.1)
  have hj : partition a p.2 ∈ Finset.range 15 := mem_range.mpr (partition_lt a p.2)
  rw [Finset.sum_eq_single (partition a p.1)]
  · rw [Finset.sum_eq_single (partition a p.2)]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro h; exact (h hj).elim
  · intro i _ hne
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Ne.symm hne]
  · intro h; exact (h hi).elim

end Glue4Graph

/-! ### Part 3: Concrete barrier witness inside `Eligible (1 / 2)` -/

def z1Nat : ℕ → ℕ
  | 0 => 243 | 1 => 59 | 2 => 47 | 3 => 0 | 4 => 144 | 5 => 47 | 6 => 0
  | 7 => 1 | 8 => 0 | 9 => 59 | 10 => 59 | 11 => 12 | 12 => 1 | 13 => 144 | 14 => 185 | _ => 0

def z1Barrier (i : ℕ) : ℝ := (z1Nat i : ℝ)

def z2Barrier : ℕ → ℝ := permute sw23 z1Barrier

set_option maxHeartbeats 8000000 in
theorem z1Barrier_eligible : Eligible (1 / 2) z1Barrier := by
  refine ⟨by norm_num, by norm_num, fun i => Nat.cast_nonneg _, by norm_num [z1Barrier, z1Nat], ?_⟩
  intro p hp
  simp only [perms, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [w00, x03, x13, x23, x0, y0, Law.upper, Law.fstLower, Law.sndLower, Law.cov,
        permute, turn, z1Barrier, z1Nat] <;>
      norm_num)

theorem z2Barrier_eligible : Eligible (1 / 2) z2Barrier :=
  z1Barrier_eligible.rename sw23 (by decide +kernel)

/-- Exact integer-scaled (`× 8`) values of `glue4 (1 / 2) z1Barrier z2Barrier`. -/
def glue4Z12Scaled (k : ℕ) : ℕ :=
  (List.range 15).foldr (fun i acc =>
    ((List.range 15).foldr (fun j acc2 =>
      if glue4Code i j = k then
        2 ^ (3 - glue4Excess i j) * z1Nat i * z1Nat (turn sw23 j) + acc2
      else acc2) 0) + acc) 0

private lemma glue4Excess_le_three {i j : ℕ} (hi : i < 15) (hj : j < 15) :
    glue4Excess i j ≤ 3 := by
  have h : ∀ i ∈ List.range 15, ∀ j ∈ List.range 15, glue4Excess i j ≤ 3 := by decide +kernel
  exact h i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)

private lemma glue4_z12_eq (k : ℕ) :
    glue4 (1 / 2) z1Barrier z2Barrier k = (glue4Z12Scaled k : ℝ) / 8 := by
  have h8 : (8 : ℝ) ≠ 0 := by norm_num
  rw [eq_div_iff h8]
  unfold glue4 glue4Z12Scaled z2Barrier permute
  rw [Finset.sum_mul]
  have hinner (i : ℕ) (hi : i < 15) :
      (∑ j ∈ Finset.range 15,
        if glue4Code i j = k then (1 / 2 : ℝ) ^ glue4Excess i j * z1Barrier i * z1Barrier (turn sw23 j) else 0) * 8 =
      (((List.range 15).foldr (fun j acc2 =>
        if glue4Code i j = k then
          2 ^ (3 - glue4Excess i j) * z1Nat i * z1Nat (turn sw23 j) + acc2 else acc2) 0 : ℕ) : ℝ) := by
    have hsub : ∀ M : List ℕ, M.Nodup → (∀ j ∈ M, j < 15) →
        (∑ j ∈ M.toFinset,
          if glue4Code i j = k then (1 / 2 : ℝ) ^ glue4Excess i j * z1Barrier i * z1Barrier (turn sw23 j) else 0) * 8 =
        ((M.foldr (fun j acc2 =>
          if glue4Code i j = k then
            2 ^ (3 - glue4Excess i j) * z1Nat i * z1Nat (turn sw23 j) + acc2 else acc2) 0 : ℕ) : ℝ) := by
      intro M hnd hM
      induction M with
      | nil => simp
      | cons j rest ih =>
        rw [List.nodup_cons] at hnd
        have hj : j < 15 := hM j List.mem_cons_self
        have hrest := ih hnd.2 (fun t ht => hM t (List.mem_cons_of_mem _ ht))
        rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1), add_mul, hrest, List.foldr_cons]
        split_ifs with hc
        · push_cast
          have hle : glue4Excess i j ≤ 3 := glue4Excess_le_three hi hj
          have hpow : (1 / 2 : ℝ) ^ glue4Excess i j * 8 = (2 : ℝ) ^ (3 - glue4Excess i j) := by
            have h3 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
            have h2ne : (2 : ℝ) ^ glue4Excess i j ≠ 0 := pow_ne_zero _ (by norm_num)
            rw [h3, one_div, inv_pow, inv_mul_eq_div, div_eq_iff h2ne, ← pow_add,
              Nat.sub_add_cancel hle]
          simp only [z1Barrier]
          have hterm : (1 / 2 : ℝ) ^ glue4Excess i j * ↑(z1Nat i) * ↑(z1Nat (turn sw23 j)) * 8 =
              (2 : ℝ) ^ (3 - glue4Excess i j) * ↑(z1Nat i) * ↑(z1Nat (turn sw23 j)) := by
            rw [← hpow]; ring
          rw [hterm]
        · simp
    have hrf : (List.range 15).toFinset = Finset.range 15 := by ext x; simp
    rw [← hrf]
    exact hsub (List.range 15) List.nodup_range (fun j hj => List.mem_range.mp hj)
  have houter : ∀ L : List ℕ, L.Nodup → (∀ i ∈ L, i < 15) →
      (∑ i ∈ L.toFinset, (∑ j ∈ Finset.range 15,
        if glue4Code i j = k then (1 / 2 : ℝ) ^ glue4Excess i j * z1Barrier i * z1Barrier (turn sw23 j) else 0) * 8) =
      ((L.foldr (fun i acc =>
        ((List.range 15).foldr (fun j acc2 =>
          if glue4Code i j = k then
            2 ^ (3 - glue4Excess i j) * z1Nat i * z1Nat (turn sw23 j) + acc2 else acc2) 0) + acc) 0 : ℕ) : ℝ) := by
    intro L hnd hL
    induction L with
    | nil => simp
    | cons i rest ih =>
      rw [List.nodup_cons] at hnd
      have hi : i < 15 := hL i List.mem_cons_self
      have hrest := ih hnd.2 (fun t ht => hL t (List.mem_cons_of_mem _ ht))
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1), hinner i hi, hrest, List.foldr_cons]
      push_cast
      rfl
  have hrf : (List.range 15).toFinset = Finset.range 15 := by ext x; simp
  rw [← hrf]
  exact houter (List.range 15) List.nodup_range (fun i hi => List.mem_range.mp hi)

private lemma glue4Z12Scaled_vals :
    (List.range 15).map glue4Z12Scaled =
      [2433265, 327598, 327598, 331776, 509184, 233682, 568, 19288,
       568, 443986, 89036, 19288, 89036, 509184, 273800] := by
  decide +kernel

theorem glue4_barrier_cov :
    (w00 (1 / 2) (glue4 (1 / 2) z1Barrier z2Barrier)).cov = -1418551051 / 4 := by
  have hv := glue4Z12Scaled_vals
  have hval (k : ℕ) (hk : k < 15) :
      glue4Z12Scaled k = ([2433265, 327598, 327598, 331776, 509184, 233682, 568, 19288,
        568, 443986, 89036, 19288, 89036, 509184, 273800].getD k 0) := by
    have h0 := congrArg (fun L => L.getD k 0) hv
    simpa [List.getD_eq_getElem?_getD, hk] using h0
  simp only [w00, Law.cov, glue4_z12_eq,
    hval 0 (by omega), hval 1 (by omega), hval 2 (by omega), hval 3 (by omega),
    hval 4 (by omega), hval 5 (by omega), hval 6 (by omega), hval 7 (by omega),
    hval 8 (by omega), hval 9 (by omega), hval 10 (by omega), hval 11 (by omega),
    hval 12 (by omega), hval 13 (by omega), hval 14 (by omega)]
  norm_num

theorem eligible_not_closed_under_glue4 :
    ∃ (q : ℝ) (z₁ z₂ : ℕ → ℝ),
      Eligible q z₁ ∧ Eligible q z₂ ∧ (w00 q (glue4 q z₁ z₂)).cov < 0 := by
  refine ⟨1 / 2, z1Barrier, z2Barrier, z1Barrier_eligible, z2Barrier_eligible, ?_⟩
  rw [glue4_barrier_cov]
  norm_num

end RC.Hub
