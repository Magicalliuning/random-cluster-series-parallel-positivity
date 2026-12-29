import Original
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Selected components of @0thomas's R2 (#351913). Apache-2.0.
-- Source https://github.com/lefttosolve2/open-math-agents/blob/0d6b8b3a04986ddcd470e84d5a2814847bc513d3/reductions/random-cluster-connectivity-positive-correlation.R2.lean
-- Git blob 1c5de3e722083e64ee2c92fb4b964fe62477c7d6. Import adjusted to definitions only.

open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE

namespace OMA.R_random_cluster_connectivity_positive_correlation_R2

section
variable {V W : Type*}

lemma walk_const {A : Finset (Sym2 V)} (f : V → W)
    (hf : ∀ a b, s(a,b) ∈ A → f a = f b)
    {a b : V} (h : CE a b A) : f a = f b := by
  unfold CE at h
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ adj ih => exact ih.trans (hf _ _ ((SimpleGraph.fromEdgeSet_adj _).mp adj).1)

lemma mem_conn {A : Finset (Sym2 V)} {a b : V} (h : s(a,b) ∈ A) :
    CE a b A := by
  by_cases hab : a = b
  · subst b
    exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨h,hab⟩)

lemma inc_conn {A B : Finset (Sym2 V)} {a b : V}
    (h : A ⊆ B) (ha : CE a b A) : CE a b B :=
  SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr h)) ha

lemma components_onto (A : Finset (Sym2 V)) :
    Function.Surjective (spanningGraph A).connectedComponentMk :=
  fun c => SimpleGraph.ConnectedComponent.ind (fun x => ⟨x,rfl⟩) c

lemma count_bound [Finite V] (A : Finset (Sym2 V)) : CC A ≤ Nat.card V :=
  Nat.card_le_card_of_surjective _ (components_onto A)

/-- Contracting a fixed set of edges preserves every query. Extra edges can
be mapped to loops or have equal images, with no injectivity restriction. -/
lemma contract_event [DecidableEq V] [DecidableEq W] (I A : Finset (Sym2 V)) (p : V → W) (hp : Function.Surjective p)
    (hk : ∀ a b, p a = p b ↔ CE a b I) (a b : V) :
    CE a b (I ∪ A) ↔ CE (p a) (p b) (A.image (Sym2.map p)) := by
  let G := spanningGraph (I ∪ A)
  let Q := spanningGraph (A.image (Sym2.map p))
  constructor
  · intro h
    apply SimpleGraph.ConnectedComponent.exact
    refine walk_const (fun x => Q.connectedComponentMk (p x)) ?_ h
    intro x y he
    rcases mem_union.mp he with hi | ha
    · rw [(hk x y).mpr (mem_conn hi)]
    · apply SimpleGraph.ConnectedComponent.sound
      exact mem_conn (mem_image.mpr ⟨s(x,y), ha, Sym2.map_mk p x y⟩)
  · intro h
    obtain ⟨r, hr⟩ := hp.hasRightInverse
    let g : W → G.ConnectedComponent := fun w => G.connectedComponentMk (r w)
    have hl (x : V) : g (p x) = G.connectedComponentMk x :=
      SimpleGraph.ConnectedComponent.sound
        (inc_conn subset_union_left ((hk _ _).mp (hr (p x))))
    apply SimpleGraph.ConnectedComponent.exact
    change G.connectedComponentMk a = G.connectedComponentMk b
    rw [← hl, ← hl]
    refine walk_const g ?_ h
    intro u v he
    obtain ⟨e, he, heq⟩ := mem_image.mp he
    induction e using Sym2.ind with
    | _ x y =>
      have he' : g (p x) = g (p y) := by
        rw [hl, hl]
        exact SimpleGraph.ConnectedComponent.sound (mem_conn (mem_union_right _ he))
      rw [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact he'
      · exact he'.symm

lemma count_of_quot [Finite V] [Finite W] (A : Finset (Sym2 V)) (B : Finset (Sym2 W))
    (p : V → W) (hp : Function.Surjective p)
    (h : ∀ a b, CE a b A ↔ CE (p a) (p b) B) :
    CC A = CC B := by
  let f : (spanningGraph A).ConnectedComponent → (spanningGraph B).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift (fun x => (spanningGraph B).connectedComponentMk (p x))
      (fun x y w _ => SimpleGraph.ConnectedComponent.sound ((h x y).mp w.reachable))
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro c d
    refine SimpleGraph.ConnectedComponent.ind₂ ?_ c d
    intro x y he
    exact SimpleGraph.ConnectedComponent.sound
      ((h x y).mpr (SimpleGraph.ConnectedComponent.exact he))
  · intro c
    obtain ⟨y,rfl⟩ := components_onto B c
    obtain ⟨x,rfl⟩ := hp y
    exact ⟨(spanningGraph A).connectedComponentMk x, rfl⟩

end

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma color_insert {e : α} {H : Finset α} (he : e ∉ H) (F : Finset α → Finset α → ℝ) :
    ∑ S ∈ (insert e H).powerset, F S (insert e H \ S) =
      (∑ S ∈ H.powerset, F S (insert e (H \ S))) +
      ∑ S ∈ H.powerset, F (insert e S) (H \ S) := by
  rw [sum_powerset_insert he]
  congr 1
  · exact sum_congr rfl fun S hS => by
      rw [insert_sdiff_of_notMem H (show e ∉ S from fun h => he (mem_powerset.mp hS h))]
  · exact sum_congr rfl fun S _ => by rw [insert_sdiff_insert, sdiff_insert_of_notMem he]

lemma color_injective {H : Finset α} {f : α → β} (hf : Set.InjOn f ↑H)
    (F : Finset β → Finset β → ℝ) :
    (∑ S ∈ H.powerset, F (S.image f) ((H \ S).image f)) =
      ∑ S ∈ (H.image f).powerset, F S (H.image f \ S) := by
  have sub {A B : Finset α} (ha : A ∈ H.powerset) (hb : B ∈ H.powerset)
      (he : A.image f = B.image f) : A ⊆ B := by
    intro x hx
    have him := mem_image_of_mem f hx
    rw [he] at him
    obtain ⟨y,hy,hxy⟩ := mem_image.mp him
    rwa [← hf (mem_powerset.mp hb hy) (mem_powerset.mp ha hx) hxy]
  have hi : Set.InjOn (fun s => s.image f) (↑H.powerset : Set (Finset α)) := by
    intro A hA B hB h
    exact Subset.antisymm (sub hA hB h) (sub hB hA h.symm)
  rw [powerset_image, sum_image hi]
  refine sum_congr rfl fun S hS => ?_
  rw [image_sdiff_of_injOn hf (mem_powerset.mp hS)]


end

section
universe u
variable {V : Type u} {W : Type*} [Finite V] [DecidableEq V]

omit [DecidableEq V] in
lemma count_class (A : Finset (Sym2 V)) (p : V → W) (hp : Function.Surjective p)
    (h : ∀ a b, p a = p b ↔ CE a b A) :
    CC A = Nat.card W := by
  let f : (spanningGraph A).ConnectedComponent → W :=
    SimpleGraph.ConnectedComponent.lift p (fun x y w _ => (h x y).mpr w.reachable)
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro c d
    refine SimpleGraph.ConnectedComponent.ind₂ ?_ c d
    intro x y he
    exact SimpleGraph.ConnectedComponent.sound ((h x y).mp he)
  · intro c
    obtain ⟨x,rfl⟩ := hp c
    exact ⟨(spanningGraph A).connectedComponentMk x, rfl⟩

omit [DecidableEq V] in
lemma count_empty : CC (∅ : Finset (Sym2 V)) = Nat.card V := by
  refine count_class ∅ id Function.surjective_id ?_
  intro a b
  constructor
  · intro h
    change a = b at h
    subst b
    exact SimpleGraph.Reachable.rfl
  · exact walk_const id (by simp)

lemma count_insert (A : Finset (Sym2 V)) (a b : V) :
    CC (insert s(a,b) A) + (if CE a b A then 0 else 1) =
      CC A := by
  let C := (spanningGraph A).ConnectedComponent
  let p : V → C := (spanningGraph A).connectedComponentMk
  have hp : Function.Surjective p := components_onto A
  have he (x y : V) : p x = p y ↔ CE x y A :=
    SimpleGraph.ConnectedComponent.eq
  let B := insert s(a,b) A
  have hi : A ⊆ B := subset_insert _ _
  have ext_conn {x y : V} (h : p x = p y) : CE x y B :=
    inc_conn hi ((he _ _).mp h)
  have extend {T : Type u} (f : C → T) (hf : f (p a) = f (p b)) {x y : V}
      (h : CE x y B) : f (p x) = f (p y) := by
    refine walk_const (fun v => f (p v)) ?_ h
    intro v w hmem
    rcases mem_insert.mp hmem with heq | hm
    · rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hf
      · exact hf.symm
    · exact congrArg f ((he _ _).mpr (mem_conn hm))
  by_cases hab : CE a b A
  · rw [if_pos hab, add_zero]
    refine count_class B p hp ?_
    exact fun _ _ => ⟨ext_conn,extend id ((he _ _).mpr hab)⟩
  · rw [if_neg hab]
    have hn : p a ≠ p b := fun h => hab ((he _ _).mp h)
    let T := {z : C // z ≠ p b}
    let f : C → T := fun z => if h : z = p b then ⟨p a, hn⟩ else ⟨z,h⟩
    have hfab : f (p a) = f (p b) := by simp [f,hn]
    have fs : Function.Surjective f := by
      intro z
      refine ⟨z.1, ?_⟩
      simp only [f,dif_neg z.2]
      rfl
    have hpath (x v : V) (hx : (f (p x)).1 = p v) : CE x v B := by
      by_cases h : p x = p b
      · simp only [f,dif_pos h] at hx
        have hba : CE a b B := mem_conn (mem_insert_self _ _)
        exact SimpleGraph.Reachable.trans (ext_conn h)
          (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hba) (ext_conn hx))
      · simp only [f,dif_neg h] at hx
        exact ext_conn hx
    have hc : CC B = Nat.card T := by
      apply count_class B (f ∘ p) (fs.comp hp)
      intro x y
      refine ⟨fun h => ?_,extend f hfab⟩
      obtain ⟨v,hv⟩ := hp (f (p y)).1
      change f (p x) = f (p y) at h
      exact SimpleGraph.Reachable.trans (hpath x v (by rw [h,hv]))
        (SimpleGraph.Reachable.symm (hpath y v hv.symm))
    rw [hc]
    let : Finite C := Finite.of_surjective _ hp
    let : Fintype C := Fintype.ofFinite C
    let : Nonempty C := ⟨p a⟩
    have hs : Fintype.card {z : C // z = p b} = 1 := by simp
    have ht : Nat.card T = Nat.card C - 1 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype_compl (fun z : C => z = p b), hs]
    exact ht ▸ Nat.sub_add_cancel (Nat.card_pos (α := C))

end

section
variable {V : Type*} [Finite V] [DecidableEq V]

lemma count_anti {A B : Finset (Sym2 V)} (hab : A ⊆ B) :
    CC B ≤ CC A := by
  suffices h : ∀ R : Finset (Sym2 V), CC (R ∪ A) ≤ CC A by
    simpa only [sdiff_union_of_subset hab] using h (B \ A)
  intro R
  induction R using Finset.induction_on with
  | empty => simp
  | @insert e R _ ih =>
    rw [insert_union]
    induction e using Sym2.ind with
    | _ a b => exact le_trans (Nat.le.intro (count_insert (R ∪ A) a b)) ih

/-- Subadditivity of graphic rank, or nonnegativity of the dimension of
the intersection of the red and blue edge spans. -/
lemma rank_union (R B : Finset (Sym2 V)) :
    CC R + CC B ≤ Nat.card V + CC (R ∪ B) := by
  induction R using Finset.induction_on with
  | empty => rw [count_empty, empty_union]
  | @insert e R _ ih =>
    rw [insert_union]
    induction e using Sym2.ind with
    | _ a b =>
      have hr := count_insert R a b
      have hb := count_insert (R ∪ B) a b
      by_cases h : CE a b R
      · rw [if_pos h] at hr
        rw [if_pos (inc_conn subset_union_left h)] at hb
        omega
      · rw [if_neg h] at hr
        split at hb <;> omega

lemma rank_size (R : Finset (Sym2 V)) :
    Nat.card V ≤ R.card + CC R := by
  induction R using Finset.induction_on with
  | empty => simp [count_empty]
  | @insert e R he ih =>
    rw [card_insert_of_notMem he]
    induction e using Sym2.ind with
    | _ a b =>
      have h := count_insert R a b
      split at h <;> omega


lemma eq_count_conn {A H : Finset (Sym2 V)} (ha : A ⊆ H)
    (hk : CC A = CC H) (a b : V) :
    CE a b A ↔ CE a b H := by
  refine ⟨inc_conn ha,fun hh => ?_⟩
  have h := count_anti (insert_subset_insert s(a,b) ha)
  have h₁ := count_insert A a b
  have h₂ := count_insert H a b
  rw [if_pos hh] at h₂
  by_contra hn
  rw [if_neg hn] at h₁
  omega

lemma rank_gain {A B : Finset (Sym2 V)} (hab : A ⊆ B) (C : Finset (Sym2 V)) :
    CC B + CC (C ∪ A) ≤
      CC A + CC (C ∪ B) := by
  induction C using Finset.induction_on with
  | empty => simp [add_comm]
  | @insert e C _ ih =>
    rw [insert_union, insert_union]
    induction e using Sym2.ind with
    | _ a b =>
      have hr := count_insert (C ∪ A) a b
      have hb := count_insert (C ∪ B) a b
      by_cases h : CE a b (C ∪ A)
      · rw [if_pos h] at hr
        rw [if_pos (inc_conn (union_subset_union (Subset.refl C) hab) h)] at hb
        omega
      · rw [if_neg h] at hr
        split at hb <;> omega

lemma covered_count (I K : Finset (Sym2 V))
    (h : ∀ u v, s(u,v) ∈ K → CE u v I) :
    CC (I ∪ K) = CC I := by
  induction K using Finset.induction_on with
  | empty => rw [union_empty]
  | @insert e K _ ih =>
    induction e using Sym2.ind with
    | _ u v =>
      have hi := count_insert (I ∪ K) u v
      rw [if_pos (inc_conn subset_union_left (h u v (mem_insert_self _ _))),add_zero] at hi
      rw [union_insert,hi]
      exact ih fun a b ha => h a b (mem_insert_of_mem ha)

end

section
variable {α : Type*} [DecidableEq α]


lemma separate_sum {P Q : Finset α} (hd : Disjoint P Q) (w : Finset α → ℝ) :
    (∑ R ∈ (P ∪ Q).powerset, w R) =
      ∑ A ∈ P.powerset, ∑ B ∈ Q.powerset, w (A ∪ B) := by
  rw [← sum_product P.powerset Q.powerset (fun p => w (p.1 ∪ p.2))]
  symm
  refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun R _ => (R ∩ P, R ∩ Q)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A,B⟩ h
    simp only [mem_product,mem_powerset] at h ⊢
    exact union_subset_union h.1 h.2
  · intro R _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨A,B⟩ h
    simp only [mem_product,mem_powerset] at h
    apply Prod.ext <;> change _ ∩ _ = _ <;> ext x <;>
      have ha := @h.1 x <;> have hb := @h.2 x <;> have hd' := @Finset.disjoint_left.mp hd x <;>
      simp only [mem_inter,mem_union] <;> grind
  · intro R h
    ext x
    have hs := mem_powerset.mp h
    have := @hs x
    simp only [mem_union,mem_inter] at this ⊢
    grind
  · exact fun _ _ => rfl


lemma color_compl {P Q A B : Finset α} (hd : Disjoint P Q) (ha : A ⊆ P) (hb : B ⊆ Q) :
    (P ∪ Q) \ (A ∪ B) = (P \ A) ∪ (Q \ B) := by
  ext x
  have ha' := @ha x
  have hb' := @hb x
  have hd' := @Finset.disjoint_left.mp hd x
  simp only [mem_sdiff,mem_union]
  grind

end

section
variable {α V W : Type*} [DecidableEq α]

lemma number_classes [Finite V] (I : Finset (Sym2 V)) :
    ∃ (n : ℕ) (p : V → Fin n), Function.Surjective p ∧
        ∀ x y, p x = p y ↔ CE x y I := by
  let C := (spanningGraph I).ConnectedComponent
  let : Finite C := Finite.of_surjective _ (components_onto I)
  let : Fintype C := Fintype.ofFinite C
  let e := Fintype.equivFin C
  exact ⟨_,e ∘ (spanningGraph I).connectedComponentMk, e.surjective.comp (components_onto I),
    fun _ _ => e.injective.eq_iff.trans SimpleGraph.ConnectedComponent.eq⟩


end

/-- Top moment. Among complementary pairs of spanning forests, the
agreements of two strict connection preferences are at least as numerous
as disagreements.
The identities with component counts allow isolated vertices. -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
      a ≠ b → c ≠ d → s(a,b) ≠ s(c,d) →
      s(a,b) ∉ H → s(c,d) ∉ H →
      connectivityEvent a b H → connectivityEvent c d H →
      (∀ u v, s(u,v) ∈ H → u ≠ v ∧ connectivityEvent u v (H.erase s(u,v))) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H) →
      (∀ P ⊂ H, P.Nonempty → componentCount P + componentCount (H \ P) <
        n + componentCount H) →
      (∀ P ⊂ H, 2 ≤ P.card → connectivityEvent a b (H \ P) → connectivityEvent c d (H \ P) →
        componentCount P + componentCount (H \ P) + 1 < n + componentCount H) →
      H.card ≤ 3 * (H.card + componentCount H - n) + 1 →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ connectivityEvent a b U ∧ ¬ connectivityEvent c d U ∧
      connectivityEvent a b (insert f U) ∧ connectivityEvent c d (insert f U)) →
      3 < H.card + componentCount H - n →
      H.card + componentCount H - n + 2 < n - componentCount H →
      let x := fun A => if connectivityEvent a b A then (1:ℤ) else 0
      let y := fun A => if connectivityEvent c d A then (1:ℤ) else 0
      0 ≤ ∑ R ∈ H.powerset with
          R.card + componentCount R = n ∧ (H \ R).card + componentCount (H \ R) = n,
        (x R - x (H \ R)) * (y R - y (H \ R))

/-- Lower positive moments. Each coloring contributes with multiplicity
choose(L-1,j), where L is the dimension of the intersection of the edge spans.
The upper bounds omit all orders settled by the rank estimates. -/
def H2 : Prop :=
  ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
      a ≠ b → c ≠ d → s(a,b) ≠ s(c,d) →
      s(a,b) ∉ H → s(c,d) ∉ H →
      connectivityEvent a b H → connectivityEvent c d H →
      (∀ u v, s(u,v) ∈ H → u ≠ v ∧ connectivityEvent u v (H.erase s(u,v))) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H) →
      (∀ P ⊂ H, P.Nonempty → componentCount P + componentCount (H \ P) <
        n + componentCount H) →
      (∀ P ⊂ H, 2 ≤ P.card → connectivityEvent a b (H \ P) → connectivityEvent c d (H \ P) →
        componentCount P + componentCount (H \ P) + 1 < n + componentCount H) →
      H.card ≤ 3 * (H.card + componentCount H - n) + 1 →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ connectivityEvent a b U ∧ ¬ connectivityEvent c d U ∧
      connectivityEvent a b (insert f U) ∧ connectivityEvent c d (insert f U)) →
      5 < n - componentCount H →
      3 < H.card + componentCount H - n →
      ∀ j : ℕ, 0 < j → j + 1 < H.card + componentCount H - n →
      j + 3 ≤ n - componentCount H →
      let x := fun A => if connectivityEvent a b A then (1:ℤ) else 0
      let y := fun A => if connectivityEvent c d A then (1:ℤ) else 0
      0 ≤ ∑ R ∈ H.powerset,
        let B := H \ R
        let L := n + componentCount H - (componentCount R + componentCount B)
        ((L - 1).choose j : ℤ) * ((x R - x B) * (y R - y B))

end OMA.R_random_cluster_connectivity_positive_correlation_R2
