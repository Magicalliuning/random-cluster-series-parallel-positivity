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

namespace RC.Hub.Base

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


section
variable {V : Type*} [Finite V] [DecidableEq V]
lemma redundant_insert {A B : Finset (Sym2 V)} (e : Sym2 V) (hab : A ⊆ B)
    (h : CC (insert e A) = CC A) :
    CC (insert e B) = CC B := by
  induction e using Sym2.ind with
  | _ u v =>
    have hu := mem_conn (show s(u,v) ∈ insert s(u,v) A from mem_insert_self _ _)
    have ht := (eq_count_conn (subset_insert _ _) h.symm u v).mpr hu
    simpa only [if_pos (inc_conn hab ht), Nat.add_zero] using count_insert B u v

end

section
variable {V : Type*}
lemma conn_equiv {K : Finset (Sym2 V)} {a b : V} (h : CE a b K) (x : V) :
    CE x a K ↔ CE x b K :=
  ⟨fun hc => SimpleGraph.Reachable.trans hc h,
   fun hc => SimpleGraph.Reachable.trans hc (SimpleGraph.Reachable.symm h)⟩

variable [DecidableEq V]

lemma meets_end {K : Finset (Sym2 V)} {a b u v : V} (hn : ¬ CE a b K)
    (h : CE a b (insert s(u,v) K)) :
    CE a u K ∨ CE a v K := by
  by_contra! hne
  have he := walk_const (fun t => CE a t K) (by
    intro x y he
    rcases mem_insert.mp he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hne.1,hne.2]
    · exact propext (conn_equiv (mem_conn he) a)) h
  exact hn (he.mp SimpleGraph.Reachable.rfl)


lemma conn_add_edge (H : Finset (Sym2 V)) (a b u v : V) :
    CE a b (insert s(u,v) H) ↔
      CE a b H ∨
      CE a u H ∧ CE b v H ∨
      CE a v H ∧ CE b u H := by
  constructor
  · intro h
    by_cases hn : CE a b H
    · exact Or.inl hn
    have hn' : ¬ CE b a H := fun he => hn (SimpleGraph.Reachable.symm he)
    have h₁ := meets_end hn h
    have h₂ := meets_end hn' (SimpleGraph.Reachable.symm h)
    rcases h₁ with ha | ha <;> rcases h₂ with hb | hb
    · exact (hn (SimpleGraph.Reachable.trans ha (SimpleGraph.Reachable.symm hb))).elim
    · exact Or.inr (Or.inl ⟨ha,hb⟩)
    · exact Or.inr (Or.inr ⟨ha,hb⟩)
    · exact (hn (SimpleGraph.Reachable.trans ha (SimpleGraph.Reachable.symm hb))).elim
  · have hs : H ⊆ insert s(u,v) H := subset_insert _ _
    have hu := mem_conn (show s(u,v) ∈ insert s(u,v) H from mem_insert_self _ _)
    rintro (h | ⟨ha,hb⟩ | ⟨ha,hb⟩)
    · exact inc_conn hs h
    · exact SimpleGraph.Reachable.trans (inc_conn hs ha)
        (SimpleGraph.Reachable.trans hu (SimpleGraph.Reachable.symm (inc_conn hs hb)))
    · exact SimpleGraph.Reachable.trans (inc_conn hs ha)
        (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hu)
          (SimpleGraph.Reachable.symm (inc_conn hs hb)))

end

section
variable {α : Type*} [DecidableEq α]

/-- A finite form of the sign argument for gases of disjoint sets with
nonpositive activities. No power-series convergence is needed. -/
lemma gas_inequality (F : Finset α → ℝ) (hF : ∀ S, 0 < F S)
    (gas : ∀ a, ∃ c : Finset α → ℝ, (∀ W, a ∈ W → 0 ≤ c W) ∧
      ∀ S, a ∈ S → F (S.erase a) - F S =
        ∑ W ∈ S.powerset with a ∈ W, c W * F (S \ W)) :
    ∀ T, ∀ S ⊆ T, ∀ W ⊆ S, F T * F (S \ W) ≤ F S * F (T \ W) := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro S hS W hW
    induction W using Finset.induction_on with
    | empty => rw [sdiff_empty,sdiff_empty,mul_comm]
    | @insert a W ha _ =>
      have has := hW (mem_insert_self _ _)
      have hat := hS has
      obtain ⟨c,hc,he⟩ := gas a
      have h₀ : (F (S.erase a) - F S) * F (T.erase a) ≤
          (F (T.erase a) - F T) * F (S.erase a) := by
        rw [he S has,he T hat,sum_mul,sum_mul]
        have hsub : (S.powerset.filter fun R => a ∈ R) ⊆
            (T.powerset.filter fun R => a ∈ R) := by
          intro R hr
          exact mem_filter.mpr ⟨mem_powerset.mpr
            ((mem_powerset.mp (mem_filter.mp hr).1).trans hS),(mem_filter.mp hr).2⟩
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
          (f := fun R => c R * F (T \ R) * F (S.erase a))
          (fun R hr _ => mul_nonneg (mul_nonneg (hc _ (mem_filter.mp hr).2)
            (hF _).le) (hF _).le))
        refine sum_le_sum fun R hr => ?_
        obtain ⟨hR,har⟩ := mem_filter.mp hr
        have h := ih _ (erase_ssubset hat) _ (erase_subset_erase a hS) _
          (erase_subset_erase a (mem_powerset.mp hR))
        have hdiff (U : Finset α) : U.erase a \ R.erase a = U \ R := by
          ext x
          simp only [mem_sdiff,mem_erase]
          grind
        rw [hdiff,hdiff] at h
        rw [mul_assoc,mul_assoc,mul_comm (F (S \ R)),mul_comm (F (T \ R))]
        exact mul_le_mul_of_nonneg_left h (hc R har)
      have h₁ : F T * F (S.erase a) ≤ F S * F (T.erase a) := by linarith
      have h₂ : W ⊆ S.erase a := fun x hx => mem_erase.mpr
        ⟨fun he => ha (he ▸ hx),hW (mem_insert_of_mem hx)⟩
      have h₃ := ih _ (erase_ssubset hat) _ (erase_subset_erase a hS) W h₂
      have hdiff (U : Finset α) : U \ insert a W = U.erase a \ W := by
        ext x
        simp only [mem_sdiff,mem_erase,mem_insert]
        tauto
      rw [hdiff,hdiff]
      apply le_of_mul_le_mul_right _ (hF (T.erase a))
      calc
        _ = F T * (F (T.erase a) * F (S.erase a \ W)) := by ring
        _ ≤ F T * (F (S.erase a) * F (T.erase a \ W)) :=
          mul_le_mul_of_nonneg_left h₃ (hF _).le
        _ = F T * F (S.erase a) * F (T.erase a \ W) := by ring
        _ ≤ F S * F (T.erase a) * F (T.erase a \ W) :=
          mul_le_mul_of_nonneg_right h₁ (hF _).le
        _ = _ := by ring

lemma gas_convolution (F M : Finset α → ℝ) (hF : ∀ S, 0 < F S)
    (hs : ∀ S, F S = ∑ W ∈ S.powerset, M W)
    (hc : ∀ a, ∃ C : Finset α → ℝ, (∀ W, a ∈ W → C W ≤ 0) ∧
      ∀ W, a ∈ W → M W = ∑ T ∈ W.powerset with a ∈ T, C T * M (W \ T)) :
    ∀ T, ∀ S ⊆ T, ∀ W ⊆ S, F T * F (S \ W) ≤ F S * F (T \ W) := by
  apply gas_inequality F hF
  intro a
  obtain ⟨C,hC,h⟩ := hc a
  refine ⟨fun T => - C T,fun W hw => neg_nonneg.mpr (hC W hw),?_⟩
  intro S _
  have h₀ : F S - F (S.erase a) = ∑ W ∈ S.powerset with a ∈ W, M W := by
    have e : (S.erase a).powerset = S.powerset.filter fun W => a ∉ W := by
      ext W
      simp only [mem_powerset,mem_filter,subset_erase]
    rw [hs,hs,e,sub_eq_iff_eq_add]
    exact (sum_filter_add_sum_filter_not S.powerset (fun W => a ∈ W) M).symm
  have h₁ : ∀ W ∈ S.powerset.filter (fun W => a ∈ W),
      M W = ∑ T ∈ S.powerset with a ∈ T, if T ⊆ W then C T * M (W \ T) else 0 := by
    intro W hw
    obtain ⟨hs',ha⟩ := mem_filter.mp hw
    rw [h W ha,← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [mem_filter,mem_powerset]
    exact ⟨fun ht => ⟨⟨ht.1.trans (mem_powerset.mp hs'),ht.2⟩,ht.1⟩,
      fun ht => ⟨ht.2,ht.1.2⟩⟩
  rw [← neg_sub,h₀,sum_congr rfl h₁,sum_comm,← sum_neg_distrib]
  refine sum_congr rfl fun T ht => ?_
  obtain ⟨hT,ha⟩ := mem_filter.mp ht
  have hts := mem_powerset.mp hT
  rw [← sum_filter,neg_mul,hs,mul_sum]
  congr 1
  refine sum_bij' (fun W _ => W \ T) (fun U _ => U ∪ T) ?_ ?_ ?_ ?_ ?_
  · intro W hw
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp
      (mem_filter.mp (mem_filter.mp hw).1).1) (Subset.refl T))
  · intro U hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset ((mem_powerset.mp hu).trans sdiff_subset) hts),
      mem_union_right _ ha⟩,subset_union_right⟩
  · intro W hw
    exact sdiff_union_of_subset (mem_filter.mp hw).2
  · intro U hu
    have he := mem_powerset.mp hu
    ext x
    have h' := @he x
    simp only [mem_union,mem_sdiff] at h' ⊢
    tauto
  · exact fun _ _ => rfl

lemma edge_sum_insert (E : Finset α) (z : α → ℝ) (F : Finset α → ℝ)
    {e : α} (he : e ∉ E) :
    (∑ A ∈ (insert e E).powerset, F A * ∏ a ∈ A, z a) =
      (∑ A ∈ E.powerset, F A * ∏ a ∈ A, z a) +
      z e * ∑ A ∈ E.powerset, F (insert e A) * ∏ a ∈ A, z a := by
  rw [sum_powerset_insert he,mul_sum]
  congr 1
  refine sum_congr rfl fun A ha => ?_
  rw [prod_insert (fun h => he (mem_powerset.mp ha h))]
  ring

lemma inflate_sum (E : Finset α) (z : α → ℝ) (F : Finset α → ℝ) :
    (∑ D ∈ E.powerset, (∑ A ∈ D.powerset, F A * ∏ e ∈ A, (1 + z e)) * ∏ e ∈ D, z e) =
      (∏ e ∈ E, (1 + z e)) * ∑ A ∈ E.powerset, F A * ∏ e ∈ A, z e := by
  induction E using Finset.induction_on generalizing F with
  | empty => simp
  | @insert e E he ih =>
    rw [edge_sum_insert E z (fun D => ∑ A ∈ D.powerset, F A * ∏ i ∈ A, (1 + z i)) he,
      edge_sum_insert E z F he,prod_insert he,ih]
    have h : (∑ D ∈ E.powerset,
          (∑ A ∈ (insert e D).powerset, F A * ∏ i ∈ A, (1 + z i)) * ∏ i ∈ D, z i) =
        (∏ i ∈ E, (1 + z i)) * ∑ A ∈ E.powerset,
          (F A + (1 + z e) * F (insert e A)) * ∏ i ∈ A, z i := by
      rw [← ih]
      refine sum_congr rfl fun D hd => ?_
      rw [edge_sum_insert D (fun i => 1 + z i) F (e := e) (fun h => he (mem_powerset.mp hd h)),
        mul_sum,← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun A _ => ?_
      ring
    rw [h]
    simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    ring

end

section
variable {α V : Type*} [DecidableEq α] [DecidableEq V] [Fintype V]

/-- The alternating sign at cluster weight q-1 follows by deletion and
contraction. We allow a fixed background and a shift in the exponent. -/
lemma tutte_signed (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Finset (Sym2 V)) (k : ℕ) (hk : k ≤ CC (I ∪ E.image f)) :
    0 ≤ (-1:ℝ) ^ (CC (I ∪ E.image f) - k) *
      ∑ A ∈ E.powerset, (q-1) ^ (CC (I ∪ A.image f) - k) *
        ∏ e ∈ A, (1 + z e) := by
  induction E using Finset.induction_on generalizing I with
  | empty =>
    simp only [image_empty,union_empty,powerset_empty,sum_singleton,prod_empty,mul_one,← mul_pow]
    exact pow_nonneg (by linarith) _
  | @insert e E he ih =>
    let J := insert (f e) I
    have hJ (A : Finset α) : I ∪ (insert e A).image f = J ∪ A.image f := by
      rw [image_insert,union_insert]
      exact (insert_union _ _ _).symm
    rw [hJ] at hk
    rw [hJ,edge_sum_insert E (fun i => 1 + z i)
      (fun A => (q-1) ^ (CC (I ∪ A.image f) - k)) he]
    simp only [hJ]
    have hz' : ∀ i ∈ E, 0 ≤ z i := fun i hi => hz i (mem_insert_of_mem hi)
    have hze := hz e (mem_insert_self _ _)
    have hi := ih hz' J hk
    obtain ⟨a,b,heq⟩ : ∃ a b, f e = s(a,b) := by
      induction f e using Sym2.ind with
      | _ a b => exact ⟨a,b,rfl⟩
    have hc (A : Finset α) :
        CC (J ∪ A.image f) +
          (if CE a b (I ∪ A.image f) then 0 else 1) =
            CC (I ∪ A.image f) := by
      rw [show J = insert s(a,b) I by rw [← heq],insert_union]
      exact count_insert _ _ _
    by_cases h : CE a b (I ∪ E.image f)
    · have h' := hc E
      rw [if_pos h,add_zero] at h'
      have hi' := ih hz' I (by omega)
      rw [← h'] at hi'
      rw [mul_add,mul_left_comm _ (1 + z e)]
      exact add_nonneg hi' (mul_nonneg (by linarith) hi)
    have hg : (∑ A ∈ E.powerset, (q-1) ^ (CC (I ∪ A.image f) - k) *
        ∏ i ∈ A, (1 + z i)) =
        (q-1) * ∑ A ∈ E.powerset, (q-1) ^ (CC (J ∪ A.image f) - k) *
        ∏ i ∈ A, (1 + z i) := by
      rw [mul_sum]
      refine sum_congr rfl fun A ha => ?_
      have hs := image_subset_image (f := f) (mem_powerset.mp ha)
      have hh := hc A
      rw [if_neg (fun hi => h (inc_conn (union_subset_union (Subset.refl I) hs) hi))] at hh
      have hb := count_anti (union_subset_union (Subset.refl J) hs)
      rw [show CC (I ∪ A.image f) - k =
        CC (J ∪ A.image f) - k + 1 by omega,pow_succ]
      ring
    rw [hg,← add_mul,mul_left_comm]
    exact mul_nonneg (by linarith) hi

end

section
variable {V W : Type*} [Fintype V] [DecidableEq V] [Finite W]

/-- Expand q for each component contained entirely in S as 1 + (q-1).
The selected components are determined by their union. -/
lemma class_expansion (p : V → W) (hp : Function.Surjective p) (S : Finset V) (q : ℝ) :
    q ^ (Nat.card W - (Sᶜ.image p).card) =
      ∑ T ∈ S.powerset with (∀ x y, p x = p y → (x ∈ T ↔ y ∈ T)),
        (q-1) ^ (T.image p).card := by
  let : Fintype W := Fintype.ofFinite W
  let K := (Sᶜ.image p)ᶜ
  have hc : Nat.card W - (Sᶜ.image p).card = K.card := by rw [Nat.card_eq_fintype_card]; exact (card_compl _).symm
  have he : q ^ K.card = ∑ T ∈ K.powerset, (q-1) ^ T.card := by
    simpa only [prod_const,show (1:ℝ) + (q-1) = q by ring] using
      (prod_one_add (f := fun _ => q-1) K)
  rw [hc,he]
  let L := fun T : Finset W => univ.filter (fun x => p x ∈ T)
  have hi (T : Finset W) : (L T).image p = T := by
    ext x
    obtain ⟨y,rfl⟩ := hp x
    constructor
    · intro hy
      obtain ⟨a,ha,he⟩ := mem_image.mp hy
      exact he ▸ (mem_filter.mp ha).2
    · intro hy
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
  refine sum_bij' (fun T _ => L T) (fun T _ => T.image p) ?_ ?_ (fun _ _ => hi _) ?_ ?_
  · intro T ht
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩
    · intro x hx
      have hk : p x ∈ K := mem_powerset.mp ht (mem_filter.mp hx).2
      by_contra hn
      exact mem_compl.mp hk (mem_image_of_mem p (mem_compl.mpr hn))
    · intro x y heq
      simp only [L,mem_filter,heq,mem_univ]
  · intro T ht
    obtain ⟨hT,hs⟩ := mem_filter.mp ht
    refine mem_powerset.mpr fun x hx => mem_compl.mpr ?_
    intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,hzy⟩ := mem_image.mp h
    exact mem_compl.mp hz (mem_powerset.mp hT ((hs z y hzy).mpr hy))
  · intro T ht
    ext x
    simp only [L,mem_filter,mem_univ,true_and]
    constructor
    · intro h
      obtain ⟨y,hy,heq⟩ := mem_image.mp h
      exact ((mem_filter.mp ht).2 y x heq).mp hy
    · exact mem_image_of_mem _
  · intros
    rw [hi]

end

section
variable {α V : Type*} [DecidableEq α] [DecidableEq V] [Fintype V]

omit [DecidableEq V] [Fintype V] in
lemma counted_quotient {β γ : Type*} (p : V → β) (g : V → γ)
    (S : Finset V) (h : ∀ x ∈ S, ∀ y ∈ S, p x = p y ↔ g x = g y) :
    (S.image p).card = (S.image g).card := by
  have hp : ∀ b ∈ S.image p, ∃ x ∈ S, p x = b := fun _ hb => mem_image.mp hb
  have hg : ∀ c ∈ S.image g, ∃ x ∈ S, g x = c := fun _ hc => mem_image.mp hc
  choose i hi he using hp
  choose j hj hf using hg
  refine card_bij' (fun b hb => g (i b hb)) (fun c hc => p (j c hc))
    (fun b hb => mem_image_of_mem _ (hi b hb))
    (fun c hc => mem_image_of_mem _ (hj c hc)) ?_ ?_
  · intro b hb
    exact ((h _ (hj _ _) _ (hi b hb)).mpr (hf _ _)).trans (he b hb)
  · intro c hc
    exact ((h _ (hi _ _) _ (hj c hc)).mp (he _ _)).trans (hf c hc)

omit [DecidableEq V] [Fintype V] in
lemma isolated_mark {A : Finset (Sym2 V)} {S : Finset V}
    (ha : ∀ x y, s(x,y) ∈ A → x ∈ S ∧ y ∈ S)
    {x y : V} (hx : x ∉ S) (h : CE x y A) : x = y := by
  have hh : (x = x) = (y = x) := walk_const (fun t => t = x) (by
    intro u v huv
    obtain ⟨hu,hv⟩ := ha _ _ huv
    exact propext (by grind)) h
  exact (hh.mp rfl).symm

lemma isolated_count {A : Finset (Sym2 V)} {S : Finset V}
    (ha : ∀ x y, s(x,y) ∈ A → x ∈ S ∧ y ∈ S) :
    (S.image (spanningGraph A).connectedComponentMk).card + Sᶜ.card = CC A := by
  let p := (spanningGraph A).connectedComponentMk
  have hi : Set.InjOn p (↑(Sᶜ) : Set V) := by
    intro x hx y _ hxy
    exact isolated_mark ha (mem_compl.mp hx) (SimpleGraph.ConnectedComponent.exact hxy)
  have hd : Disjoint (S.image p) (Sᶜ.image p) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz'
    obtain ⟨y,hy,hyx⟩ := mem_image.mp hz
    have := isolated_mark ha (mem_compl.mp hx) (SimpleGraph.ConnectedComponent.exact hyx.symm)
    exact mem_compl.mp hx (this ▸ hy)
  have hU : (univ.image p).card = CC A := by
    let : Fintype (spanningGraph A).ConnectedComponent := Fintype.ofFinite _
    rw [image_univ_of_surjective (components_onto A),card_univ]
    exact (Nat.card_eq_fintype_card).symm
  have hu : S ∪ Sᶜ = univ := by ext x; simp
  rw [← hU,← hu,image_union,card_union_of_disjoint hd,card_image_of_injOn hi]

omit [Fintype V] in
lemma side_reach {A B : Finset (Sym2 V)} {S : Finset V}
    (ha : ∀ x y, s(x,y) ∈ A → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x,y) ∈ B → x ∉ S ∧ y ∉ S)
    {x y : V} (hx : x ∈ S) (h : CE x y (A ∪ B)) :
    y ∈ S ∧ CE x y A := by
  let p := (spanningGraph A).connectedComponentMk
  let g := fun t => if t ∈ S then some (p t) else none
  have he : g x = g y := walk_const g (by
    intro u v huv
    rcases mem_union.mp huv with h' | h'
    · obtain ⟨hu,hv⟩ := ha _ _ h'
      simp only [g,if_pos hu,if_pos hv]
      exact congrArg some (SimpleGraph.ConnectedComponent.sound (mem_conn h'))
    · obtain ⟨hu,hv⟩ := hb _ _ h'
      simp only [g,if_neg hu,if_neg hv]) h
  by_cases hy : y ∈ S
  · simp only [g,if_pos hx,if_pos hy,Option.some.injEq] at he
    exact ⟨hy, SimpleGraph.ConnectedComponent.exact he⟩
  · simp only [g,if_pos hx,if_neg hy,reduceCtorEq] at he

omit [DecidableEq α] in
lemma local_endpoints (f : α → Sym2 V) {A E : Finset α} {S : Finset V}
    (h : A ⊆ E.filter (fun i => ∀ x ∈ f i, x ∈ S)) :
    ∀ x y, s(x,y) ∈ A.image f → x ∈ S ∧ y ∈ S := by
  intro x y he
  obtain ⟨i,hi,heq⟩ := mem_image.mp he
  have hc := (mem_filter.mp (h hi)).2
  rw [heq] at hc
  exact ⟨hc x (by simp),hc y (by simp)⟩

omit [DecidableEq α] in
lemma localized_disjoint (f : α → Sym2 V) (E : Finset α)
    {S T : Finset V} (hd : Disjoint S T) :
    Disjoint (E.filter fun i => ∀ x ∈ f i, x ∈ S) (E.filter fun i => ∀ x ∈ f i, x ∈ T) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨x,hx⟩ : ∃ x, x ∈ f i := by
    induction f i using Sym2.ind with
    | _ a b => exact ⟨a,by simp⟩
  exact Finset.disjoint_left.mp hd ((mem_filter.mp hi).2 x hx) ((mem_filter.mp hj).2 x hx)

lemma shore_count {A B : Finset (Sym2 V)} {S : Finset V}
    (ha : ∀ x y, s(x,y) ∈ A → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x,y) ∈ B → x ∉ S ∧ y ∉ S) :
    (S.image (spanningGraph (A ∪ B)).connectedComponentMk).card =
      CC A - Sᶜ.card := by
  have he : (S.image (spanningGraph (A ∪ B)).connectedComponentMk).card =
      (S.image (spanningGraph A).connectedComponentMk).card := by
    apply counted_quotient
    intro x hx y _
    rw [SimpleGraph.ConnectedComponent.eq,SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h => (side_reach ha hb hx h).2, inc_conn subset_union_left⟩
  rw [he,← isolated_count ha]
  omega

lemma disjoint_count {S T : Finset V} (hd : Disjoint S T)
    {A B : Finset (Sym2 V)}
    (ha : ∀ x y, s(x,y) ∈ A → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x,y) ∈ B → x ∈ T ∧ y ∈ T) :
    CC (A ∪ B) - (S ∪ T)ᶜ.card =
      CC A - Sᶜ.card + (CC B - Tᶜ.card) := by
  have ha' (x y) (h : s(x,y) ∈ A) : x ∉ T ∧ y ∉ T :=
    ⟨fun g => Finset.disjoint_left.mp hd (ha _ _ h).1 g,fun g => Finset.disjoint_left.mp hd (ha _ _ h).2 g⟩
  have hb' (x y) (h : s(x,y) ∈ B) : x ∉ S ∧ y ∉ S :=
    ⟨fun g => Finset.disjoint_left.mp hd g (hb _ _ h).1,fun g => Finset.disjoint_left.mp hd g (hb _ _ h).2⟩
  have hc : ∀ x y, s(x,y) ∈ A ∪ B → x ∈ S ∪ T ∧ y ∈ S ∪ T := by
    intro x y h
    rcases mem_union.mp h with h | h
    · exact ⟨mem_union_left _ (ha _ _ h).1,mem_union_left _ (ha _ _ h).2⟩
    · exact ⟨mem_union_right _ (hb _ _ h).1,mem_union_right _ (hb _ _ h).2⟩
  let p := (spanningGraph (A ∪ B)).connectedComponentMk
  have himg : Disjoint (S.image p) (T.image p) := by
    refine Finset.disjoint_left.mpr ?_
    intro z h h'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨y,hy,hyx⟩ := mem_image.mp h'
    exact Finset.disjoint_left.mp hd
      (side_reach ha hb' hx (SimpleGraph.ConnectedComponent.exact hyx.symm)).1 hy
  have h₀ := isolated_count hc
  rw [image_union,card_union_of_disjoint himg] at h₀
  have h₁ := shore_count hb ha'
  rw [union_comm B A] at h₁
  rw [← h₀,← shore_count ha hb',← h₁,Nat.add_sub_cancel]

lemma cut_localize (f : α → Sym2 V) (E : Finset α)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S))
    (S : Finset V) :
    let p := fun A : Finset α => (spanningGraph (A.image f)).connectedComponentMk
    (E.powerset.filter fun A => ∀ x y, p A x = p A y → (x ∈ S ↔ y ∈ S)) =
      (L S ∪ L Sᶜ).powerset := by
  intro p
  rw [hl,hl]
  ext A
  simp only [mem_filter,mem_powerset]
  constructor
  · rintro ⟨ha,h⟩ i hi
    have hc (x y) (hx : x ∈ f i) (hy : y ∈ f i) : x ∈ S ↔ y ∈ S := by
      have hh : CE x y (A.image f) := by
        have hmem := mem_image_of_mem f hi
        generalize f i = e at hmem hx hy
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Sym2.mem_iff] at hx hy
          rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
          · exact SimpleGraph.Reachable.rfl
          · exact mem_conn hmem
          · exact SimpleGraph.Reachable.symm (mem_conn hmem)
          · exact SimpleGraph.Reachable.rfl
      exact h x y (SimpleGraph.ConnectedComponent.sound hh)
    by_cases hw : ∀ x ∈ f i, x ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨ha hi,hw⟩)
    push Not at hw
    obtain ⟨x,hx,hn⟩ := hw
    exact mem_union_right _ (mem_filter.mpr ⟨ha hi,fun y hy =>
      mem_compl.mpr (fun hm => hn ((hc x y hx hy).mpr hm))⟩)
  · intro ha
    refine ⟨ha.trans (union_subset (filter_subset _ _) (filter_subset _ _)),?_⟩
    intro x y heq
    apply Iff.of_eq
    refine walk_const (A := A.image f) (fun u => u ∈ S) ?_
      (SimpleGraph.ConnectedComponent.exact heq)
    intro u v huv
    obtain ⟨i,hi,he⟩ := mem_image.mp huv
    rcases mem_union.mp (ha hi) with h | h <;> have hh := (mem_filter.mp h).2 <;> rw [he] at hh
    · exact propext ⟨fun _ => hh v (by simp),fun _ => hh u (by simp)⟩
    · have h₀ := mem_compl.mp (hh u (by simp))
      have h₁ := mem_compl.mp (hh v (by simp))
      exact propext (iff_of_false h₀ h₁)

lemma cut_sum (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S))
    (S : Finset V) (t : ℝ) :
    let p := fun A : Finset α => (spanningGraph (A.image f)).connectedComponentMk
    (∑ A ∈ E.powerset with (∀ x y, p A x = p A y → (x ∈ S ↔ y ∈ S)),
      t ^ (S.image (p A)).card * ∏ i ∈ A, z i) =
    (∏ i ∈ L Sᶜ, (1 + z i)) * ∑ A ∈ (L S).powerset,
      t ^ (CC (A.image f) - Sᶜ.card) * ∏ i ∈ A, z i := by
  intro p
  have hd : Disjoint (L S) (L Sᶜ) := by
    rw [hl,hl]
    exact localized_disjoint f E (Finset.disjoint_left.mpr fun _ h h' => mem_compl.mp h' h)
  have he := cut_localize f E L hl S
  dsimp only at he
  unfold p
  rw [he,separate_sum hd,prod_one_add,mul_comm,sum_mul_sum]
  refine sum_congr rfl fun A ha => sum_congr rfl fun B hb => ?_
  have h₀ := mem_powerset.mp ha
  have h₁ := mem_powerset.mp hb
  have hd' := Disjoint.mono h₀ h₁ hd
  rw [hl] at h₀ h₁
  have h₂ := local_endpoints f h₀
  have h₃ := local_endpoints f h₁
  have h₄ := shore_count (B := B.image f) h₂ (fun x y h =>
      ⟨mem_compl.mp (h₃ x y h).1,mem_compl.mp (h₃ x y h).2⟩)
  rw [image_union,h₄,prod_union hd',mul_assoc]

omit [DecidableEq α] in
lemma gas_scaling (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (hz : ∀ i ∈ E, 0 ≤ z i)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S)) :
    ∃ d : Finset V → ℝ, (∀ S, 0 ≤ d S) ∧
      (∀ S T, Disjoint S T → d (S ∪ T) = d S * d T) ∧
      ∀ S, (∏ i ∈ L Sᶜ, (1 + z i)) =
        (∏ i ∈ E, (1 + z i)) * d S * ∏ i ∈ L S, (1 + z i) := by
  have hedge : ∀ i, ∃ u v, f i = s(u,v) := by
    intro i
    induction f i using Sym2.ind with
    | _ u v => exact ⟨u,v,rfl⟩
  choose u v huv using hedge
  let g (S : Finset V) (i : α) (t : V) := if t ∈ S then (1 + z i)⁻¹ else (1 : ℝ)
  let d (S : Finset V) := ∏ i ∈ E, g S i (u i) * g S i (v i)
  refine ⟨d,?_,?_,?_⟩
  · intro S
    refine prod_nonneg fun i hi => ?_
    have h (a : V) : 0 ≤ g S i a := by
      unfold g
      split
      · exact inv_nonneg.mpr (add_nonneg zero_le_one (hz i hi))
      · exact zero_le_one
    exact mul_nonneg (h _) (h _)
  · intro S T hd
    unfold d
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have h (x : V) : g (S ∪ T) i x = g S i x * g T i x := by
      by_cases h : x ∈ S
      · have ht : x ∉ T := fun h' => Finset.disjoint_left.mp hd h h'
        simp [g,h,ht]
      · simp [g,h]
    rw [h,h]
    ring
  · intro S
    unfold d
    rw [hl,hl,prod_filter,prod_filter,← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have h : 1 + z i ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (hz i hi)).ne'
    have hlocal (T : Finset V) : (∀ x ∈ f i, x ∈ T) ↔ (u i ∈ T ∧ v i ∈ T) := by
      rw [huv]
      simp only [Sym2.mem_iff]
      constructor
      · exact fun g => ⟨g _ (Or.inl rfl),g _ (Or.inr rfl)⟩
      · rintro ⟨ha,hb⟩ x (rfl|rfl) <;> assumption
    simp only [hlocal]
    by_cases hu : u i ∈ S <;> by_cases hv : v i ∈ S <;>
      simp [g,hu,hv,h]

lemma gas_signs (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S))
    (d : Finset V → ℝ) (hd : ∀ S, 0 ≤ d S)
    (hm : ∀ S T, Disjoint S T → d (S ∪ T) = d S * d T) :
    let w := fun (S : Finset V) (D : Finset α) =>
      d S * ((∑ A ∈ D.powerset, (q-1) ^ (CC (A.image f) - Sᶜ.card) *
        ∏ i ∈ A, (1 + z i)) * ∏ i ∈ D, z i)
    (∀ S T, Disjoint S T → ∀ D ⊆ L S, ∀ J ⊆ L T,
      w (S ∪ T) (D ∪ J) = w S D * w T J) ∧
    ∀ a, ∀ S, a ∈ S → ∀ D ⊆ L S, (∀ y ∈ S, CE a y (D.image f)) → w S D ≤ 0 := by
  intro w
  constructor
  · intro S T hst D hD J hJ
    rw [hl] at hD hJ
    have hj := Disjoint.mono hD hJ (localized_disjoint f E hst)
    have h₀ :
        (∑ A ∈ (D ∪ J).powerset, (q-1) ^ (CC (A.image f) - (S ∪ T)ᶜ.card) *
            ∏ i ∈ A, (1 + z i)) =
          (∑ A ∈ D.powerset, (q-1) ^ (CC (A.image f) - Sᶜ.card) *
            ∏ i ∈ A, (1 + z i)) *
          ∑ A ∈ J.powerset, (q-1) ^ (CC (A.image f) - Tᶜ.card) *
            ∏ i ∈ A, (1 + z i) := by
      rw [separate_sum hj,sum_mul_sum]
      refine sum_congr rfl fun A ha => sum_congr rfl fun B hb => ?_
      have hs := (mem_powerset.mp ha).trans hD
      have ht := (mem_powerset.mp hb).trans hJ
      rw [image_union,disjoint_count hst (local_endpoints f hs) (local_endpoints f ht),
        pow_add,prod_union (Disjoint.mono (mem_powerset.mp ha) (mem_powerset.mp hb) hj)]
      ring
    unfold w
    rw [h₀,hm _ _ hst,prod_union hj]
    ring
  · intro a S ha D hD hc
    rw [hl] at hD
    have hde : D ⊆ E := hD.trans (filter_subset _ _)
    let p := (spanningGraph (D.image f)).connectedComponentMk
    have he : S.image p = {p a} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_image_of_mem _ ha))
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_singleton.mpr (SimpleGraph.ConnectedComponent.sound
        (SimpleGraph.Reachable.symm (hc x hx)))
    have hcnt := isolated_count (local_endpoints f hD)
    rw [he,card_singleton] at hcnt
    have hi := tutte_signed f D z q hq hq' (fun i h => hz i (hde h)) ∅ Sᶜ.card (by
      rw [empty_union]; omega)
    simp only [empty_union,show CC (D.image f) - Sᶜ.card = 1 by omega,
      pow_one,neg_one_mul,neg_nonneg] at hi
    exact mul_nonpos_of_nonneg_of_nonpos (hd S)
      (mul_nonpos_of_nonpos_of_nonneg hi (prod_nonneg fun i h => hz i (hde h)))

lemma gas_expansion (f : α → Sym2 V) (E : Finset α) (z : α → ℝ) (q : ℝ)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S))
    (d : Finset V → ℝ)
    (hd : ∀ S, (∏ i ∈ L Sᶜ, (1 + z i)) =
        (∏ i ∈ E, (1 + z i)) * d S * ∏ i ∈ L S, (1 + z i)) :
    let p := fun A : Finset α => (spanningGraph (A.image f)).connectedComponentMk
    let Z := fun U : Finset V => ∑ A ∈ E.powerset,
      q ^ (CC (A.image f) - (Uᶜ.image (p A)).card) * ∏ i ∈ A, z i
    let w := fun (S : Finset V) (D : Finset α) =>
      d S * ((∑ A ∈ D.powerset, (q-1) ^ (CC (A.image f) - Sᶜ.card) *
        ∏ i ∈ A, (1 + z i)) * ∏ i ∈ D, z i)
    ∀ U, Z U = (∏ i ∈ E, (1 + z i)) *
      ∑ S ∈ U.powerset, ∑ D ∈ (L S).powerset, w S D := by
  intro p Z w U
  have he (A : Finset α) : q ^ (CC (A.image f) - (Uᶜ.image (p A)).card) =
      ∑ S ∈ U.powerset with (∀ x y, p A x = p A y → (x ∈ S ↔ y ∈ S)),
        (q-1) ^ (S.image (p A)).card :=
    class_expansion (p A) (components_onto _) U q
  unfold Z
  simp only [he,sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter]
  have h := cut_sum f E z L hl S (q-1)
  dsimp only at h
  unfold p w
  rw [h,hd,← mul_sum,inflate_sum]
  ring

lemma gas_fiber (f : α → Sym2 V) (E : Finset α)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S))
    {W T : Finset V} (ht : T ⊆ W) {a : V} (ha : a ∈ T) :
    ((L W).powerset.filter fun D => W.filter (fun y => CE a y (D.image f)) = T) =
      (L T ∪ L (W \ T)).powerset.filter (fun D => ∀ y ∈ T, CE a y (D.image f)) := by
  ext D
  simp only [mem_filter,mem_powerset]
  constructor
  · rintro ⟨hd,hc⟩
    have hm (x : V) : x ∈ T ↔ x ∈ W ∧ CE a x (D.image f) := by
      conv_lhs => rw [← hc]
      exact mem_filter
    refine ⟨?_,fun y hy => ((hm y).mp hy).2⟩
    intro i hi
    rw [hl,hl]
    rw [hl] at hd
    obtain ⟨he,h⟩ := mem_filter.mp (hd hi)
    have H (x y) (hx : x ∈ f i) (hy : y ∈ f i) : CE x y (D.image f) := by
      have hmem := mem_image_of_mem f hi
      generalize f i = e at hmem hx hy
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.mem_iff] at hx hy
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
        · exact SimpleGraph.Reachable.rfl
        · exact mem_conn hmem
        · exact SimpleGraph.Reachable.symm (mem_conn hmem)
        · exact SimpleGraph.Reachable.rfl
    by_cases hw : ∀ x ∈ f i, x ∈ T
    · exact mem_union_left _ (mem_filter.mpr ⟨he,hw⟩)
    push Not at hw
    obtain ⟨x,hx,hn⟩ := hw
    refine mem_union_right _ (mem_filter.mpr ⟨he,fun y hy => mem_sdiff.mpr ⟨h y hy,?_⟩⟩)
    intro hyt
    exact hn ((hm x).mpr ⟨h x hx,SimpleGraph.Reachable.trans ((hm y).mp hyt).2 (H _ _ hy hx)⟩)
  · rintro ⟨hd,hc⟩
    have hmono (S U : Finset V) (hs : S ⊆ U) : L S ⊆ L U := by
      rw [hl,hl]
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,fun v hv => hs ((mem_filter.mp hi).2 v hv)⟩
    refine ⟨hd.trans (union_subset (hmono _ _ ht) (hmono _ _ sdiff_subset)),?_⟩
    have hsub : W \ T ⊆ Tᶜ := fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
    have h₀ : D ∈ (L T ∪ L Tᶜ).powerset := mem_powerset.mpr (hd.trans
      (union_subset_union (Subset.refl _) (hmono _ _ hsub)))
    have hh := cut_localize f E L hl T
    dsimp only at hh
    rw [← hh] at h₀
    ext y
    rw [mem_filter]
    exact ⟨fun h => ((mem_filter.mp h₀).2 a y
        (SimpleGraph.ConnectedComponent.sound h.2)).mp ha,
      fun h => ⟨ht h,hc y h⟩⟩

lemma gas_collect (f : α → Sym2 V) (E : Finset α)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S))
    (w : Finset V → Finset α → ℝ)
    (hw : (∀ S T, Disjoint S T → ∀ D ⊆ L S, ∀ J ⊆ L T,
      w (S ∪ T) (D ∪ J) = w S D * w T J) ∧
    ∀ a, ∀ S, a ∈ S → ∀ D ⊆ L S, (∀ y ∈ S, CE a y (D.image f)) → w S D ≤ 0) :
    let M := fun S => ∑ D ∈ (L S).powerset, w S D
    ∀ a, ∃ C : Finset V → ℝ, (∀ W, a ∈ W → C W ≤ 0) ∧
      ∀ W, a ∈ W → M W = ∑ T ∈ W.powerset with a ∈ T, C T * M (W \ T) := by
  intro M a
  let C := fun S => ∑ D ∈ (L S).powerset with (∀ y ∈ S, CE a y (D.image f)), w S D
  refine ⟨C,?_,?_⟩
  · intro W ha
    refine sum_nonpos fun D hd => ?_
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    exact hw.2 a W ha D (mem_powerset.mp hd) h
  intro W ha
  let g := fun D : Finset α => W.filter (fun y => CE a y (D.image f))
  have hg (D : Finset α) (_ : D ∈ (L W).powerset) :
      g D ∈ W.powerset.filter fun T => a ∈ T := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
      mem_filter.mpr ⟨ha,SimpleGraph.Reachable.rfl⟩⟩
  unfold C M
  rw [← sum_fiberwise_of_maps_to hg]
  refine sum_congr rfl fun T ht => ?_
  obtain ⟨ht,hat⟩ := mem_filter.mp ht
  have ht' := mem_powerset.mp ht
  have hd : Disjoint T (W \ T) := disjoint_sdiff_self_right
  have hd' : Disjoint (L T) (L (W \ T)) := by
    rw [hl,hl]
    exact localized_disjoint f E hd
  unfold g
  rw [gas_fiber f E L hl ht' hat,sum_filter,separate_sum hd',sum_filter,sum_mul_sum]
  refine sum_congr rfl fun D hD => sum_congr rfl fun J hJ => ?_
  have h₀ := mem_powerset.mp hD
  have h₁ := mem_powerset.mp hJ
  have h₂ := hw.1 _ _ hd _ h₀ _ h₁
  rw [union_comm T,sdiff_union_of_subset ht'] at h₂
  rw [hl] at h₀ h₁
  have h₃ := local_endpoints f h₀
  have h₄ := local_endpoints f h₁
  have h₅ (x y) (h : s(x,y) ∈ J.image f) : x ∉ T ∧ y ∉ T :=
    ⟨(mem_sdiff.mp (h₄ x y h).1).2,(mem_sdiff.mp (h₄ x y h).2).2⟩
  have he : (∀ y ∈ T, CE a y (D.image f ∪ J.image f)) ↔
      (∀ y ∈ T, CE a y (D.image f)) :=
    ⟨fun h y hy => (side_reach h₃ h₅ hat (h y hy)).2,
      fun h y hy => inc_conn subset_union_left (h y hy)⟩
  rw [← image_union] at he
  rw [ite_mul,zero_mul]
  exact if_congr he h₂ rfl

/-- Wiring a larger set has diminishing returns. This finite proof of
the incident-edge inequality is inspired by the negative-activity
expansion of Bencs, Borbényi and Csikvári, arXiv:2612.19358, Section 4.
Each edge has its own weight. Repeated and degenerate labels are allowed. -/
lemma wiring_inequality (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ i ∈ E, 0 ≤ z i) :
    let p := fun A : Finset α => (spanningGraph (A.image f)).connectedComponentMk
    let Z := fun U : Finset V => ∑ A ∈ E.powerset,
      q ^ (CC (A.image f) - (Uᶜ.image (p A)).card) * ∏ i ∈ A, z i
    ∀ T, ∀ S ⊆ T, ∀ W ⊆ S, Z T * Z (S \ W) ≤ Z S * Z (T \ W) := by
  intro p Z
  let L := fun S : Finset V => E.filter (fun i => ∀ x ∈ f i, x ∈ S)
  obtain ⟨d,hd,hm,hw⟩ := gas_scaling f E z hz L (fun _ => rfl)
  let w := fun (S : Finset V) (D : Finset α) =>
    d S * ((∑ A ∈ D.powerset, (q-1) ^ (CC (A.image f) - Sᶜ.card) *
      ∏ i ∈ A, (1 + z i)) * ∏ i ∈ D, z i)
  let M := fun S => ∑ D ∈ (L S).powerset, w S D
  let F := fun S : Finset V => ∑ T ∈ S.powerset, M T
  let P := ∏ i ∈ E, (1 + z i)
  have he (S) : Z S = P * F S := gas_expansion f E z q L (fun _ => rfl) d hw S
  have hp : 0 < P := prod_pos fun i hi => add_pos_of_pos_of_nonneg zero_lt_one (hz i hi)
  have hf (S : Finset V) : 0 < F S := by
    apply pos_of_mul_pos_right _ hp.le
    rw [← he]
    unfold Z
    refine sum_pos' (fun A ha => mul_nonneg (pow_nonneg hq.le _) (prod_nonneg
      fun i hi => hz i (mem_powerset.mp ha hi))) ?_
    exact ⟨∅,mem_powerset.mpr (empty_subset _),mul_pos (pow_pos hq _) (by simp)⟩
  have hc := gas_convolution F M hf (fun _ => rfl) (gas_collect f E L (fun _ => rfl) w
    (gas_signs f E z q hq hq' hz L (fun _ => rfl) d hd hm))
  intro T S hs W hw'
  rw [he,he,he,he,mul_mul_mul_comm P (F T),mul_mul_mul_comm P (F S)]
  exact mul_le_mul_of_nonneg_left (hc T S hs W hw') (mul_nonneg hp.le hp.le)

omit [Fintype V] in
lemma star_reach (A : Finset (Sym2 V)) (a : V) (S : Finset V) (b : V) :
    let p := (spanningGraph A).connectedComponentMk
    CE a b (A ∪ S.image (fun v => s(a,v))) ↔ p b ∈ (insert a S).image p := by
  intro p
  let W := (insert a S).image p
  have ha : p a ∈ W := mem_image_of_mem _ (mem_insert_self _ _)
  constructor
  · intro h
    have hc : (p a ∈ W) = (p b ∈ W) := walk_const (fun t => p t ∈ W) (by
      intro u v huv
      rcases mem_union.mp huv with h' | h'
      · have he : p u = p v := SimpleGraph.ConnectedComponent.sound (mem_conn h')
        rw [he]
      obtain ⟨i,hi,he⟩ := mem_image.mp h'
      have hi' : p i ∈ W := mem_image_of_mem _ (mem_insert_of_mem hi)
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact propext (by tauto)) h
    exact hc.mp ha
  · intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    have h₀ : CE a i (A ∪ S.image (fun v => s(a,v))) := by
      rcases mem_insert.mp hi with rfl | hi
      · exact SimpleGraph.Reachable.rfl
      · exact mem_conn (mem_union_right _ (mem_image_of_mem (fun v => s(a,v)) hi))
    exact SimpleGraph.Reachable.trans h₀ (inc_conn subset_union_left
      (SimpleGraph.ConnectedComponent.exact he))

lemma star_count (A : Finset (Sym2 V)) (a : V) (S : Finset V) :
    let p := (spanningGraph A).connectedComponentMk
    CC (A ∪ S.image (fun v => s(a,v))) =
      CC A - ((insert a S).image p).card + 1 := by
  intro p
  have hb (T : Finset V) : (T.image p).card ≤ CC A := by
    let : Fintype (spanningGraph A).ConnectedComponent := Fintype.ofFinite _
    exact (card_le_univ _).trans_eq Nat.card_eq_fintype_card.symm
  induction S using Finset.induction_on with
  | empty =>
    have := hb {a}
    simp only [image_singleton,card_singleton] at this
    simp only [image_empty,union_empty,insert_empty_eq,image_singleton,card_singleton]
    omega
  | @insert b S _ ih =>
    rw [image_insert,union_insert,insert_comm a b,image_insert]
    have hi := count_insert (A ∪ S.image (fun v => s(a,v))) a b
    have he := star_reach A a S b
    by_cases h : p b ∈ (insert a S).image p
    · rw [if_pos (he.mpr h)] at hi
      rw [insert_eq_of_mem h]
      omega
    · rw [if_neg (fun hw => h (he.mp hw))] at hi
      rw [card_insert_of_notMem h]
      have h' := hb (insert b (insert a S))
      rw [image_insert,card_insert_of_notMem h] at h'
      omega

lemma wiring_arbitrary (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ i ∈ E, 0 ≤ z i) :
    let p := fun A : Finset α => (spanningGraph (A.image f)).connectedComponentMk
    let Z := fun U : Finset V => ∑ A ∈ E.powerset,
      q ^ (CC (A.image f) - (Uᶜ.image (p A)).card) * ∏ i ∈ A, z i
    ∀ T, ∀ S ⊆ T, ∀ W, Z T * Z (S \ W) ≤ Z S * Z (T \ W) := by
  intro p Z T S hs W
  have hm {A B : Finset V} (h : A ⊆ B) : Z B ≤ Z A := by
    refine sum_le_sum fun R hr => mul_le_mul_of_nonneg_right ?_
      (prod_nonneg fun i hi => hz i (mem_powerset.mp hr hi))
    have hi : Bᶜ ⊆ Aᶜ := fun x hx => mem_compl.mpr (fun ha => mem_compl.mp hx (h ha))
    have hc := card_le_card (image_subset_image (f := p R) hi)
    exact pow_le_pow_of_le_one hq.le hq' (by omega)
  have hh : Z T * Z (S \ (S ∩ W)) ≤ Z S * Z (T \ (S ∩ W)) :=
    wiring_inequality f E z q hq hq' hz T S hs _ inter_subset_left
  rw [show S \ (S ∩ W) = S \ W by ext x; simp only [mem_sdiff,mem_inter]; tauto] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (hm ?_) ?_)
  · intro x hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun h => (mem_sdiff.mp hx).2 (mem_inter.mp h).2⟩
  · exact sum_nonneg fun A ha => mul_nonneg (pow_nonneg hq.le _) (prod_nonneg
      fun i hi => hz i (mem_powerset.mp ha hi))

/-- The two edges being forced have one common endpoint. -/
lemma incident_force (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (a b c : V) :
    let Z := fun I : Finset (Sym2 V) => ∑ A ∈ E.powerset,
      q ^ CC (I ∪ A.image f) * ∏ i ∈ A, z i
    Z ∅ * Z {s(a,b),s(a,c)} ≤ Z {s(a,b)} * Z {s(a,c)} := by
  intro Z
  let p := fun A : Finset α => (spanningGraph (A.image f)).connectedComponentMk
  let F := fun U : Finset V => ∑ A ∈ E.powerset,
    q ^ (CC (A.image f) - (Uᶜ.image (p A)).card) * ∏ i ∈ A, z i
  have he (S : Finset V) :
      Z (S.image (fun v => s(a,v))) = q * F (insert a S)ᶜ := by
    unfold F Z
    rw [mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [union_comm,star_count,compl_compl,pow_succ]
    unfold p
    ring
  have ht : ({a,b} : Finset V)ᶜ ⊆ ({a} : Finset V)ᶜ := by
    intro x hx
    exact mem_compl.mpr fun h => mem_compl.mp hx (mem_insert.mpr (Or.inl (mem_singleton.mp h)))
  have h : F {a}ᶜ * F ({a,b}ᶜ \ {c}) ≤ F {a,b}ᶜ * F ({a}ᶜ \ {c}) :=
    wiring_arbitrary f E z q hq hq' hz _ _ ht {c}
  have hw (U : Finset V) : Uᶜ \ {c} = (insert c U)ᶜ := by
    ext x; simp only [mem_compl,mem_sdiff,mem_insert,mem_singleton]; tauto
  rw [hw,hw,insert_comm c a,Finset.pair_comm c b,Finset.pair_comm c a] at h
  have h₀ := he ∅
  have h₁ := he {b}
  have h₂ := he {c}
  have h₃ := he {b,c}
  simp only [image_empty,image_insert,image_singleton,insert_empty_eq] at h₀ h₁ h₂ h₃
  rw [h₀,h₁,h₂,h₃,mul_mul_mul_comm q (F {a}ᶜ),mul_mul_mul_comm q (F {a,b}ᶜ)]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg hq.le hq.le)

end

section
variable {V : Type*} [Finite V] [DecidableEq V]

lemma incident_background (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Finset (Sym2 V)) (a b u v : V) (hu : CE a u I) :
    let Z := fun I : Finset (Sym2 V) => ∑ A ∈ E.powerset,
      q ^ CC (I ∪ A) * ∏ i ∈ A, z i
    Z I * Z (insert s(a,b) (insert s(u,v) I)) ≤
      Z (insert s(a,b) I) * Z (insert s(u,v) I) := by
  intro Z
  obtain ⟨n,p,hp,hk⟩ := number_classes I
  let f := Sym2.map p
  let W := fun J : Finset (Sym2 (Fin n)) => ∑ A ∈ E.powerset,
      q ^ CC (J ∪ A.image f) * ∏ i ∈ A, z i
  have he (J : Finset (Sym2 V)) : Z (J ∪ I) = W (J.image f) := by
    refine sum_congr rfl fun A _ => ?_
    have h : CC (J ∪ I ∪ A) = CC (J.image f ∪ A.image f) := by
      rw [union_comm J I,union_assoc,← image_union]
      exact count_of_quot _ _ p hp (contract_event I _ p hp hk)
    rw [h]
  have h₀ := he ∅
  have h₁ := he {s(a,b)}
  have h₂ := he {s(u,v)}
  have h₃ := he {s(a,b),s(u,v)}
  have hpu := ((hk _ _).mpr hu).symm
  simp only [empty_union,image_empty,insert_union,singleton_union,image_insert,
    image_singleton,f,Sym2.map_mk,hpu] at h₀ h₁ h₂ h₃
  rw [h₀,h₁,h₂,h₃]
  exact incident_force f E z q hq hq' hz (p a) (p b) (p v)

lemma mass_wiring (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (I : Finset (Sym2 V)) (a b : V) :
    let Z := fun I : Finset (Sym2 V) => ∑ A ∈ E.powerset,
      q ^ CC (I ∪ A) * ∏ i ∈ A, z i
    let M := fun (I : Finset (Sym2 V)) (a b : V) => ∑ A ∈ E.powerset,
      if CE a b (I ∪ A) then q ^ CC (I ∪ A) * ∏ i ∈ A, z i else 0
    (1-q) * M I a b = Z I - q * Z (insert s(a,b) I) := by
  intro Z M
  unfold Z M
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  have h := count_insert (I ∪ A) a b
  rw [insert_union]
  by_cases hc : CE a b (I ∪ A)
  · rw [if_pos hc,add_zero] at h
    rw [if_pos hc,h]
    ring
  · rw [if_neg hc] at h
    rw [if_neg hc,← h,pow_succ]
    ring

/-- Forcing an edge at an endpoint of a query can only increase its
connection probability, even if an arbitrary set is already forced. -/
lemma incident_mono (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Finset (Sym2 V)) (a b u v : V) (hu : CE a u I) :
    let Z := fun I : Finset (Sym2 V) => ∑ A ∈ E.powerset,
      q ^ CC (I ∪ A) * ∏ i ∈ A, z i
    let M := fun (I : Finset (Sym2 V)) (a b : V) => ∑ A ∈ E.powerset,
      if CE a b (I ∪ A) then q ^ CC (I ∪ A) * ∏ i ∈ A, z i else 0
    M I a b * Z (insert s(u,v) I) ≤ M (insert s(u,v) I) a b * Z I := by
  intro Z M
  have h : Z I * Z (insert s(a,b) (insert s(u,v) I)) ≤
      Z (insert s(a,b) I) * Z (insert s(u,v) I) :=
    incident_background E z q hq hq'.le hz I a b u v hu
  have hm (J) : (1-q) * M J a b = Z J - q * Z (insert s(a,b) J) := mass_wiring E z q J a b
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hq')
  rw [← mul_assoc,← mul_assoc,hm,hm]
  linarith only [mul_le_mul_of_nonneg_left h hq.le]

lemma mix_aligned {x y w p X Y W P r : ℝ} (hp : 0 < p) (hP : 0 < P) (hr : 0 ≤ r)
    (h : x*y ≤ w*p) (H : X*Y ≤ W*P) (hx : x*P ≤ X*p) (hy : y*P ≤ Y*p) :
    (x + r*X) * (y + r*Y) ≤ (w + r*W) * (p + r*P) := by
  have hh : x*Y + X*y ≤ w*P + W*p := by
    apply le_of_mul_le_mul_left _ (mul_pos hp hP)
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
      mul_le_mul_of_nonneg_left h (sq_nonneg P),mul_le_mul_of_nonneg_left H (sq_nonneg p)]
  linarith only [h,mul_le_mul_of_nonneg_left hh hr,mul_le_mul_of_nonneg_left H (sq_nonneg r)]

lemma edge_peel (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Finset (Sym2 V)) (a b c d : V) (e : Sym2 V) (he : e ∉ E) (hw : 0 ≤ z e)
    (h₁ : ∃ u v, e = s(u,v) ∧ CE a u I)
    (h₂ : ∃ u v, e = s(u,v) ∧ CE c u I) :
    let μ := fun (H I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    let M := fun (H I : Finset (Sym2 V)) (a b c d : V) =>
      μ H I (CE a b) * μ H I (CE c d) ≤
        μ H I (fun A => CE a b A ∧ CE c d A) * μ H I (fun _ => True)
    M E I a b c d → M E (insert e I) a b c d → M (insert e E) I a b c d := by
  intro μ M h₀ h
  have hi (X : Finset (Sym2 V) → Prop) :
      μ (insert e E) I X = μ E I X + z e * μ E (insert e I) X := by
    unfold μ
    rw [edge_sum_insert E z (fun A => if X (I ∪ A) then q ^ CC (I ∪ A) else 0) he]
    simp only [union_insert,insert_union]
  have hp (J : Finset (Sym2 V)) : 0 < μ E J (fun _ => True) := by
    unfold μ
    simp only [if_pos trivial]
    refine sum_pos' (fun A ha => mul_nonneg (pow_nonneg hq.le _) (prod_nonneg
      fun i hi => hz i (mem_powerset.mp ha hi))) ?_
    exact ⟨∅,mem_powerset.mpr (empty_subset _),mul_pos (pow_pos hq _) (by simp)⟩
  have hm (x y : V) (hx : ∃ u v, e = s(u,v) ∧ CE x u I) :
      μ E I (CE x y) * μ E (insert e I) (fun _ => True) ≤
        μ E (insert e I) (CE x y) * μ E I (fun _ => True) := by
    obtain ⟨u,v,rfl,hu⟩ := hx
    simpa only [μ,if_pos trivial,ite_mul,zero_mul] using incident_mono E z q hq hq' hz I x y u v hu
  unfold M
  simp only [hi]
  exact mix_aligned (hp _) (hp _) hw h₀ h (hm a b h₁) (hm c d h₂)

omit [Finite V] in
lemma no_exit (I E : Finset (Sym2 V)) (a : V)
    (hn : ¬ ∃ e ∈ E, ∃ u v, e = s(u,v) ∧ CE a u I)
    {A : Finset (Sym2 V)} (ha : A ⊆ E) {b : V}
    (h : CE a b (I ∪ A)) : CE a b I := by
  have he : CE a a I = CE a b I := walk_const (CE a · I)
    (by
      intro u v huv
      rcases mem_union.mp huv with hi | hw
      · have hv := mem_conn hi
        exact propext ⟨fun hu => SimpleGraph.Reachable.trans hu hv,fun hu =>
          SimpleGraph.Reachable.trans hu (SimpleGraph.Reachable.symm hv)⟩
      exact propext (iff_of_false (fun hu => hn ⟨_,ha hw,u,v,rfl,hu⟩)
          (fun hv => hn ⟨_,ha hw,v,u,Sym2.eq_swap,hv⟩))) h
  exact he.mp SimpleGraph.Reachable.rfl

/-- Two queried connections starting in the same fixed component
are positively correlated. There are no size or sparsity assumptions. -/
lemma common_terminal (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Finset (Sym2 V)) (a b c d : V) (hac : CE a c I) :
    let μ := fun (H I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    let M := fun (H I : Finset (Sym2 V)) (a b c d : V) =>
      μ H I (CE a b) * μ H I (CE c d) ≤
        μ H I (fun A => CE a b A ∧ CE c d A) * μ H I (fun _ => True)
    M E I a b c d := by
  intro μ M
  induction E using Finset.strongInductionOn generalizing I with
  | _ E ih =>
    by_cases h : ∃ e ∈ E, ∃ u v, e = s(u,v) ∧ CE a u I
    · obtain ⟨e,he,u,v,heq,hu⟩ := h
      have hh := erase_ssubset he
      have hz' : ∀ i ∈ E.erase e, 0 ≤ z i := fun i h => hz i (hh.1 h)
      have hcu := SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hac) hu
      have hp := edge_peel (E.erase e) z q hq hq' hz' I a b c d e (notMem_erase _ _) (hz e he)
        ⟨u,v,heq,hu⟩ ⟨u,v,heq,hcu⟩ (ih _ hh hz' I hac)
        (ih _ hh hz' (insert e I) (inc_conn (subset_insert _ _) hac))
      rw [insert_erase he] at hp
      exact hp
    have hc (X : Finset (Sym2 V) → Prop) : μ E I (fun A => CE a b A ∧ X A) =
        if CE a b I then μ E I X else 0 := by
      by_cases hw : CE a b I
      · rw [if_pos hw]
        refine sum_congr rfl fun A _ => ?_
        simp only [inc_conn (subset_union_left (s₁ := I) (s₂ := A)) hw,true_and]
      rw [if_neg hw]
      refine sum_eq_zero fun A ha => ?_
      have hn : ¬ CE a b (I ∪ A) :=
        fun h' => hw (no_exit I E a h (mem_powerset.mp ha) h')
      simp only [hn,false_and,if_neg (not_false),zero_mul]
    have ht := hc (fun _ => True)
    simp only [and_true] at ht
    unfold M
    rw [ht,hc]
    split <;> simp [mul_comm]

end

section
variable {V : Type*} [Finite V] [DecidableEq V]

lemma pin_pos (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hz : ∀ i ∈ E, 0 ≤ z i) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    (∀ I, 0 < μ I (fun _ => True)) ∧ ∀ I P, 0 ≤ μ I P := by
  intro μ
  have hw (A) (ha : A ∈ E.powerset) : 0 ≤ ∏ i ∈ A, z i :=
    prod_nonneg (fun i hi => hz i (mem_powerset.mp ha hi))
  constructor
  · intro I
    simp only [μ,if_pos trivial]
    refine sum_pos' (fun A ha => mul_nonneg (pow_nonneg hq.le _) (hw A ha)) ?_
    exact ⟨∅,mem_powerset.mpr (empty_subset _),mul_pos (pow_pos hq _) (by simp)⟩
  · intro I P
    refine sum_nonneg fun A ha => mul_nonneg ?_ (hw A ha)
    split <;> first | exact pow_nonneg hq.le _ | exact le_rfl

lemma pin_diff (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    ∀ I (P Q : Finset (Sym2 V) → Prop), μ I (fun A => ¬ P A ∧ Q A) = μ I Q - μ I (fun A => P A ∧ Q A) := by
  intro μ I P Q
  unfold μ
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun A ha => ?_
  by_cases h : P (I ∪ A) <;> simp [h]

lemma pin_compl (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    ∀ I (P : Finset (Sym2 V) → Prop), μ I (fun A => ¬ P A) = μ I (fun _ => True) - μ I P := by
  intro μ I P
  unfold μ
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun A ha => ?_
  by_cases h : P (I ∪ A) <;> simp [h]

lemma pin_force (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ) (a b : V) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    ∀ I, q * μ (insert s(a,b) I) (fun _ => True) = q * μ I (fun _ => True) +
      (1-q) * μ I (fun A => ¬ CE a b A) := by
  intro μ I
  have h : (1-q)*μ I (CE a b) =
      μ I (fun _ => True) - q*μ (insert s(a,b) I) (fun _ => True) := by
    simpa only [μ,if_pos trivial,ite_mul,zero_mul] using mass_wiring E z q I a b
  rw [show μ I (fun A => ¬ CE a b A) =
      μ I (fun _ => True) - μ I (CE a b) from pin_compl E z q I _]
  linarith

lemma pin_mono (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i) (a b u v : V) (I : Finset (Sym2 V))
    (h : CE a u I) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    μ I (CE a b) * μ (insert s(u,v) I) (fun _ => True) ≤
      μ (insert s(u,v) I) (CE a b) * μ I (fun _ => True) := by
  intro μ
  simpa only [μ,if_pos trivial,ite_mul,zero_mul] using incident_mono E z q hq hq' hz I a b u v h


end
end RC.Hub.Base
