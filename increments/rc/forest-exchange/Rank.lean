import Original
import Mathlib.Tactic.Linarith
/- Component lemmas adapted from @0thomas's reduction R2 (#351913).
   lefttosolve2/open-math-agents, reductions/random-cluster-connectivity-positive-correlation.R2.lean
   Git blob 1c5de3e722083e64ee2c92fb4b964fe62477c7d6. Namespaced separately and built against definitions only. -/
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Rank
section
variable {V W : Type*}
lemma walk_const {A : Finset (Sym2 V)} (f : V → W)
    (hf : ∀ a b, s(a,b) ∈ A → f a = f b)
    {a b : V} (h : connectivityEvent a b A) : f a = f b := by
  unfold connectivityEvent at h
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ adj ih => exact ih.trans (hf _ _ ((SimpleGraph.fromEdgeSet_adj _).mp adj).1)

lemma mem_conn {A : Finset (Sym2 V)} {a b : V} (h : s(a,b) ∈ A) :
    connectivityEvent a b A := by
  by_cases hab : a = b
  · subst b
    exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨h,hab⟩)

lemma inc_conn {A B : Finset (Sym2 V)} {a b : V}
    (h : A ⊆ B) (ha : connectivityEvent a b A) : connectivityEvent a b B :=
  SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr h)) ha

lemma components_onto (A : Finset (Sym2 V)) :
    Function.Surjective (spanningGraph A).connectedComponentMk :=
  fun c => SimpleGraph.ConnectedComponent.ind (fun x => ⟨x,rfl⟩) c

end

section
universe u
variable {V : Type u} {W : Type*} [Finite V] [DecidableEq V]

omit [DecidableEq V] in
lemma count_class (A : Finset (Sym2 V)) (p : V → W) (hp : Function.Surjective p)
    (h : ∀ a b, p a = p b ↔ connectivityEvent a b A) :
    componentCount A = Nat.card W := by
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

lemma count_insert (A : Finset (Sym2 V)) (a b : V) :
    componentCount (insert s(a,b) A) + (if connectivityEvent a b A then 0 else 1) =
      componentCount A := by
  let C := (spanningGraph A).ConnectedComponent
  let p : V → C := (spanningGraph A).connectedComponentMk
  have hp : Function.Surjective p := components_onto A
  have he (x y : V) : p x = p y ↔ connectivityEvent x y A :=
    SimpleGraph.ConnectedComponent.eq
  let B := insert s(a,b) A
  have hi : A ⊆ B := subset_insert _ _
  have ext_conn {x y : V} (h : p x = p y) : connectivityEvent x y B :=
    inc_conn hi ((he _ _).mp h)
  have extend {T : Type u} (f : C → T) (hf : f (p a) = f (p b)) {x y : V}
      (h : connectivityEvent x y B) : f (p x) = f (p y) := by
    refine walk_const (fun v => f (p v)) ?_ h
    intro v w hmem
    rcases mem_insert.mp hmem with heq | hm
    · rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hf
      · exact hf.symm
    · exact congrArg f ((he _ _).mpr (mem_conn hm))
  by_cases hab : connectivityEvent a b A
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
    have hpath (x v : V) (hx : (f (p x)).1 = p v) : connectivityEvent x v B := by
      by_cases h : p x = p b
      · simp only [f,dif_pos h] at hx
        have hba : connectivityEvent a b B := mem_conn (mem_insert_self _ _)
        exact SimpleGraph.Reachable.trans (ext_conn h)
          (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hba) (ext_conn hx))
      · simp only [f,dif_neg h] at hx
        exact ext_conn hx
    have hc : componentCount B = Nat.card T := by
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
    componentCount B ≤ componentCount A := by
  suffices h : ∀ R : Finset (Sym2 V), componentCount (R ∪ A) ≤ componentCount A by
    simpa only [sdiff_union_of_subset hab] using h (B \ A)
  intro R
  induction R using Finset.induction_on with
  | empty => simp
  | @insert e R _ ih =>
    rw [insert_union]
    induction e using Sym2.ind with
    | _ a b => exact le_trans (Nat.le.intro (count_insert (R ∪ A) a b)) ih

lemma eq_count_conn {A H : Finset (Sym2 V)} (ha : A ⊆ H)
    (hk : componentCount A = componentCount H) (a b : V) :
    connectivityEvent a b A ↔ connectivityEvent a b H := by
  refine ⟨inc_conn ha,fun hh => ?_⟩
  have h := count_anti (insert_subset_insert s(a,b) ha)
  have h₁ := count_insert A a b
  have h₂ := count_insert H a b
  rw [if_pos hh] at h₂
  by_contra hn
  rw [if_neg hn] at h₁
  omega

lemma redundant_insert {A B : Finset (Sym2 V)} (e : Sym2 V) (hab : A ⊆ B)
    (h : componentCount (insert e A) = componentCount A) :
    componentCount (insert e B) = componentCount B := by
  induction e using Sym2.ind with
  | _ u v =>
    have hu := mem_conn (show s(u,v) ∈ insert s(u,v) A from mem_insert_self _ _)
    have ht := (eq_count_conn (subset_insert _ _) h.symm u v).mpr hu
    simpa only [if_pos (inc_conn hab ht), Nat.add_zero] using count_insert B u v

/-- An edge pivotal for a query in A is redundant in every extension of A
that already connects the query. -/
lemma pivot_exchange {A B : Finset (Sym2 V)} (e : Sym2 V) (hab : A ⊆ B)
    {a b : V} (ha : ¬ connectivityEvent a b A)
    (he : connectivityEvent a b (insert e A)) (hb : connectivityEvent a b B) :
    componentCount (insert e B) = componentCount B := by
  have ha' := count_insert A a b
  have he' := count_insert (insert e A) a b
  have hb' := count_insert B a b
  rw [if_neg ha] at ha'
  rw [if_pos he, Nat.add_zero, insert_comm] at he'
  rw [if_pos hb, Nat.add_zero] at hb'
  have lo : componentCount A ≤ componentCount (insert e A) + 1 := by
    induction e using Sym2.ind with
    | _ u v =>
      have h := count_insert A u v
      split at h <;> omega
  have hi := count_anti (subset_insert e (insert s(a,b) A))
  have hr := redundant_insert e (insert_subset_insert s(a,b) hab) (by omega)
  have hc := count_anti (subset_insert e B)
  have hd := count_anti (insert_subset_insert e (subset_insert s(a,b) B))
  omega

lemma extend_closed {A B : Finset (Sym2 V)}
    (h : ∀ e ∈ A, componentCount (insert e B) = componentCount B) {a b : V}
    (ha : connectivityEvent a b A) : connectivityEvent a b B := by
  apply SimpleGraph.ConnectedComponent.exact
  refine walk_const (spanningGraph B).connectedComponentMk ?_ ha
  intro u v huv
  apply SimpleGraph.ConnectedComponent.sound
  exact (eq_count_conn (subset_insert _ _) (h _ huv).symm u v).mpr
    (mem_conn (mem_insert_self _ _))
end
end RC.Rank
