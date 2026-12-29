import SwitchFork
import Mathlib.Data.Finset.Preimage
import Mathlib.SetTheory.Cardinal.NatCard

/-! A new center has type Option V, with none representing the center. -/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Switch
open RC.Rank
variable {V : Type*}

-- The three reachability lemmas are adapted from @0thomas, reduction R2 #351913.
lemma conn_equiv {K : Finset (Sym2 V)} {a b : V} (h : connectivityEvent a b K) (x : V) :
    connectivityEvent x a K ↔ connectivityEvent x b K :=
  ⟨fun hc => SimpleGraph.Reachable.trans hc h,
   fun hc => SimpleGraph.Reachable.trans hc (SimpleGraph.Reachable.symm h)⟩

section
variable [DecidableEq V]
lemma meets_end {K : Finset (Sym2 V)} {a b u v : V} (hn : ¬ connectivityEvent a b K)
    (h : connectivityEvent a b (insert s(u,v) K)) :
    connectivityEvent a u K ∨ connectivityEvent a v K := by
  by_contra! hne
  have he := walk_const (fun t => connectivityEvent a t K) (by
    intro x y he
    rcases mem_insert.mp he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hne.1,hne.2]
    · exact propext (conn_equiv (mem_conn he) a)) h
  exact hn (he.mp SimpleGraph.Reachable.rfl)

lemma conn_add_edge (H : Finset (Sym2 V)) (a b u v : V) :
    connectivityEvent a b (insert s(u,v) H) ↔
      connectivityEvent a b H ∨
      connectivityEvent a u H ∧ connectivityEvent b v H ∨
      connectivityEvent a v H ∧ connectivityEvent b u H := by
  constructor
  · intro h
    by_cases hn : connectivityEvent a b H
    · exact Or.inl hn
    have hn' : ¬ connectivityEvent b a H := fun he => hn (SimpleGraph.Reachable.symm he)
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
def liftEdge : Sym2 V ↪ Sym2 (Option V) := Function.Embedding.some.sym2Map
def lift (F : Edges V) : Edges (Option V) := F.map liftEdge
def arm (x : V) : Sym2 (Option V) := s(some x,none)
def spoke (x : V) (F : Edges (Option V)) : Edges (Option V) := insert (arm x) F
def star (H : Edges V) (u v w : V) := spoke u (spoke v (spoke w (lift H)))
def projected (w : V) (x : Option V) : V := x.getD w

@[simp] lemma liftEdge_mk (a b : V) : liftEdge s(a,b) = s(some a,some b) := rfl
@[simp] lemma arm_eq (a b : V) : arm a = arm b ↔ a = b := by simp [arm]
@[simp] lemma arm_absent (a : V) (F : Edges V) : arm a ∉ lift F := by
  intro he
  obtain ⟨e,_,h⟩ := mem_map.mp he
  induction e using Sym2.ind; simp [arm] at h
@[simp] lemma lift_card (F : Edges V) : (lift F).card = F.card := card_map _

lemma lift_reach {a b : V} {F : Edges V} (h : connectivityEvent a b F) :
    connectivityEvent (some a) (some b) (lift F) := by
  apply SimpleGraph.ConnectedComponent.exact
  refine walk_const (fun t => (spanningGraph (lift F)).connectedComponentMk (some t)) ?_ h
  intro u v he
  exact SimpleGraph.ConnectedComponent.sound (mem_conn (mem_map.mpr ⟨s(u,v),he,rfl⟩))

lemma lift_eq (F : Edges V) (x y : Option V) :
    Option.map (spanningGraph F).connectedComponentMk x =
      Option.map (spanningGraph F).connectedComponentMk y ↔ connectivityEvent x y (lift F) := by
  constructor
  · cases x <;> cases y <;> simp only [Option.map_some,Option.map_none,
      reduceCtorEq,Option.some.injEq,false_implies,true_implies]
    · exact SimpleGraph.Reachable.rfl
    · exact fun h => lift_reach (SimpleGraph.ConnectedComponent.exact h)
  · apply walk_const
    intro u v he
    obtain ⟨e,he,eq⟩ := mem_map.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hx := congrArg some (SimpleGraph.ConnectedComponent.sound (mem_conn he))
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hx
      · exact hx.symm

lemma lift_iff (F : Edges V) (a b : V) :
    connectivityEvent (some a) (some b) (lift F) ↔ connectivityEvent a b F := by
  rw [← lift_eq]
  simp only [Option.map_some,Option.some.injEq,SimpleGraph.ConnectedComponent.eq]
  rfl

def reduces (w : V) (A : Edges (Option V)) (F : Edges V) : Prop :=
  ∀ x y, connectivityEvent x y A ↔ connectivityEvent (projected w x) (projected w y) F

lemma reduce_one (F : Edges V) (w : V) : reduces w (spoke w (lift F)) F := by
  intro x y
  unfold spoke arm
  rw [conn_add_edge]
  simp only [← lift_eq]
  cases x <;> cases y <;> simp [projected,connectivityEvent, SimpleGraph.ConnectedComponent.eq,
    SimpleGraph.Reachable.rfl]
  exact SimpleGraph.reachable_comm

lemma reduces.more {A : Edges (Option V)} {F : Edges V} {w : V} (h : reduces w A F) (u : V) :
    reduces w (spoke u A) (add F (u,w)) := by
  intro x y
  unfold spoke arm add edge
  unfold reduces at h
  simp only [conn_add_edge,h]
  rfl

variable [Finite V]

lemma cc_lift (F : Edges V) : componentCount (lift F) = componentCount F + 1 := by
  let : Finite (spanningGraph F).ConnectedComponent := Finite.of_surjective _ (components_onto F)
  rw [count_class (lift F) (Option.map (spanningGraph F).connectedComponentMk) ?_ (lift_eq F)]
  · exact Finite.card_option
  · rintro (_|p)
    · exact ⟨none,rfl⟩
    · obtain ⟨x,rfl⟩ := components_onto F p
      exact ⟨some x,rfl⟩

lemma reduces.count {A : Edges (Option V)} {F : Edges V} {w : V} (h : reduces w A F) :
    componentCount A = componentCount F := by
  let p := (spanningGraph F).connectedComponentMk
  refine count_class A (p ∘ projected w) ?_ (fun x y => ?_)
  · intro c
    obtain ⟨x,rfl⟩ := components_onto F c
    exact ⟨some x,rfl⟩
  · exact SimpleGraph.ConnectedComponent.eq.trans (h x y).symm

lemma lift_forest (F : Edges V) : Forest (lift F) ↔ Forest F := by
  rw [Forest,Forest,lift_card,cc_lift,Finite.card_option]; omega

lemma single_forest (F : Edges V) (w : V) : Forest (spoke w (lift F)) ↔ Forest F := by
  have h : (spoke w (lift F)).card = F.card + 1 := by simp [spoke]
  rw [Forest,Forest,h,(reduce_one F w).count,Finite.card_option]; omega

lemma double_forest (F : Edges V) {v w : V} (hvw : v ≠ w) :
    Forest (spoke v (spoke w (lift F))) ↔ fixed F ![(v,w)] := by
  have h : (spoke v (spoke w (lift F))).card = F.card + 1 + 1 := by simp [spoke,hvw]
  have he : extend F ![(v,w)] = add F (v,w) := by
    rw [show (![(v,w)] : Ports V 1) = Fin.cons (v,w) ![] from rfl,extend_cons,extend_zero]
  rw [Forest,fixed,h,((reduce_one F w).more v).count,Finite.card_option,he]; omega

lemma star_forest (F : Edges V) {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    Forest (star F u v w) ↔ fixed F ![(u,w),(v,w)] := by
  have h : (star F u v w).card = F.card + 1 + 1 + 1 := by simp [star,spoke,huv,huw,hvw]
  rw [Forest,fixed,h,star,(((reduce_one F w).more v).more u).count,Finite.card_option,grow₂]
  omega
end RC.Switch
