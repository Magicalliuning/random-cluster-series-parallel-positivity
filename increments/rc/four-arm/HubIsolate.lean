import HubGraph

/-! Remove an isolated vertex after conditioning on its incident arms.
The missing-endpoint and pendant lemmas are adapted from @0thomas's R2. -/
noncomputable section
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

variable {V : Type*}

/-- An isolated vertex and any distinct vertex are in different components. -/
lemma missing_endpoint {K : Finset (Sym2 V)} {v w : V} (hv : ∀ t, s(v,t) ∉ K) (hw : v ≠ w) :
    ¬ CE v w K := by
  intro hc
  have eq := walk_const (fun t => v = t) (by
    intro x y he
    have hx : v ≠ x := fun h => hv y (by rwa [h])
    have hy : v ≠ y := fun h => hv x (by rwa [h,Sym2.eq_swap])
    simp [hx,hy]) hc
  exact hw (eq.mp rfl)

lemma pendant [DecidableEq V] {K : Finset (Sym2 V)} {v w a b : V}
    (hv : ∀ t, s(v,t) ∉ K) (ha : v ≠ a) (hb : v ≠ b) :
    CE a b (insert s(v,w) K) ↔ CE a b K := by
  refine ⟨fun hc => ?_, inc_conn (subset_insert _ _)⟩
  let p := (spanningGraph K).connectedComponentMk
  let g (t : V) := if v = t then p w else p t
  have hw : g v = g w := by simp [g]
  have h : g a = g b := by
    refine walk_const g ?_ hc
    intro x y he
    rcases mem_insert.mp he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hw
      · exact hw.symm
    · have hx : v ≠ x := fun h => hv y (by rwa [h])
      have hy : v ≠ y := fun h => hv x (by rwa [h,Sym2.eq_swap])
      simp only [g,if_neg hx,if_neg hy]
      exact SimpleGraph.ConnectedComponent.sound (mem_conn he)
  simp only [g,if_neg ha,if_neg hb] at h
  exact SimpleGraph.ConnectedComponent.exact h


variable [DecidableEq V]
def redirect (v b x : V) := if x = v then b else x

variable [Finite V]

structure Shrinks (v b : V) (A F : Ed V) : Prop where
  count : CC A + 1 = CC F
  paths : ∀ x y, CE x y A ↔ CE (redirect v b x) (redirect v b y) F

variable {A F : Ed V} {v b : V}

theorem first_arm (hv : ∀ x, s(v,x) ∉ F) (hb : v ≠ b) :
    Shrinks v b (insert s(v,b) F) F := by
  refine ⟨by simpa only [if_neg (missing_endpoint hv hb)] using count_insert F v b,?_⟩
  intro x y
  have hi : CE v b (insert s(v,b) F) := mem_conn (mem_insert_self _ _)
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst x; subst y
    exact iff_of_true SimpleGraph.Reachable.rfl SimpleGraph.Reachable.rfl
  · subst x
    simp only [redirect,if_true,if_neg hy]
    rw [← pendant (w:=b) hv hb (Ne.symm hy)]
    exact ⟨fun h => hi.symm.trans h,fun h => hi.trans h⟩
  · subst y
    simp only [redirect,if_true,if_neg hx]
    rw [← pendant (w:=b) hv (Ne.symm hx) hb]
    exact ⟨fun h => h.trans hi,fun h => h.trans hi.symm⟩
  simp only [redirect,if_neg hx,if_neg hy]
  exact pendant hv (Ne.symm hx) (Ne.symm hy)

lemma Shrinks.arm (h : Shrinks v b A F) (u : V) (hu : u ≠ v) :
    Shrinks v b (insert s(v,u) A) (insert s(b,u) F) := by
  have he := h.paths v u
  simp only [redirect,if_true,if_neg hu] at he
  constructor
  · have h₁ := count_insert A v u
    have h₂ := count_insert F b u
    have h₃ := h.count
    simp only [he] at h₁
    omega
  · intro x y
    simp only [conn_add_edge,h.paths,redirect,if_true,if_neg hu]

def addArms (v : V) (a : Quad V) : List (Fin 4) → Ed V
  | [] => ∅
  | i::rest => insert s(v,a i) (addArms v a rest)

lemma branch (a : Quad V) (i : Fin 4) (L : List (Fin 4))
    (hv : ∀ x, s(v,x) ∉ F) (hn : ∀ j, a j ≠ v) :
    Shrinks v (a i) (addArms v a (L ++ [i]) ∪ F)
      (pins a (L.map (fun j => (i,j))) ∪ F) := by
  induction L with
  | nil =>
    simp only [List.nil_append,addArms,List.map_nil,pins,insert_union,empty_union]
    exact first_arm hv (hn i).symm
  | cons j L ih =>
    simp only [List.cons_append,addArms,List.map_cons,pins,insert_union]
    exact ih.arm _ (hn j)

def Watches (a : Quad V) (X : Event V) : Prop :=
  ∀ U W, (CE (a 0) (a 1) U ↔ CE (a 0) (a 1) W) →
    (CE (a 2) (a 3) U ↔ CE (a 2) (a 3) W) → (X U ↔ X W)

theorem collapse (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v : V) (a : Quad V)
    (hv : ∀ x, s(v,x) ∉ E) (hn : ∀ j, a j ≠ v)
    (X : Event V) (hx : Watches a X) (i : Fin 4) (L : List (Fin 4)) :
    q * μ E z q (addArms v a (L ++ [i])) X =
      μ E z q (pins a (L.map fun j => (i,j))) X := by
  rw [μ,μ,mul_sum]
  apply sum_congr rfl
  intro F hF
  have h := branch (v:=v) (F:=F) a i L
    (fun u h => hv _ (mem_powerset.mp hF h)) hn
  have p (j k : Fin 4) := h.paths (a j) (a k)
  simp only [redirect,if_neg (hn _)] at p
  have hw := hx _ _ (p 0 1) (p 2 3)
  simp only [hw,← h.count,pow_succ]
  split <;> ring

end RC.Hub
