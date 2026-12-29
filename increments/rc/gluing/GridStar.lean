import GridProtocol
import Graph
import Rank

/-!
A test of which data must be retained when gluing laws, using
OpenAI's Protocol.charge. These are trial laws on a graph, not a
random-cluster probability law with positive edge parameters.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
namespace RC.GridStar
open RC.Rank

abbrev V := Fin 5

def left (t : Bool) : Cfg V :=
  if t then {s(0,4),s(2,4)} else {s(2,4)}

def right (t : Bool) : Cfg V :=
  if t then {s(3,4),s(1,4)} else {s(1,4)}

def join (t u : Bool) : Cfg V := left t ∪ right u

def observe (flip t : Bool) (i : Fin 2) : Cfg V :=
  if i = 0 then left t else right (if flip then !t else t)

def config (flip t : Bool) : Cfg V := join t (if flip then !t else t)

def avg (f : Bool → ℝ) : ℝ := (f false + f true) / 2

theorem shape : (∀ t u, Disjoint (left t) (right u)) ∧
    (∀ k t, config k t = observe k t 0 ∪ observe k t 1) ∧
    (∀ k t, config k t ⊆ join true true) ∧ (join true true).card = 4 := by
  decide +kernel

theorem marginals (f : Cfg V → ℝ) (i : Fin 2) :
    avg (fun t => f (observe true t i)) = avg (fun t => f (observe false t i)) := by
  by_cases h : i = 0
  · simp [avg,observe,h]
  · simp [avg,observe,h,add_comm]

theorem recoverable (k : Bool) : Function.Injective (observe k) := by
  intro x y h
  have h' : left x = left y := congrFun h 0
  cases x <;> cases y <;> first | rfl | exact (absurd h' (by decide +kernel))

theorem same_classes (x y : Bool) (i : Fin 2) :
    observe true x i = observe true y i ↔ observe false x i = observe false y i := by
  revert x y i
  decide +kernel

theorem charge_eq (p : Bool → ℝ) (i : Fin 2) :
    Protocol.charge (Y := fun _ : Fin 2 => Cfg V) p (observe true) i =
    Protocol.charge (Y := fun _ : Fin 2 => Cfg V) p (observe false) i := by
  unfold Protocol.charge Protocol.surprise
  refine sum_congr rfl fun x _ => ?_
  have h (J : Fin 2 → Prop) :
      (fun z => ∀ j, J j → observe true z j = observe true x j) =
      (fun z => ∀ j, J j → observe false z j = observe false x j) := by
    funext z
    exact propext (forall_congr' fun j => imp_congr_right fun _ => same_classes z x j)
  rw [h (fun j => j < i),h (fun j => j ≤ i)]

theorem edge_means (e : Sym2 V) :
    avg (fun t => inc (config true t) e) = avg (fun t => inc (config false t) e) := by
  have h (k t : Bool) : inc (config k t) e = inc (observe k t 0) e + inc (observe k t 1) e := by
    have hd : Disjoint (observe k t 0) (observe k t 1) := by
      simp only [observe,show (1:Fin 2) ≠ 0 by decide,if_false,if_true]
      exact shape.1 _ _
    have hm := @disjoint_left.mp hd e
    rw [shape.2.1 k t]
    simp only [inc_eq,mem_union]
    split_ifs <;> first | norm_num; done | tauto
  have h₀ := marginals (fun A => inc A e) 0
  have h₁ := marginals (fun A => inc A e) 1
  simp only [avg,h] at *
  linarith

lemma isolated (A : Cfg V) (i j : V) (hi : ∀ e ∈ A, i ∉ e) (hne : i ≠ j) :
    ¬ connectivityEvent i j A := by
  intro hc
  have eq := walk_const (fun t => i = t) (by
    intro u v he
    have hu : i ≠ u := fun h => hi _ he (by simp [h])
    have hv : i ≠ v := fun h => hi _ he (by simp [h])
    simp [hu,hv]) hc
  exact hne (eq.mp rfl)

lemma leaf (A : Cfg V) (i : V) (hi : ∀ e ∈ A, i ∉ e) (hne : i ≠ 4) :
    componentCount (insert s(i,4) A) + 1 = componentCount A := by
  simpa only [if_neg (isolated A i 4 hi hne)] using count_insert A i 4

lemma base_count : componentCount (join false false) = 3 := by
  have h : componentCount (∅ : Cfg V) = 5 := by
    rw [count_class ∅ (id : V → V) Function.surjective_id]
    · exact Nat.card_fin _
    · exact fun x y => ⟨fun h => by rw [show x = y from h]; exact SimpleGraph.Reachable.rfl,
        walk_const id (by simp)⟩
  have ha := leaf ∅ 1 (by decide +kernel) (by decide)
  have hb := leaf {s(1,4)} 2 (by decide +kernel) (by decide)
  rw [show join false false = insert s(2,4) {s(1,4)} by decide +kernel]
  rw [insert_empty_eq] at ha
  omega

lemma counts (t u : Bool) : componentCount (join t u) + t.toNat + u.toNat = 3 := by
  have ha := leaf (join false false) 0 (by decide +kernel) (by decide)
  have hb := leaf (join false false) 3 (by decide +kernel) (by decide)
  have hc := leaf (join true false) 3 (by decide +kernel) (by decide)
  rw [show insert s(0,4) (join false false) = join true false by decide +kernel] at ha
  rw [show insert s(3,4) (join false false) = join false true by decide +kernel] at hb
  rw [show insert s(3,4) (join true false) = join true true by decide +kernel] at hc
  have h := base_count
  cases t <;> cases u <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem component_means (k : Bool) :
    avg (fun t => (componentCount (config k t) : ℝ)) = 2 := by
  have h (t u) : (componentCount (join t u) : ℝ) + t.toNat + u.toNat = 3 := by
    exact_mod_cast counts t u
  cases k <;> simp only [avg,config,Bool.false_eq_true,if_true,if_false,Bool.not_true,Bool.not_false] <;>
    have h₁ := h false false <;> have h₂ := h false true <;>
    have h₃ := h true false <;> have h₄ := h true true <;>
    simp only [Bool.toNat_true,Bool.toNat_false,Nat.cast_one,Nat.cast_zero] at * <;> linarith

lemma tests (t u : Bool) :
    (connectivityEvent 0 1 (join t u) ↔ t = true) ∧
    (connectivityEvent 2 3 (join t u) ↔ u = true) := by
  have h₁ : connectivityEvent 1 4 (join t u) :=
    mem_conn (by cases t <;> cases u <;> decide +kernel)
  have h₂ : connectivityEvent 2 4 (join t u) :=
    mem_conn (by cases t <;> cases u <;> decide +kernel)
  constructor
  · cases t
    · have hi := isolated (join false u) 0 1 (by cases u <;> decide +kernel) (by decide)
      simp [hi]
    · have he : connectivityEvent 0 4 (join true u) :=
        mem_conn (by cases u <;> decide +kernel)
      exact iff_of_true (he.trans h₁.symm) rfl
  · cases u
    · have hi := isolated (join t false) 3 2 (by cases t <;> decide +kernel) (by decide)
      have he : ¬ connectivityEvent 2 3 (join t false) := fun h => hi h.symm
      simp [he]
    · have he : connectivityEvent 3 4 (join t true) :=
        mem_conn (by cases t <;> decide +kernel)
      exact iff_of_true (h₂.trans he.symm) rfl

def cov (k : Bool) : ℝ :=
  let x := fun t => if connectivityEvent 0 1 (config k t) then (1:ℝ) else 0
  let y := fun t => if connectivityEvent 2 3 (config k t) then (1:ℝ) else 0
  avg (fun t => x t * y t) - avg x * avg y

theorem opposite_signs : cov false = 1/4 ∧ cov true = -1/4 := by
  have hx (t u) := (tests t u).1
  have hy (t u) := (tests t u).2
  norm_num [cov,avg,config,hx,hy]
/-- The corresponding pair test takes both outcomes in random order.
It has identical local laws even on ordered pairs, and equality of the
edge and component totals holds sample by sample. -/
def paired (k t : Bool) (i : Fin 2) := (observe k t i,observe k (!t) i)

theorem pair_marginals (f : Cfg V × Cfg V → ℝ) (i : Fin 2) :
    avg (fun t => f (paired true t i)) = avg (fun t => f (paired false t i)) := by
  by_cases h : i = 0
  · simp [paired,avg,observe,h]
  · simp [paired,avg,observe,h,add_comm]

theorem pair_component (k t : Bool) :
    componentCount (config k t) + componentCount (config k (!t)) = 4 := by
  have h₁ := counts false false
  have h₂ := counts false true
  have h₃ := counts true false
  have h₄ := counts true true
  cases k <;> cases t <;> simp [config] at * <;> omega

theorem pair_usage (e : Sym2 V) (t : Bool) :
    inc (config true t) e + inc (config true (!t)) e =
      inc (config false t) e + inc (config false (!t)) e := by
  have h := edge_means e
  unfold avg at h
  cases t <;> simp only [Bool.not_true,Bool.not_false] <;> linarith

def defect (k t : Bool) : ℤ :=
  let x := fun u => if connectivityEvent 0 1 (config k u) then (1:ℤ) else 0
  let y := fun u => if connectivityEvent 2 3 (config k u) then (1:ℤ) else 0
  (x t - x (!t)) * (y t - y (!t))

theorem pair_defect (t : Bool) : defect false t = 1 ∧ defect true t = -1 := by
  have hx (t u) := (tests t u).1
  have hy (t u) := (tests t u).2
  cases t <;> norm_num [defect,config,hx,hy]

theorem pair_charge_eq (p : Bool → ℝ) (i : Fin 2) :
    Protocol.charge (Y := fun _ : Fin 2 => Cfg V × Cfg V) p (paired true) i =
    Protocol.charge (Y := fun _ : Fin 2 => Cfg V × Cfg V) p (paired false) i := by
  unfold Protocol.charge Protocol.surprise
  refine sum_congr rfl fun x _ => ?_
  have h (J : Fin 2 → Prop) :
      (fun z => ∀ j, J j → paired true z j = paired true x j) =
      (fun z => ∀ j, J j → paired false z j = paired false x j) := by
    funext z
    simp only [paired,Prod.mk.injEq,same_classes]
  rw [h (fun j => j < i),h (fun j => j ≤ i)]

end RC.GridStar
