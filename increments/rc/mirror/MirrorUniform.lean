import MirrorLaw

/-! Exact H1 declaration of the proposed R3.H3.R1 split, PR #399736.
    The statement below has no dependency on its conditional main theorem. -/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Mirror

def H1 : Prop :=
  ∀ (q t : ℝ), 0 < q → q < 1 → 0 < t →
  let read := fun (W : Type) (_ : Fintype W) (F : SimpleGraph W) (i j k l : W) =>
    let M := partitionSum F q (fun _ => q * t)
    let X := connectivityEvent i j
    let Y := connectivityEvent k l
    let Z := M (fun _ => True)
    let P := M X
    let S := M Y
    let L := M (fun u => X u ∧ Y u)
    let A := M (fun u => ¬Y u ∧ Y (insert s(i,j) u)) * Z
    (A, A + (1-q) * (P*S - L*Z), P, S)
  ∀ (V : Type) [fv : Fintype V] (G : SimpleGraph V) (a b c d : V),
  a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
  ∃ W : SimpleGraph (V ⊕ V),
    (∀ u v, W.Adj (.inl u) (.inl v) ↔ G.Adj u v) ∧
    (∀ u v, W.Adj (.inr u) (.inr v) ↔ G.Adj u v) ∧
    (∀ u v, W.Adj (.inl u) (.inr v) ↔ u = v ∧ (u = c ∨ u = d)) ∧
    let x := read V fv G a b c d
    let y := read (V ⊕ V) inferInstance W (.inl a) (.inl b) (.inr a) (.inr b)
    let h := (1+t)^2 * t^2
    y.1 ≤ h*x.1^2 ∧ y.2.1 = h*x.2.1^2 ∧ y.2.2.1 = y.2.2.2

def observe (q t : ℝ) := fun (W : Type) (_ : Fintype W) (F : SimpleGraph W) (i j k l : W) =>
    let M := partitionSum F q (fun _ => q * t)
    let X := connectivityEvent i j
    let Y := connectivityEvent k l
    let Z := M (fun _ => True)
    let P := M X
    let S := M Y
    let L := M (fun u => X u ∧ Y u)
    let A := M (fun u => ¬Y u ∧ Y (insert s(i,j) u)) * Z
    (A, A + (1-q) * (P*S - L*Z), P, S)

def Law.summary (u : Law) (q : ℝ) :=
  (u.J * u.Z, u.transfer q, u.P, u.S)

lemma summary_double (u : Law) {q : ℝ} (t : ℝ) (hq : q < 1) :
    let x := u.summary q
    let y := (u.double q t).summary q
    let h := (1+t)^2 * t^2
    y.1 ≤ h*x.1^2 ∧ y.2.1 = h*x.2.1^2 ∧ y.2.2.1 = y.2.2.2 := by
  refine ⟨?_,transfer_double u q t,?_⟩
  · simp only [Law.summary,Law.double]
    have hp : 0 ≤ t^4 * u.J^2 * (1-q) * u.S^2 :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hq.le)) (sq_nonneg _)
    linarith only [hp]
  · simp only [Law.summary,Law.double]
    ring

section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (c d : V)
lemma twin_inside_l (x y : V) :
    (twin G c d).Adj (.inl x) (.inl y) ↔ G.Adj x y := by
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset,edge_twin]
  have hn : s(Sum.inl x,Sum.inl y) ∉ G.edgeFinset.map right := by
    intro h
    obtain ⟨e,_,he⟩ := mem_map.mp h
    induction e using Sym2.ind; simp at he
  have hm : s(Sum.inl x,Sum.inl y) ∈ G.edgeFinset.map left ↔ G.Adj x y := by
    rw [← left_mk,Finset.mem_map',SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
  simp [full,link,halves,hn,hm]

lemma twin_inside_r (x y : V) :
    (twin G c d).Adj (.inr x) (.inr y) ↔ G.Adj x y := by
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset,edge_twin]
  have hn : s(Sum.inr x,Sum.inr y) ∉ G.edgeFinset.map left := by
    intro h
    obtain ⟨e,_,he⟩ := mem_map.mp h
    induction e using Sym2.ind; simp at he
  have hm : s(Sum.inr x,Sum.inr y) ∈ G.edgeFinset.map right ↔ G.Adj x y := by
    rw [← right_mk,Finset.mem_map',SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
  simp [full,link,halves,hn,hm]

lemma twin_between (x y : V) :
    (twin G c d).Adj (.inl x) (.inr y) ↔ x = y ∧ (x = c ∨ x = d) := by
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset,edge_twin]
  have hn : s(Sum.inl x,Sum.inr y) ∉ halves G.edgeFinset G.edgeFinset := by
    intro h
    rcases mem_union.mp h with h|h <;> obtain ⟨e,_,he⟩ := mem_map.mp h <;>
      induction e using Sym2.ind <;> simp at he
  simp [full,link,hn]
  grind
end

lemma observe_eq (q t : ℝ) (V : Type) (fv : Fintype V) (G : SimpleGraph V) (a b c d : V) :
    observe q t V fv G a b c d = (law G (fun _ => q*t) q a b c d).summary q := by
  let z := fun _ : Sym2 V => q*t
  have marg (u v : V) :
      partitionSum G q z (connectivityEvent u v) =
        ∑ A ∈ G.edgeFinset.powerset, weight q z A * hit u v A := by
    unfold partitionSum
    rw [sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases h : connectivityEvent u v A <;> simp [hit,h]
  have joint : partitionSum G q z (fun A => connectivityEvent a b A ∧ connectivityEvent c d A) =
      ∑ A ∈ G.edgeFinset.powerset, weight q z A * (hit a b A * hit c d A) := by
    unfold partitionSum
    rw [sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases h : connectivityEvent a b A <;> by_cases k : connectivityEvent c d A <;> simp [hit,h,k]
  have pivotal : partitionSum G q z (fun A => ¬ connectivityEvent c d A ∧
      connectivityEvent c d (insert s(a,b) A)) =
      ∑ A ∈ G.edgeFinset.powerset, weight q z A * jump a b c d A := by
    unfold partitionSum
    rw [sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases h : connectivityEvent c d A
    · simp [jump,put,hit,h,Rank.inc_conn (subset_insert s(a,b) A) h]
    · by_cases k : connectivityEvent c d (insert s(a,b) A) <;> simp [jump,hit,put,h,k]
  have total : partitionSum G q z (fun _ => True) = ∑ A ∈ G.edgeFinset.powerset, weight q z A :=
    by simp [partitionSum]
  dsimp only [observe,Law.summary,Law.transfer,Law.cov,law]
  unfold z at marg joint pivotal total
  rw [pivotal,total,joint,marg,marg]
  congr 2
  ring

theorem uniform_mirror : H1 := by
  intro q t _ hq _ read V fv G a b c d _ _ _ _ _ hcd
  refine ⟨twin G c d,twin_inside_l G c d,twin_inside_r G c d,twin_between G c d,?_⟩
  let z := fun _ : Sym2 V => q*t
  have he : activities G z q t = fun _ => q*t := by
    funext e; simp [activities,z]
  have hw := mirror_law G z q a b c d t hcd
  rw [he] at hw
  let x := observe q t V fv G a b c d
  let y := observe q t (V ⊕ V) inferInstance (twin G c d) (.inl a) (.inl b) (.inr a) (.inr b)
  change y.1 ≤ (1+t)^2*t^2*x.1^2 ∧ y.2.1 = (1+t)^2*t^2*x.2.1^2 ∧ y.2.2.1 = y.2.2.2
  unfold x y
  rw [observe_eq,observe_eq,hw]
  exact summary_double _ _ hq

end RC.Mirror
