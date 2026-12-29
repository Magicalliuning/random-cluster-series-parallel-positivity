import SwitchFour
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Sign coherence when the two forced edges meet a common vertex
and the two queries each start on a different forced edge. -/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Switch
open RC.Rank
variable {V : Type*} [Finite V] {k : ℕ} {F : Edges V}

lemma vol_diag (F : Edges V) (P : Ports V k) :
    vol F P P = if Completes F P then 1 else 0 := by
  by_cases h : Completes F P
  · have hm : response F P P = 1 := by
      ext i j; exact h.flux_ij i j
    rw [vol,if_pos h,hm,Matrix.det_one,if_pos h]
  · simp [vol,h]

lemma vol_zero_left {P Z : Ports V k} (h : ¬Completes F P) : vol F P Z = 0 := by
  rw [vol,if_neg h]

lemma vol_zero_right {P Z : Ports V k} (h : ¬Completes F Z) : vol F P Z = 0 := by
  rw [vol_comm]
  exact vol_zero_left h

lemma one_edge (F : Edges V) (x : Port V) (hx : Forest F) (hc : componentCount F = 2) :
    Completes F ![x] ↔ ¬ connectivityEvent x.1 x.2 F := by
  have he : extend F ![x] = add F x := by
    rw [show (![x] : Ports V 1) = Fin.cons x ![] from rfl,extend_cons,extend_zero]
  unfold Forest at hx
  unfold Completes
  rw [he]
  have ht := count_add F x
  split at ht <;> rename_i hh <;> simp [hh] <;> omega

omit [Finite V] in
lemma grow₂ (F : Edges V) (u v : Port V) :
    extend F ![u,v] = add (add F v) u := by
  rw [show (![u,v] : Ports V 2) = Fin.cons u (Fin.cons v ![]) from rfl, extend_cons,
    extend_cons,extend_zero]

lemma sep₂ {u v : Port V} (h : Completes F ![u,v]) :
    ¬ connectivityEvent u.1 u.2 (add F v) ∧ ¬ connectivityEvent v.1 v.2 F := by
  have hk : componentCount F = 3 := h.count
  have hw := h.2
  rw [grow₂] at hw
  have hv := count_add F v
  have hu := count_add (add F v) u
  split at hv <;> split at hu <;> rename_i h₁ h₂ <;> simp [h₁,h₂] <;> omega

lemma no_pair {u v : Port V} (h : Completes F ![u,v]) :
    ¬connectivityEvent u.1 u.2 F ∧ ¬connectivityEvent v.1 v.2 F :=
  ⟨fun he => (sep₂ h).1 (inc_conn (subset_insert _ _) he),(sep₂ h).2⟩

omit [Finite V] in
lemma side_here (F : Edges V) (x : V) : side F x x = 1 :=
  if_pos SimpleGraph.Reachable.rfl

omit [Finite V] in
lemma side_disjoint {a c : V} (ha : ¬connectivityEvent a c F) (b : V) :
    0 ≤ side F c b ∧ side F c b ≤ 1 - side F a b := by
  by_cases h : connectivityEvent c b F
  · have hn : ¬ connectivityEvent a b F := fun t => ha (t.trans h.symm)
    simp [side,h,hn]
  · by_cases hn : connectivityEvent a b F <;> simp [side,h,hn]

omit [Finite V] in
lemma side_support (F : Edges V) (a : V) :
    ∀ e ∈ F, diff (side F a) (orient e) = 0 := by
  intro e he
  have hh : edge (orient e) ∈ F := by rwa [edge_orient]
  exact sub_eq_zero.mpr (side_const (mem_conn hh) a)

/-- The matrix is column diagonally dominant for this alignment of probes.
The four test endpoints may coincide in this lemma. -/
theorem fork_sign (F : Edges V) (a b c d w : V) :
    0 ≤ vol F ![(a,w),(c,w)] ![(a,b),(c,d)] := by
  let P : Ports V 2 := ![(a,w),(c,w)]
  let Z : Ports V 2 := ![(a,b),(c,d)]
  change 0 ≤ vol F P Z
  by_cases h : Completes F P
  swap
  · rw [vol_zero_left h]
  have h₀ := sep₂ h
  have haw : ¬ connectivityEvent a w F := (no_pair h).1
  have hcw : ¬ connectivityEvent c w F := h₀.2
  have hac : ¬ connectivityEvent a c F := by
    intro hh
    have hw : connectivityEvent c w (add F (c,w)) := mem_conn (mem_insert_self _ _)
    exact h₀.1 ((inc_conn (subset_insert _ _) hh).trans hw)
  have hca : ¬ connectivityEvent c a F := fun y => hac y.symm
  have rowa (j : Fin 2) : response F P Z 0 j = diff (side F a) (Z j) := by
    have h₁ := h.recover_probe _ (side_support F a) (Z j)
    rw [Fin.sum_univ_two, show diff (side F a) (P 0) = 1 by
      change side F a a - side F a w = 1
      rw [side_here,side,if_neg haw,sub_zero], show diff (side F a) (P 1) = 0 by
      change side F a c - side F a w = 0
      simp [side,hac,haw],mul_zero,mul_one,add_zero] at h₁
    exact h₁
  have rowc (j : Fin 2) : response F P Z 1 j = diff (side F c) (Z j) := by
    have h₁ := h.recover_probe _ (side_support F c) (Z j)
    rw [Fin.sum_univ_two, show diff (side F c) (P 1) = 1 by
      change side F c c - side F c w = 1
      rw [side_here,side,if_neg hcw,sub_zero], show diff (side F c) (P 0) = 0 by
      change side F c a - side F c w = 0
      simp [side,hca,hcw],mul_zero,mul_one,zero_add] at h₁
    exact h₁
  rw [vol,if_pos h, Matrix.det_fin_two,rowa,rowc,rowa,rowc]
  change 0 ≤ (side F a a - side F a b)*(side F c c - side F c d) -
    (side F a c - side F a d)*(side F c a - side F c b)
  rw [side_here,side_here,show side F a c = 0 from if_neg hac,
    show side F c a = 0 from if_neg hca,zero_sub,zero_sub,neg_mul_neg, mul_comm (side F a d)]
  exact sub_nonneg.mpr (mul_le_mul (side_disjoint hac b).2 (side_disjoint hca d).2
    (side_disjoint hca d).1 ((side_disjoint hac b).1.trans (side_disjoint hac b).2))

end RC.Switch
