import HubIsolate
import HubExpand
import Mathlib.Tactic.LinearCombination

/-! Restore the four real arms at an isolated, unmarked vertex.
The exact sum uses the old graph on the same vertex set, so the empty
arm set retains its isolated vertex without a normalization change. -/
noncomputable section
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

variable {V : Type*} [Finite V] [DecidableEq V]

def starEdges (E : Ed V) (v : V) (a : Quad V) : Ed V :=
  insert s(v,a 0) (insert s(v,a 1) (insert s(v,a 2) (insert s(v,a 3) E)))

lemma arm_term (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v : V) (a : Quad V)
    (hv : ∀ x, s(v,x) ∉ E) (hn : ∀ j, a j ≠ v)
    (X : Event V) (hx : Watches a X) (f : Law → ℝ)
    (hf : ∀ I r, f ((readLaw E z q I (a 0) (a 1) (a 2) (a 3)).scale r) = r * μ E z q I X)
    (i : Fin 4) (L : List (Fin 4)) :
    f (profile q (masses E z q a) (L.map (fun j => (i,j))) 0 1 2 3) =
      q ^ (L.length + 1) * μ E z q (addArms v a (L ++ [i])) X := by
  rw [← profile_law,hf,List.length_map,← collapse E z q v a hv hn X hx,pow_succ,mul_assoc]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem star_sum (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v : V) (a : Quad V)
    (hv : ∀ x, s(v,x) ∉ E) (hn : ∀ j, a j ≠ v) (ha : Function.Injective a)
    (y : Quad ℝ) (hy : ∀ i, z s(v,a i) = q*y i)
    (X : Event V) (hx : Watches a X) (f : Law → ℝ)
    (hf : ∀ I r, f ((readLaw E z q I (a 0) (a 1) (a 2) (a 3)).scale r) = r * μ E z q I X) :
    μ (starEdges E v a) z q ∅ X = sumAt (book q (masses E z q a)) y f := by
  let B := book q (masses E z q a)
  have he (i j : Fin 4) : s(v,a i) = s(v,a j) ↔ i = j := by simp [ha.eq_iff,hn]
  have h₃ : s(v,a 3) ∉ E := hv _
  have h₂ : s(v,a 2) ∉ insert s(v,a 3) E := by simp [he,hv]
  have h₁ : s(v,a 1) ∉ insert s(v,a 2) (insert s(v,a 3) E) := by simp [he,hv]
  have h₀ : s(v,a 0) ∉ insert s(v,a 1) (insert s(v,a 2) (insert s(v,a 3) E)) := by
    simp [he,hv]
  have seed₀ : f (B 0) = μ E z q ∅ X := by
    change f (w00 q (masses E z q a)) = _
    rw [← row_w00,← profile_law,hf]
    simp [pins]
  have si (i : Fin 4) : q * μ E z q (insert s(v,a i) ∅) X = μ E z q ∅ X := by
    simpa only [List.nil_append,addArms,List.map_nil,pins] using collapse E z q v a hv hn X hx i []
  have bridge := arm_term E z q v a hv hn X hx f hf
  have i3 : f (B 3) = q^2 * μ E z q (insert s(v,a 1) (insert s(v,a 0) ∅)) X := by
    have h := bridge 0 [1]
    change f (w03 q (masses E z q a)) = _
    rw [← row_w03]
    exact h
  have i5 : f (B 5) = q^2 * μ E z q (insert s(v,a 2) (insert s(v,a 0) ∅)) X := by
    have h := bridge 0 [2]
    change f (w05 q (masses E z q a)) = _
    rw [← row_w05]
    exact h
  have i6 : f (B 6) = q^2 * μ E z q (insert s(v,a 2) (insert s(v,a 1) ∅)) X := by
    have h := bridge 1 [2]
    change f (w06 q (masses E z q a)) = _
    rw [← row_w06]
    exact h
  have i7 : f (B 7) = q^3 * μ E z q (insert s(v,a 2) (insert s(v,a 1) (insert s(v,a 0) ∅))) X := by
    have h := bridge 0 [1,2]
    change f (w07 q (masses E z q a)) = _
    rw [← row_w07]
    have hid : addArms v a ([1,2] ++ [0]) = (insert s(v,a 2) (insert s(v,a 1) (insert s(v,a 0) ∅))) := by
      ext e; simp only [List.cons_append,List.nil_append,addArms,mem_insert]; tauto
    rw [hid] at h
    exact h
  have i9 : f (B 9) = q^2 * μ E z q (insert s(v,a 3) (insert s(v,a 0) ∅)) X := by
    have h := bridge 0 [3]
    change f (w09 q (masses E z q a)) = _
    rw [← row_w09]
    exact h
  have i10 : f (B 10) = q^2 * μ E z q (insert s(v,a 3) (insert s(v,a 1) ∅)) X := by
    have h := bridge 1 [3]
    change f (w10 q (masses E z q a)) = _
    rw [← row_w10]
    exact h
  have i11 : f (B 11) = q^3 * μ E z q (insert s(v,a 3) (insert s(v,a 1) (insert s(v,a 0) ∅))) X := by
    have h := bridge 0 [1,3]
    change f (w11 q (masses E z q a)) = _
    rw [← row_w11]
    have hid : addArms v a ([1,3] ++ [0]) = (insert s(v,a 3) (insert s(v,a 1) (insert s(v,a 0) ∅))) := by
      ext e; simp only [List.cons_append,List.nil_append,addArms,mem_insert]; tauto
    rw [hid] at h
    exact h
  have i12 : f (B 12) = q^2 * μ E z q (insert s(v,a 3) (insert s(v,a 2) ∅)) X := by
    have h := bridge 2 [3]
    change f (w12 q (masses E z q a)) = _
    rw [← row_w12]
    exact h
  have i13 : f (B 13) = q^3 * μ E z q (insert s(v,a 3) (insert s(v,a 2) (insert s(v,a 0) ∅))) X := by
    have h := bridge 0 [2,3]
    change f (w13 q (masses E z q a)) = _
    rw [← row_w13]
    have hid : addArms v a ([2,3] ++ [0]) = (insert s(v,a 3) (insert s(v,a 2) (insert s(v,a 0) ∅))) := by
      ext e; simp only [List.cons_append,List.nil_append,addArms,mem_insert]; tauto
    rw [hid] at h
    exact h
  have i14 : f (B 14) = q^3 * μ E z q (insert s(v,a 3) (insert s(v,a 2) (insert s(v,a 1) ∅))) X := by
    have h := bridge 1 [2,3]
    change f (w14 q (masses E z q a)) = _
    rw [← row_w14]
    have hid : addArms v a ([2,3] ++ [1]) = (insert s(v,a 3) (insert s(v,a 2) (insert s(v,a 1) ∅))) := by
      ext e; simp only [List.cons_append,List.nil_append,addArms,mem_insert]; tauto
    rw [hid] at h
    exact h
  have i15 : f (B 15) = q^4 * μ E z q (insert s(v,a 3) (insert s(v,a 2) (insert s(v,a 1) (insert s(v,a 0) ∅)))) X := by
    have h := bridge 0 [1,2,3]
    change f (w15 q (masses E z q a)) = _
    rw [← row_w15]
    have hid : addArms v a ([1,2,3] ++ [0]) = (insert s(v,a 3) (insert s(v,a 2) (insert s(v,a 1) (insert s(v,a 0) ∅)))) := by
      ext e; simp only [List.cons_append,List.nil_append,addArms,mem_insert]; tauto
    rw [hid] at h
    exact h
  change _ = sumAt B y f
  simp only [starEdges,mass_insert _ _ _ _ _ h₀,mass_insert _ _ _ _ _ h₁,
    mass_insert _ _ _ _ _ h₂,mass_insert _ _ _ _ _ h₃,hy,sumAt,seed₀,
    i3,i5,i6,i7,i9,i10,i11,i12,i13,i14,i15]
  linear_combination (y 0) * si 0 + (y 1) * si 1 + (y 2) * si 2 + (y 3) * si 3

end RC.Hub
