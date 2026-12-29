import HubWire

/-! Explicit coarsenings of the fifteen partition masses. Every row is
checked against the generic wiring operation on a component labeling. -/
noncomputable section
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

lemma fifteen (h : ℕ → ℝ) :
    (∑ i ∈ range 15, h i) = 0 + h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 + h 10 + h 11 + h 12 + h 13 + h 14 := by
  norm_num [sum_range_succ]

set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

lemma row_w00 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [] 0 1 2 3 = w00 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w00]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 6 + q^0 * z 7 + q^0 * z 8 + 0 + q^0 * z 10 + q^0 * z 11 + q^0 * z 12 + 0 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w00]
    change 0 + 0 + q^0 * z 1 + q^0 * z 2 + 0 + q^0 * z 4 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w00]
    change 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 5 + 0 + 0 + 0 + q^0 * z 9 + 0 + 0 + 0 + q^0 * z 13 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w00]
    change 0 + q^0 * z 0 + 0 + 0 + q^0 * z 3 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w00]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 6 + 0 + q^0 * z 8 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring

lemma row_w03 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(0,1)] 0 1 2 3 = w03 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w03]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w03]
    change 0 + 0 + q^1 * z 1 + q^1 * z 2 + 0 + q^1 * z 4 + 0 + 0 + q^0 * z 7 + 0 + 0 + q^0 * z 10 + q^0 * z 11 + q^0 * z 12 + 0 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w03]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w03]
    change 0 + q^1 * z 0 + 0 + 0 + q^1 * z 3 + 0 + q^0 * z 5 + q^0 * z 6 + 0 + q^0 * z 8 + q^0 * z 9 + 0 + 0 + 0 + q^0 * z 13 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w03]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring

lemma row_w05 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(0,2)] 0 1 2 3 = w05 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w05]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 6 + q^1 * z 7 + 0 + 0 + 0 + 0 + q^0 * z 12 + 0 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w05]
    change 0 + 0 + q^1 * z 1 + 0 + 0 + q^0 * z 4 + 0 + 0 + 0 + 0 + 0 + q^0 * z 10 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w05]
    change 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 5 + 0 + 0 + 0 + 0 + 0 + q^0 * z 11 + 0 + q^0 * z 13 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w05]
    change 0 + q^1 * z 0 + 0 + q^0 * z 2 + q^0 * z 3 + 0 + 0 + 0 + 0 + q^0 * z 8 + q^0 * z 9 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w05]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 6 + 0 + 0 + 0 + 0 + 0 + q^0 * z 12 + 0 + 0 = _
    ring

lemma row_w06 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(1,2)] 0 1 2 3 = w06 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w06]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 8 + 0 + q^1 * z 10 + q^0 * z 11 + 0 + 0 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w06]
    change 0 + 0 + q^1 * z 1 + 0 + 0 + q^0 * z 4 + 0 + 0 + q^0 * z 7 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w06]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 9 + 0 + 0 + q^0 * z 12 + q^0 * z 13 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w06]
    change 0 + q^1 * z 0 + 0 + q^0 * z 2 + q^0 * z 3 + 0 + q^0 * z 5 + q^0 * z 6 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w06]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 8 + 0 + 0 + q^0 * z 11 + 0 + 0 + 0 = _
    ring

lemma row_w07 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(0,1),(0,2)] 0 1 2 3 = w07 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w07]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w07]
    change 0 + 0 + q^2 * z 1 + 0 + 0 + q^1 * z 4 + 0 + 0 + q^1 * z 7 + 0 + 0 + q^1 * z 10 + 0 + 0 + 0 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w07]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w07]
    change 0 + q^2 * z 0 + 0 + q^1 * z 2 + q^1 * z 3 + 0 + q^1 * z 5 + q^1 * z 6 + 0 + q^1 * z 8 + q^1 * z 9 + 0 + q^0 * z 11 + q^0 * z 12 + q^0 * z 13 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w07]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring

lemma row_w09 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(0,3)] 0 1 2 3 = w09 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w09]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 8 + 0 + q^0 * z 10 + q^1 * z 11 + 0 + 0 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w09]
    change 0 + 0 + 0 + q^1 * z 2 + 0 + q^0 * z 4 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 12 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w09]
    change 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 5 + 0 + q^0 * z 7 + 0 + 0 + 0 + 0 + 0 + q^0 * z 13 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w09]
    change 0 + q^1 * z 0 + q^0 * z 1 + 0 + q^0 * z 3 + 0 + 0 + q^0 * z 6 + 0 + 0 + q^0 * z 9 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w09]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 8 + 0 + q^0 * z 10 + 0 + 0 + 0 + 0 = _
    ring

lemma row_w10 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(1,3)] 0 1 2 3 = w10 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w10]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 6 + q^0 * z 7 + 0 + 0 + 0 + 0 + q^1 * z 12 + 0 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w10]
    change 0 + 0 + 0 + q^1 * z 2 + 0 + q^0 * z 4 + 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 11 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w10]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 9 + q^0 * z 10 + 0 + 0 + q^0 * z 13 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w10]
    change 0 + q^1 * z 0 + q^0 * z 1 + 0 + q^0 * z 3 + 0 + q^0 * z 5 + 0 + 0 + q^0 * z 8 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w10]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 6 + q^0 * z 7 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring

lemma row_w11 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(0,1),(0,3)] 0 1 2 3 = w11 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w11]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w11]
    change 0 + 0 + 0 + q^2 * z 2 + 0 + q^1 * z 4 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 11 + q^1 * z 12 + 0 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w11]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w11]
    change 0 + q^2 * z 0 + q^1 * z 1 + 0 + q^1 * z 3 + 0 + q^1 * z 5 + q^1 * z 6 + q^0 * z 7 + q^1 * z 8 + q^1 * z 9 + q^0 * z 10 + 0 + 0 + q^0 * z 13 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w11]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring

lemma row_w12 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(2,3)] 0 1 2 3 = w12 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w12]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w12]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w12]
    change 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 5 + 0 + q^0 * z 7 + 0 + q^1 * z 9 + q^0 * z 10 + q^0 * z 11 + q^0 * z 12 + q^1 * z 13 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w12]
    change 0 + q^1 * z 0 + q^0 * z 1 + q^0 * z 2 + q^1 * z 3 + q^0 * z 4 + 0 + q^0 * z 6 + 0 + q^0 * z 8 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w12]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring

lemma row_w13 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(0,2),(0,3)] 0 1 2 3 = w13 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w13]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w13]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w13]
    change 0 + 0 + 0 + 0 + 0 + 0 + q^2 * z 5 + 0 + q^1 * z 7 + 0 + 0 + 0 + q^1 * z 11 + 0 + q^1 * z 13 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w13]
    change 0 + q^2 * z 0 + q^1 * z 1 + q^1 * z 2 + q^1 * z 3 + q^0 * z 4 + 0 + q^1 * z 6 + 0 + q^1 * z 8 + q^1 * z 9 + q^0 * z 10 + 0 + q^0 * z 12 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w13]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring

lemma row_w14 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(1,2),(1,3)] 0 1 2 3 = w14 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w14]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w14]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w14]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^2 * z 9 + q^1 * z 10 + 0 + q^1 * z 12 + q^1 * z 13 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w14]
    change 0 + q^2 * z 0 + q^1 * z 1 + q^1 * z 2 + q^1 * z 3 + q^0 * z 4 + q^1 * z 5 + q^1 * z 6 + q^0 * z 7 + q^1 * z 8 + 0 + 0 + q^0 * z 11 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w14]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring

lemma row_w15 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(0,1),(0,2),(0,3)] 0 1 2 3 = w15 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w15]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w15]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w15]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w15]
    change 0 + q^3 * z 0 + q^2 * z 1 + q^2 * z 2 + q^2 * z 3 + q^1 * z 4 + q^2 * z 5 + q^2 * z 6 + q^1 * z 7 + q^2 * z 8 + q^2 * z 9 + q^1 * z 10 + q^1 * z 11 + q^1 * z 12 + q^1 * z 13 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w15]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring

lemma row_x0 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [] 0 1 0 2 = x0 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,x0]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 8 + q^0 * z 9 + q^0 * z 10 + q^0 * z 11 + q^0 * z 12 + q^0 * z 13 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,x0]
    change 0 + 0 + 0 + q^0 * z 2 + q^0 * z 3 + q^0 * z 4 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x0]
    change 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 5 + q^0 * z 6 + q^0 * z 7 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x0]
    change 0 + q^0 * z 0 + q^0 * z 1 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x0]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 8 + q^0 * z 9 + q^0 * z 10 + 0 + 0 + 0 + 0 = _
    ring

lemma row_x03 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(0,3)] 0 1 0 2 = x03 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,x03]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 8 + 0 + q^0 * z 10 + q^1 * z 11 + 0 + 0 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,x03]
    change 0 + 0 + 0 + q^1 * z 2 + 0 + q^0 * z 4 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 12 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x03]
    change 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 5 + 0 + q^0 * z 7 + 0 + 0 + 0 + 0 + 0 + q^0 * z 13 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x03]
    change 0 + q^1 * z 0 + q^0 * z 1 + 0 + q^0 * z 3 + 0 + 0 + q^0 * z 6 + 0 + 0 + q^0 * z 9 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x03]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 8 + 0 + q^0 * z 10 + 0 + 0 + 0 + 0 = _
    ring

lemma row_x13 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(1,3)] 0 1 0 2 = x13 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,x13]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 9 + q^0 * z 10 + 0 + q^1 * z 12 + q^0 * z 13 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,x13]
    change 0 + 0 + 0 + q^1 * z 2 + 0 + q^0 * z 4 + 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 11 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x13]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 6 + q^0 * z 7 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x13]
    change 0 + q^1 * z 0 + q^0 * z 1 + 0 + q^0 * z 3 + 0 + q^0 * z 5 + 0 + 0 + q^0 * z 8 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x13]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 9 + q^0 * z 10 + 0 + 0 + q^0 * z 13 + 0 = _
    ring

lemma row_x23 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(2,3)] 0 1 0 2 = x23 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,x23]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 9 + q^0 * z 10 + 0 + q^0 * z 12 + q^1 * z 13 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,x23]
    change 0 + 0 + 0 + 0 + q^1 * z 3 + q^0 * z 4 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x23]
    change 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 5 + 0 + q^0 * z 7 + 0 + 0 + 0 + q^0 * z 11 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x23]
    change 0 + q^1 * z 0 + q^0 * z 1 + q^0 * z 2 + 0 + 0 + 0 + q^0 * z 6 + 0 + q^0 * z 8 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x23]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 9 + q^0 * z 10 + 0 + q^0 * z 12 + 0 + 0 = _
    ring

lemma row_y0 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [] 0 2 0 3 = y0 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,y0]
    change 0 + 0 + 0 + 0 + q^0 * z 3 + q^0 * z 4 + 0 + 0 + 0 + 0 + q^0 * z 9 + q^0 * z 10 + 0 + q^0 * z 12 + q^0 * z 13 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,y0]
    change 0 + 0 + q^0 * z 1 + 0 + 0 + 0 + 0 + q^0 * z 6 + q^0 * z 7 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,y0]
    change 0 + 0 + 0 + q^0 * z 2 + 0 + 0 + 0 + 0 + 0 + q^0 * z 8 + 0 + 0 + q^0 * z 11 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,y0]
    change 0 + q^0 * z 0 + 0 + 0 + 0 + 0 + q^0 * z 5 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,y0]
    change 0 + 0 + 0 + 0 + q^0 * z 3 + 0 + 0 + 0 + 0 + 0 + q^0 * z 9 + 0 + 0 + 0 + q^0 * z 13 + 0 = _
    ring

end RC.Hub
