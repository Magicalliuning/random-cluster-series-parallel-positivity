import HubTripleMarginal
import HubBarrier

/-!
The five columns of the exact graph gluing map with the second mark
isolated in the added piece. The finite check only compares two encodings
of partitions of four labels. It never enumerates internal graphs.
-/
noncomputable section
open Finset
open scoped Classical
namespace RC.Hub.Triple

def column (q : ℝ) (z : ℕ → ℝ) (j k : ℕ) : ℝ :=
  ∑ i ∈ range 15, if glue4Code i j = k then q ^ glue4Excess i j * z i else 0

def MatchColumn (j : ℕ) (L : Wires) : Prop :=
  ∀ i ∈ List.range 15, glue4Code i j = code (route (repr4 i) L).2 ∧
    glue4Excess i j = (route (repr4 i) L).1

theorem five_columns :
    MatchColumn 14 [] ∧ MatchColumn 7 [(0,2)] ∧ MatchColumn 11 [(0,3)] ∧
    MatchColumn 13 [(2,3)] ∧ MatchColumn 5 [(0,2),(0,3)] := by
  unfold MatchColumn
  decide +kernel

lemma column_indicator (q : ℝ) (z : ℕ → ℝ) {j : ℕ} {L : Wires}
    (h : MatchColumn j L) (P : Labels → Bool)
    (hp : ∀ u v : Labels, (∀ x y, u x = u y ↔ v x = v y) → (P u = true ↔ P v = true)) :
    indicator q (column q z j) [] P = indicator q z L P := by
  let b := fun k => if P (repr4 k) then (1 : ℝ) else 0
  have hx : indicator q (column q z j) [] P =
      ∑ k ∈ range 15, b k * column q z j k := by
    simp only [indicator,route,b,pow_zero,one_mul,ite_mul,zero_mul]
  rw [hx]
  simp only [column,mul_sum]
  rw [sum_comm]
  unfold indicator
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hc,he⟩ := h i (List.mem_range.mpr (mem_range.mp hi))
  have hm : glue4Code i j ∈ range 15 := mem_range.mpr (code_lt _)
  simp only [mul_ite,mul_zero,sum_ite_eq,if_pos hm]
  have hp' := hp (route (repr4 i) L).2 (repr4 (glue4Code i j))
    (by rw [hc];exact repr_eq _)
  simp only [b,he,ite_mul,one_mul,zero_mul,← hp']

theorem column_law (q : ℝ) (z : ℕ → ℝ) {j : ℕ} {L : Wires}
    (h : MatchColumn j L) :
    w00 q (column q z j) = profile q z L 0 1 2 3 := by
  rw [← row_w00]
  apply law_ext
  all_goals
    simp only [profile]
    apply column_indicator q z h
    intro u v hu
    simp only [decide_eq_true_eq,Ne,hu]

lemma five_maps (q : ℝ) (z : ℕ → ℝ) :
    w00 q (column q z 14) = w00 q z ∧
    w00 q (column q z 7) = w05 q z ∧
    w00 q (column q z 11) = w09 q z ∧
    w00 q (column q z 13) = w12 q z ∧
    w00 q (column q z 5) = w13 q z := by
  obtain ⟨ha,hb,hc,hk,ht⟩ := five_columns
  exact ⟨(column_law q z ha).trans (row_w00 q z),
    (column_law q z hb).trans (row_w05 q z),
    (column_law q z hc).trans (row_w09 q z),
    (column_law q z hk).trans (row_w12 q z),
    (column_law q z ht).trans (row_w13 q z)⟩

lemma sparse_split (q : ℝ) (z : ℕ → ℝ) {w : ℕ → ℝ} (hw : Sparse w) (k : ℕ) :
    glue4 q z w k = w 14 * column q z 14 k + w 7 * column q z 7 k +
      w 11 * column q z 11 k + w 13 * column q z 13 k + w 5 * column q z 5 k := by
  rw [glue4,sum_comm]
  trans ∑ j ∈ range 15, w j * column q z j k
  · refine sum_congr rfl fun j _ => ?_
    rw [column,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split <;> ring
  rw [fifteen,hw.i0,hw.i1,hw.i2,hw.i3,hw.i4,hw.i6,hw.i8,hw.i9,hw.i10,hw.i12]
  ring

set_option maxHeartbeats 1500000 in
theorem sparse_law (q : ℝ) (z : ℕ → ℝ) {w : ℕ → ℝ} (hw : Sparse w) :
    w00 q (glue4 q z w) =
      combine (w 14) (w 7) (w 11) (w 13) (w 5)
        (w00 q z) (w05 q z) (w09 q z) (w12 q z) (w13 q z) := by
  obtain ⟨ha,hb,hc,hk,ht⟩ := five_maps q z
  rw [← ha,← hb,← hc,← hk,← ht]
  apply law_ext
  all_goals
    simp only [combine,w00,sparse_split q z hw]
    ring

theorem glue_nonneg {q : ℝ} {z w : ℕ → ℝ}
    (H : Eligible q z) (hw : Sparse w) (hb : Boundary (w 14) (w 7) (w 11) (w 13) (w 5)) :
    0 ≤ (w00 q (glue4 q z w)).cov := by
  rw [sparse_law q z hw]
  exact form_nonneg H hb

end RC.Hub.Triple
