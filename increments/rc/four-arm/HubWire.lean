import HubPartition

/-! Exhaustive wiring on four terminal labels and the partition-sum identity
that justifies the 15-state calculation on an arbitrary finite graph. -/

noncomputable section
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

abbrev Wire := Fin 4 × Fin 4
abbrev Wires := List Wire
def merge (x : Labels) (e : Wire) : Labels :=
  fun i => if x i = x e.1 then x e.2 else x i

def route (x : Labels) : Wires → ℕ × Labels
  | [] => (0,x)
  | e::L =>
    let a := route x L
    (a.1 + (if a.2 e.1 = a.2 e.2 then 1 else 0),merge a.2 e)

variable {V : Type*} [DecidableEq V]

def pins (a : Quad V) : Wires → Ed V
  | [] => ∅
  | e::L => insert s(a e.1,a e.2) (pins a L)

lemma merge_ok (a : Quad V) (F : Ed V) (x : Labels)
    (h : ∀ i j, CE (a i) (a j) F ↔ x i = x j) (e : Wire) :
    ∀ i j, CE (a i) (a j) (insert s(a e.1,a e.2) F) ↔ merge x e i = merge x e j := by
  intro i j
  simp only [conn_add_edge,h,merge]
  split_ifs <;> grind

variable [Finite V]

theorem route_ok (a : Quad V) (A : Ed V) (L : Wires) :
    let m := route (repr4 (partition a A)) L
    CC (pins a L ∪ A) + L.length = CC A + m.1 ∧
      ∀ i j, CE (a i) (a j) (pins a L ∪ A) ↔ m.2 i = m.2 j := by
  induction L with
  | nil =>
    simp only [route,pins,empty_union,List.length_nil,add_zero,true_and]
    exact links a A
  | cons e L ih =>
    obtain ⟨hk,he⟩ := ih
    simp only [route,pins,insert_union,List.length_cons]
    refine ⟨?_,merge_ok _ _ _ he e⟩
    have ht := count_insert (pins a L ∪ A) (a e.1) (a e.2)
    simp only [he] at ht
    split at ht <;> rename_i hh <;> simp [hh] <;> omega

def indicator (q : ℝ) (z : ℕ → ℝ) (L : Wires) (P : Labels → Bool) : ℝ :=
  ∑ i ∈ range 15, let v := route (repr4 i) L
    if P v.2 then q^v.1 * z i else 0

omit [DecidableEq V] in
lemma range_of_mass (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (I : ℕ → ℝ) :
    (∑ i ∈ range 15, I i * masses E z q a i) =
      ∑ A ∈ E.powerset, I (partition a A) *
        OMA.S_random_cluster_connectivity_positive_correlation.weight q z A := by
  simp only [masses,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  have hi : partition a A ∈ range 15 := mem_range.mpr (partition_lt a A)
  rw [sum_congr (s₂ := range 15) (g := fun i =>
    if partition a A = i then I i * OMA.S_random_cluster_connectivity_positive_correlation.weight q z A
    else 0) rfl (by
      intro i hh
      simp only [safe,if_pos (mem_range.mp hh),mul_ite,mul_zero])]
  rw [sum_ite_eq,if_pos hi]

lemma pin_read (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (L : Wires) (X : Event V) (P : Labels → Bool)
    (h : ∀ A x, (∀ i j, CE (a i) (a j) A ↔ x i = x j) → (X A ↔ P x)) :
    q^L.length * μ E z q (pins a L) X = indicator q (masses E z q a) L P := by
  let I (i : ℕ) := let r := route (repr4 i) L
                  if P r.2 then q^r.1 else 0
  have hv : indicator q (masses E z q a) L P =
      ∑ i ∈ range 15, I i * masses E z q a i := by
    refine sum_congr rfl fun i _ => ?_
    simp only [I,ite_mul,zero_mul]
  rw [hv,range_of_mass,μ,mul_sum]
  refine sum_congr rfl fun A _ => ?_
  obtain ⟨hk,he⟩ := route_ok a A L
  have hx := h _ _ he
  dsimp only [I,OMA.S_random_cluster_connectivity_positive_correlation.weight]
  by_cases hX : X (pins a L ∪ A)
  · rw [if_pos hX,if_pos (hx.mp hX)]
    rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add]
    congr 2
    omega
  rw [if_neg hX,if_neg (mt hx.mpr hX)]
  simp

def profile (q : ℝ) (z : ℕ → ℝ) (L : Wires) (i j k l : Fin 4) : Law :=
  let h := indicator q z L
  ⟨h (fun x => decide (x i ≠ x j ∧ x k ≠ x l)),
   h (fun x => decide (x i = x j ∧ x k ≠ x l)),
   h (fun x => decide (x i ≠ x j ∧ x k = x l)),
   h (fun x => decide (x i = x j ∧ x k = x l)),
   h (fun x => decide (x k ≠ x l ∧ (x k = x i ∧ x l = x j ∨ x k = x j ∧ x l = x i)))⟩

lemma law_ext {w v : Law} (h₀ : w.D = v.D) (h₁ : w.U = v.U) (h₂ : w.V = v.V)
    (h₃ : w.W = v.W) (h₄ : w.J = v.J) : w = v := by
  cases w; cases v; congr

theorem profile_law (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (L : Wires) (i j k l : Fin 4) :
    (readLaw E z q (pins a L) (a i) (a j) (a k) (a l)).scale (q^L.length) =
      profile q (masses E z q a) L i j k l := by
  apply law_ext
  all_goals
    simp only [Law.scale,readLaw,profile]
    apply pin_read
    intro A x h
  · simp only [h,decide_eq_true_eq]
  · simp only [h,decide_eq_true_eq]
  · simp only [h,decide_eq_true_eq]
  · simp only [h,decide_eq_true_eq]
  · simp only [jump_iff,h,decide_eq_true_eq]

theorem adjacent_profile (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E, 0 ≤ z e) (a : Quad V)
    (L : Wires) (i j k : Fin 4) :
    let w := profile q (masses E z q a) L i j i k
    0 ≤ w.upper q ∧ 0 ≤ w.fstLower ∧ 0 ≤ w.sndLower := by
  rw [← profile_law]
  obtain ⟨h₁,h₂,h₃⟩ := incident_bounds E z q (pins a L) (a i) (a j) (a k) hq hq' hz
  simp only [Law.scale_upper,Law.scale_fst,Law.scale_snd]
  exact ⟨mul_nonneg (sq_nonneg _) h₁,mul_nonneg (sq_nonneg _) h₂,mul_nonneg (sq_nonneg _) h₃⟩

end RC.Hub
