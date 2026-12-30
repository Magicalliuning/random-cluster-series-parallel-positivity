import HubSevenBase

/-!
A necessary witness for failure at a prescribed q in [0,1].
The same contracted list has a negative q-weighted sum and a negative
integer prefix sum. Neither condition alone is used as a counterexample.
-/

noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
namespace RC.Hub.Seven
open RC.Hub RC.Hub.Base

def evalGraded (q : ℝ) (m : ℕ) (f : ℕ → ℤ) : ℝ :=
  ∑ k ∈ range m, q^k * (f k : ℝ)

/-- Finite summation by parts with nonnegative partial sums. -/
lemma prefix_bound (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (f : ℕ → ℤ) (m : ℕ)
    (h : ∀ t ≤ m, 0 ≤ ∑ k ∈ range t, f k) :
    q ^ m * ((∑ k ∈ range m, f k : ℤ) : ℝ) ≤ evalGraded q m f := by
  induction m with
  | zero => simp [evalGraded]
  | succ m ih =>
    have hi := ih (fun t ht => h t (ht.trans (Nat.le_succ _)))
    have hs : 0 ≤ ((∑ k ∈ range (m + 1), f k : ℤ) : ℝ) :=
      by exact_mod_cast h (m + 1) le_rfl
    calc
      _ ≤ q ^ m * ((∑ k ∈ range (m + 1), f k : ℤ) : ℝ) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (pow_nonneg hq _) hq') hs
      _ = q ^ m * ((∑ k ∈ range m, f k : ℤ) : ℝ) + q ^ m * (f m : ℝ) := by
        rw [sum_range_succ,Int.cast_add,mul_add]
      _ ≤ evalGraded q m f + q ^ m * (f m : ℝ) := add_le_add hi le_rfl
      _ = _ := by rw [evalGraded,evalGraded,sum_range_succ]

theorem negative_prefix (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (f : ℕ → ℤ) (m : ℕ)
    (he : evalGraded q m f < 0) :
    ∃ t, 0 < t ∧ t ≤ m ∧ (∑ k ∈ range t, f k) < 0 := by
  by_contra! hn
  have h : ∀ t ≤ m, 0 ≤ ∑ k ∈ range t, f k := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | hp
    · simp
    exact hn t hp ht
  have hcast : 0 ≤ ((∑ k ∈ range m, f k : ℤ) : ℝ) := by exact_mod_cast h m le_rfl
  exact he.not_ge ((mul_nonneg (pow_nonneg hq m) hcast).trans (prefix_bound q hq hq' f m h))

variable {n : ℕ}

/-- The integer prefix has a direct cut-off interpretation in the two
copies, with all double-use edges retained in each copy. -/
theorem prefix_counts (a b c d : Fin n) (I T : Ed (Fin n)) (t : ℕ) :
    ∑ k ∈ range t, C_acc a b c d k (T.toList.map sym2Pair) I I =
      ∑ A ∈ T.powerset, if CC (A ∪ I) + CC ((T \ A) ∪ I) < t then
        splitSign a b c d (A ∪ I) ((T \ A) ∪ I) else 0 := by
  simp only [C_acc_eq_sum_powerset]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  simp only [sum_ite_eq,mem_range]

theorem common_quotient (I : Ed (Fin n)) :
    ∃ p : Fin n → Fin (CC I), Function.Surjective p ∧
      (∀ x y, p x = p y ↔ CE x y I) ∧
      ∀ (a b c d : Fin n) (es : List (Fin n × Fin n)) (k : ℕ),
        C_acc a b c d k es I I =
        C_list (p a) (p b) (p c) (p d) (es.map (Prod.map p p)) k := by
  let e := Finite.equivFin (spanningGraph I).ConnectedComponent
  let p : Fin n → Fin (CC I) := e ∘ (spanningGraph I).connectedComponentMk
  have hp : Function.Surjective p := e.surjective.comp (components_onto I)
  have hk : ∀ x y, p x = p y ↔ CE x y I := fun _ _ =>
    e.injective.eq_iff.trans SimpleGraph.ConnectedComponent.eq
  refine ⟨p,hp,hk,?_⟩
  intro a b c d es k
  simpa only [C_list, union_empty, image_empty] using
    C_acc_contract p hp I hk a b c d k es ∅ ∅

def fiber (a b c d : Fin n) (I T : Ed (Fin n)) (k : ℕ) : ℤ :=
  C_acc a b c d k (T.toList.map sym2Pair) I I

theorem negative_fiber (E : Ed (Fin n)) (z : Sym2 (Fin n) → ℝ) (q : ℝ)
    (a b c d : Fin n) (hz : ∀ e ∈ E, 0 ≤ z e)
    (h : (gradedLaw E z q ![a,b,c,d]).cov < 0) :
    ∃ I ⊆ E, ∃ T ⊆ E \ I, evalGraded q (2*n+1) (fiber a b c d I T) < 0 := by
  by_contra! hn
  have hh : 0 ≤ 2 * (gradedLaw E z q ![a,b,c,d]).cov := by
    rw [cov_eq_sum_C_acc]
    refine sum_nonneg fun I hI => sum_nonneg fun T hT => ?_
    refine mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => sq_nonneg _) ?_)
      (hn _ (mem_powerset.mp hI) _ (mem_powerset.mp hT))
    exact prod_nonneg fun e he => hz e (mem_sdiff.mp (mem_powerset.mp hT he)).1
  linarith

/-- A negative covariance needs both signs on the same quotient list.
Its order is exactly the number of common-edge components. Its edge
list can have loops, parallel edges and coincident terminals. -/
theorem bad_quotient (G : SimpleGraph (Fin n)) (z : Sym2 (Fin n) → ℝ) (q : ℝ)
    (a b c d : Fin n) (hz : ∀ e ∈ G.edgeSet, 0 < z e) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : ¬ CorrelationInequality G q z a b c d) :
    ∃ I ⊆ G.edgeFinset, ∃ T ⊆ G.edgeFinset \ I,
      ∃ p : Fin n → Fin (CC I), Function.Surjective p ∧
        (∀ x y, p x = p y ↔ CE x y I) ∧
        let L := (T.toList.map sym2Pair).map (Prod.map p p)
        let f := C_list (p a) (p b) (p c) (p d) L
        evalGraded q (2*n+1) f < 0 ∧
        ∃ t, 0 < t ∧ t ≤ 2*n+1 ∧ (∑ k ∈ range t, f k) < 0 := by
  have hb : (gradedLaw G.edgeFinset z q ![a,b,c,d]).cov < 0 :=
    lt_of_not_ge fun hc => h ((graded_iff G q z ![a,b,c,d]).mpr hc)
  obtain ⟨I,hI,T,hT,hneg⟩ := negative_fiber _ z q a b c d
    (fun e he => (hz e (SimpleGraph.mem_edgeFinset.mp he)).le) hb
  obtain ⟨p,hp,hk,hcoeff⟩ := common_quotient I
  refine ⟨I,hI,T,hT,p,hp,hk,?_⟩
  have hfun : fiber a b c d I T =
      C_list (p a) (p b) (p c) (p d) ((T.toList.map sym2Pair).map (Prod.map p p)) :=
    funext (hcoeff a b c d _)
  rw [hfun] at hneg
  exact ⟨hneg,negative_prefix q hq hq' _ _ hneg⟩

end RC.Hub.Seven
