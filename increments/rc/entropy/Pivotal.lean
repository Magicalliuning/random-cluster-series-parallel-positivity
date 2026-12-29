import Rank
import Loss
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation

namespace RC
open Rank

/-- Along an exchange, breaking a genuine connection cannot increase the
two-copy weight. This also holds after fixing arbitrary external edges. -/
lemma break_count {V : Type*} [Finite V] (R S : Finset (Sym2 V)) (e : Sym2 V) (a b : V)
    (h : connectivityEvent a b R) (h' : ¬ connectivityEvent a b (R.erase e)) :
    componentCount R + componentCount S ≤
      componentCount (R.erase e) + componentCount (insert e S) := by
  have hn : componentCount R < componentCount (R.erase e) := by
    apply lt_of_le_of_ne (count_anti (erase_subset e R))
    exact fun hc => h' ((eq_count_conn (erase_subset e R) hc.symm a b).mpr h)
  induction e using Sym2.ind with
  | _ u v =>
    have hh := count_insert S u v
    split at hh <;> omega

lemma break_weight {V : Type*} [Finite V] (R S : Finset (Sym2 V)) (e : Sym2 V) (a b : V)
    (h : connectivityEvent a b R) (h' : ¬ connectivityEvent a b (R.erase e))
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    q ^ (componentCount (R.erase e) + componentCount (insert e S)) ≤
      q ^ (componentCount R + componentCount S) :=
  pow_le_pow_of_le_one hq.le hq'.le (break_count _ _ _ _ _ h h')

namespace Barrier

lemma bad_exchange (n : ℕ) (hn : 2 ≤ n) (q : ℝ) :
    ∃ (A : State n) (e : E n), e ∈ A ∧ X A ∧ ¬X (A.erase e) ∧
        cost q A = q ∧ cost q (A.erase e) = 1 := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let A : State n := insert (Sum.inl false) (row n 0 ∪ strip 1 {i} ∪ strip 2 {i})
  let e : E n := Sum.inr (0,i)
  have he : e ∈ A := by simp [e,A]
  have hx : X A := ⟨mem_insert_self _ _,Or.inl
    ((subset_union_left.trans subset_union_left).trans (subset_insert _ _))⟩
  have hf : ¬ X (A.erase e) := by
    intro h
    rcases h.2 with h'|h'
    · exact notMem_erase _ _ (h' (show e ∈ row n 0 by simp [e]))
    · have := h'.1 (show Sum.inr (1,j) ∈ row n 1 by simp)
      simp [e,A,hij.symm] at this
  have hA : mixed A = univ.erase i := by
    ext t
    simp only [mixed,mem_filter,mem_erase,mem_univ,true_and,and_true]
    constructor
    · rintro ⟨_,k,hk⟩ rfl
      fin_cases k <;> simp [A] at hk
    · intro ht
      exact ⟨⟨0,by simp [A]⟩,⟨1,by simp [A,ht]⟩⟩
  have hB : mixed (A.erase e) = univ := by
    ext t
    simp only [mixed,mem_filter,mem_univ,true_and,iff_true]
    by_cases ht : t = i
    · subst t
      exact ⟨⟨1,by simp [A,e]⟩,⟨0,notMem_erase _ _⟩⟩
    exact ⟨⟨0,by simp [A,e,ht]⟩,⟨1,by simp [A,e,ht]⟩⟩
  refine ⟨A,e,he,hx,hf,?_,?_⟩
  · rw [cost,hA,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
      show n-(n-1) = 1 by omega,pow_one]
  · simp [cost,hB]

/-- No realization on a graph even allowing extra fixed edges and an
arbitrary common positive scaling of the weights. Only X is used. -/
theorem no_realization (n : ℕ) (hn : 2 ≤ n) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    {V : Type*} [Finite V] (a b : V)
    (R S : State n → Finset (Sym2 V)) (w : ℝ) (hw : 0 < w)
    (move : ∀ A : State n, ∀ e ∈ A, ∃ f, R (A.erase e) = (R A).erase f ∧
      S (A.erase e) = insert f (S A))
    (test : ∀ A, X A ↔ connectivityEvent a b (R A)) :
    ¬ ∀ A : State n, cost q A = w * q ^ (componentCount (R A) + componentCount (S A)) := by
  intro hc
  obtain ⟨A,e,he,hx,hx',h1,h2⟩ := bad_exchange n hn q
  obtain ⟨f,hr,hs⟩ := move A e he
  have hbr : ¬connectivityEvent a b ((R A).erase f) := by
    rw [← hr,← test]
    exact hx'
  have hw' := mul_le_mul_of_nonneg_left
    (break_weight (R A) (S A) f a b ((test A).mp hx) hbr hq hq') hw.le
  rw [← hr,← hs,← hc,← hc,h2,h1] at hw'
  exact hq'.not_ge hw'

end Barrier
end RC
