import Packing
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
open scoped Classical
namespace RC.Barrier

variable {n : ℕ}
abbrev E (n : ℕ) := Bool ⊕ (Fin 3 × Fin n)
abbrev State (n : ℕ) := Finset (E n)
def row (n : ℕ) (j : Fin 3) : State n :=
  univ.image fun i : Fin n => Sum.inr (j,i)
def strip (j : Fin 3) (U : Finset (Fin n)) : State n :=
  U.image fun i => Sum.inr (j,i)

@[simp] lemma in_strip (j k : Fin 3) (i : Fin n) (U : Finset (Fin n)) :
    Sum.inr (j,i) ∈ strip k U ↔ k = j ∧ i ∈ U := by simp [strip, and_comm]

@[simp] lemma notin_strip (b : Bool) (k : Fin 3) (U : Finset (Fin n)) :
    Sum.inl b ∉ strip k U := by simp [strip]

@[simp] lemma in_row (j k : Fin 3) (i : Fin n) :
    Sum.inr (j,i) ∈ row n k ↔ k = j := by simp [row]

@[simp] lemma notin_row (b : Bool) (k : Fin 3) :
    Sum.inl b ∉ row n k := by simp [row]

lemma strip_row (k : Fin 3) : strip k (univ : Finset (Fin n)) = row n k := rfl

def X (A : State n) : Prop :=
  Sum.inl false ∈ A ∧ (row n 0 ⊆ A ∨ (row n 1 ⊆ A ∧ row n 2 ⊆ A))
def Y (A : State n) : Prop :=
  Sum.inl true ∈ A ∧ (row n 1 ⊆ A ∨ (row n 0 ⊆ A ∧ row n 2 ⊆ A))

lemma X_mono : Monotone (X (n := n)) := by
  intro A B h hA
  exact ⟨h hA.1,hA.2.imp (fun h' => h'.trans h) (fun h' => ⟨h'.1.trans h,h'.2.trans h⟩)⟩
lemma Y_mono : Monotone (Y (n := n)) := by
  intro A B h hA
  exact ⟨h hA.1,hA.2.imp (fun h' => h'.trans h) (fun h' => ⟨h'.1.trans h,h'.2.trans h⟩)⟩

def source (A : State n) : Prop := (X A ∧ ¬Y A) ∧ Y Aᶜ ∧ ¬X Aᶜ
def target (B : State n) : Prop := (X Bᶜ ∧ Y Bᶜ) ∧ ¬X B ∧ ¬Y B
def srcSet (U : Finset (Fin n)) : State n :=
  insert (Sum.inl false) (row n 0 ∪ strip 2 U)

lemma source_mem (U : Finset (Fin n)) : source (srcSet U) := by
  refine ⟨⟨⟨mem_insert_self _ _,Or.inl (subset_union_left.trans (subset_insert _ _))⟩,
    fun h => ?_⟩,⟨?_,Or.inl ?_⟩,fun h => ?_⟩
  · simpa [srcSet] using h.1
  · simp [srcSet]
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    simp [srcSet]
  · simpa [srcSet] using h.1

lemma src_inj : Function.Injective (srcSet (n := n)) := by
  intro U W h
  ext i
  have hh := congrArg (fun A : State n => Sum.inr (2,i) ∈ A) h
  simpa [srcSet] using hh

lemma target_mem (k : Fin 3) (U : Finset (Fin n)) : target (strip k U) := by
  have h (j : Fin 3) (hne : k ≠ j) : row n j ⊆ (strip k U)ᶜ := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    simp [hne]
  refine ⟨⟨⟨by simp,?_⟩,⟨by simp,?_⟩⟩,fun x => notin_strip _ _ _ x.1,fun y => notin_strip _ _ _ y.1⟩
  · by_cases hk : k = 0
    · subst k; exact Or.inr ⟨h _ (by decide),h _ (by decide)⟩
    exact Or.inl (h _ hk)
  · by_cases hk : k = 1
    · subst k; exact Or.inr ⟨h _ (by decide),h _ (by decide)⟩
    exact Or.inl (h _ hk)

lemma target_strip {B : State n} (hb : target B) :
    ∃ k : Fin 3, ∃ U : Finset (Fin n), B = strip k U := by
  have hg : ∀ b, Sum.inl b ∉ B := by
    rintro (_|_)
    · exact mem_compl.mp hb.1.1.1
    · exact mem_compl.mp hb.1.2.1
  have hh : ∃ k : Fin 3, ∀ j : Fin 3, j ≠ k → row n j ⊆ Bᶜ := by
    rcases hb.1.1.2 with h|h
    · rcases hb.1.2.2 with h'|h'
      · exact ⟨2,by intro j; fin_cases j <;> simp [h,h']⟩
      · exact ⟨1,by intro j; fin_cases j <;> simp [h'.1,h'.2]⟩
    · exact ⟨0,by intro j; fin_cases j <;> simp [h.1,h.2]⟩
  obtain ⟨k,hk⟩ := hh
  refine ⟨k,univ.filter fun i => Sum.inr (k,i) ∈ B,?_⟩
  ext e
  rcases e with b|⟨j,i⟩
  · simp [hg]
  · by_cases hj : k = j
    · subst j; simp
    have hn := mem_compl.mp (hk j (Ne.symm hj) (show Sum.inr (j,i) ∈ row n j by simp))
    simp [hj,hn]

/-- One unit per triple on which all three bits agree. Guards are ignored. -/
def mixed (A : State n) : Finset (Fin n) := univ.filter fun i =>
  (∃ j : Fin 3, Sum.inr (j,i) ∈ A) ∧ ∃ k : Fin 3, Sum.inr (k,i) ∉ A
def cost (q : ℝ) (A : State n) := q ^ (n - (mixed A).card)

lemma cost_src (q : ℝ) (U : Finset (Fin n)) : cost q (srcSet U) = 1 := by
  have h : mixed (srcSet U) = univ := by
    ext i
    simp only [mixed,mem_filter,mem_univ,true_and,iff_true]
    exact ⟨⟨0,by simp [srcSet]⟩,⟨1,by simp [srcSet]⟩⟩
  simp [cost,h]

lemma cost_strip (q : ℝ) (j : Fin 3) (U : Finset (Fin n)) :
    cost q (strip j U) = q ^ (n-U.card) := by
  have h : mixed (strip j U) = U := by
    ext i
    simp only [mixed,mem_filter,mem_univ,true_and,in_strip]
    constructor
    · rintro ⟨⟨_,_,h⟩,_⟩; exact h
    · intro hu
      refine ⟨⟨j,rfl,hu⟩,?_⟩
      by_cases hj : j = 0
      · exact ⟨1,fun hh => (by decide : (0:Fin 3) ≠ 1) (hj.symm.trans hh.1)⟩
      exact ⟨0,fun hh => hj hh.1⟩
  rw [cost,h]

lemma cover (q : ℝ) (U W : Finset (Fin n)) :
    ∃ B : State n, target B ∧ srcSet U \ srcSet W ⊆ B ∧ cost q (srcSet U) = cost q B := by
  refine ⟨strip 2 univ,target_mem _ _,?_,by simp [cost_src,cost_strip]⟩
  intro e he
  rcases e with b | ⟨j,i⟩
  · simp [srcSet] at he
  · simp [srcSet] at he ⊢
    grind

theorem opposite_repairs (q : ℝ) (U : Finset (Fin n)) (hn : 0 < n) :
    ∃ B C : State n, target B ∧ target C ∧ B ≠ C ∧
      B ⊆ srcSet U ∧ C ⊆ (srcSet U)ᶜ ∧ cost q B = cost q (srcSet U) ∧
      cost q C = cost q (srcSet U) := by
  refine ⟨strip 0 univ,strip 1 univ,target_mem _ _,target_mem _ _,?_,?_,?_,?_,?_⟩
  · intro he
    have hm : Sum.inr (0,⟨0,hn⟩) ∈ strip 0 (univ : Finset (Fin n)) := by simp
    rw [he] at hm
    simp at hm
  · rw [strip_row]; exact subset_union_left.trans (subset_insert _ _)
  · intro e h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    simp [srcSet]
  · simp [cost_src,cost_strip]
  · simp [cost_src,cost_strip]

end RC.Barrier
