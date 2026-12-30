import HubSevenArithmetic

/-!
Both DFS programs use the same terminal update. Split on the two signed
conditions once, keeping the connectivity predicates opaque.
-/
noncomputable section
open scoped Classical
namespace RC.Hub.Seven

lemma terminal_update (f : ℕ → ℤ) (n : ℕ) (p m : Prop) [Decidable p] [Decidable m]
    (hn : n < 15) (hf : ∀ k < 15, -32768 ≤ f k ∧ f k < 32768)
    (hl : -32768 ≤ f n - 1) :
    (if p then packPoly f + (1 <<< (16*n))
     else if m then packPoly f - (1 <<< (16*n)) else packPoly f) =
    packPoly (fun k => f k + if n = k then (if p then 1 else if m then -1 else 0) else 0) := by
  by_cases hp : p
  · simp only [if_pos hp]
    rw [packPoly_add_unit hn hf]
    apply congrArg packPoly
    funext k
    by_cases hk : k = n
    · subst k; simp
    · simp [hk,Ne.symm hk]
  simp only [if_neg hp]
  by_cases hm : m
  · simp only [if_pos hm]
    rw [packPoly_sub_unit hn hf hl]
    apply congrArg packPoly
    funext k
    by_cases hk : k = n
    · subst k; simp [sub_eq_add_neg]
    · simp [hk,Ne.symm hk]
  simp [hm]

end RC.Hub.Seven
