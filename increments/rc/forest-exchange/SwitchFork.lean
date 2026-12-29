import SwitchBound

/-!
Removing one unmarked three-edge star leaves an exterior edge set H.
If the three spokes have one color, contracting one of them amounts to
forcing the other two into that same color, leaving the other side alone.
-/
noncomputable section
open Finset
open scoped Classical
namespace RC.Switch
variable {V : Type*} [Finite V] (H : Edges V) (x y u v : Port V)

def mono := ∑ F ∈ H.powerset, contribution F (H \ F) x y u v

/-- The pairing is a signed squarefree coefficient, so in general it need
not itself have a sign. The inequality holds without incidence conditions. -/
theorem mono_lower (hsize : 2*Nat.card V ≤ H.card+6) :
    pairing H ![u,v] ![x,y] ![u,v] ![x,y] ≤ mono H x y u v := by
  have key := four_identity H x y u v
  have hid : (∑ F ∈ H.powerset,
      (positivePart F (H \ F) x y u v - debit F (H \ F) x y u v)) =
      pairing H ![u,v] ![x,y] ![u,v] ![x,y] := by
    simp only [positivePart,debit,sum_sub_distrib,sum_add_distrib]
    unfold pairing at *
    linarith only [key]
  rw [← hid,mono]
  refine sum_le_sum fun F hF => local_lower ?_
  have hs := card_sdiff_add_card_eq_card (mem_powerset.mp hF)
  omega

/-- In the fork case the pairing actually counts common completions. -/
theorem mono_fork (a b c d w : V) (hsize : 2*Nat.card V ≤ H.card+6) :
    0 ≤ mono H (a,b) (c,d) (a,w) (c,w) := by
  apply le_trans _ (mono_lower _ _ _ _ _ hsize)
  exact sum_nonneg fun _ _ => mul_nonneg (fork_sign _ _ _ _ _ _) (fork_sign _ _ _ _ _ _)

theorem fork_square (F : Edges V) (a b c d w : V) :
    vol F ![(a,w),(c,w)] ![(a,b),(c,d)] =
      if Completes F ![(a,w),(c,w)] ∧ Completes F ![(a,b),(c,d)] then 1 else 0 := by
  have hs := vol_square F ![(a,w),(c,w)] ![(a,b),(c,d)]
  have hp := fork_sign F a b c d w
  split at hs <;> rename_i h
  · rw [if_pos h]; nlinarith
  · rw [if_neg h]; exact sq_eq_zero_iff.mp hs

theorem mono_fork_count (a b c d w : V) (hsize : 2*Nat.card V ≤ H.card+6) :
    let ok := fun F : Edges V => Completes F ![(a,w),(c,w)] ∧ Completes F ![(a,b),(c,d)]
    ((H.powerset.filter fun F => ok F ∧ ok (H \ F)).card : ℤ) ≤
      mono H (a,b) (c,d) (a,w) (c,w) := by
  apply le_trans _ (mono_lower _ _ _ _ _ hsize)
  simp only [pairing,fork_square]
  rw [← sum_boole]
  apply sum_le_sum
  intro F _
  split_ifs <;> first | norm_num; done | tauto

end RC.Switch
