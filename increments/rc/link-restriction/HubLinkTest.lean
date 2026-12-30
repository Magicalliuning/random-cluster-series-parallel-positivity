import HubLinkRestriction

/-!
Only large common physical activities on the final two joining edges
can occur at an adverse stationary point. There is no restriction on
the size of the input of the original conjecture.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Symmetric
open RC.Hub RC.Hub.Single RC.Mirror RC.Box
universe u

def Heavy (q s : ℝ) (N : ℕ) : Prop :=
  ∀ (V : Type*) [Fintype V] (H : SimpleGraph V) (a : Quad V) x,
    N ≤ Fintype.card V → Candidate H a q s x →
    2 < RC.Box.activities x (link (a 2)) → 2 < RC.Box.activities x (link (a 3)) →
    0 ≤ allowance (eval H a q x) s

theorem heavy_iff (q : ℝ) (hq : 0 < q) (hq' : q < 1) (s : ℝ) (hs : 0 ≤ s) (N : ℕ) :
    Sign.{u} q ↔ Heavy.{u} q s N := by
  rw [fixed_iff q hq hq' s hs N]
  constructor
  · exact fun h V _ H a x hN hc _ _ => h V H a x hN hc
  intro ht V _ H a x hN hc
  by_contra! hn
  obtain ⟨h₁,h₂⟩ := link_strict hq hq' hs hc hn
  exact hn.not_ge (ht V H a x hN hc h₁ h₂)

theorem original_heavy :
    Target.{u} ↔ ∀ q : ℝ, 0 < q → q < 1 → ∃ s : ℝ, 0 ≤ s ∧ ∃ N, Heavy.{u} q s N := by
  apply original_iff.trans
  refine forall_congr' fun q => forall_congr' fun hq => forall_congr' fun hq' => ?_
  refine exists_congr fun s => ?_
  constructor
  · rintro ⟨hs,N,h⟩
    exact ⟨hs,N,(heavy_iff q hq hq' s hs N).mp ((fixed_iff q hq hq' s hs N).mpr h)⟩
  rintro ⟨hs,N,h⟩
  exact ⟨hs,N,(fixed_iff q hq hq' s hs N).mp ((heavy_iff q hq hq' s hs N).mpr h)⟩

end RC.Symmetric
