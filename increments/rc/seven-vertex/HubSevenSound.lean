import HubSevenDfs3
import HubSevenDfs4

noncomputable section
open Finset
namespace RC.Hub.Seven
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub RC.Hub.Base

/-! ### Part 5: `scanCanon` soundness and orbit-minimum completeness -/

lemma scanCanon_mem (degOk reachOk : ℕ → Bool) (eps : List (List ℕ)) :
    ∀ (count lo : ℕ) (orbs : List ℕ),
    scanCanon degOk reachOk eps lo count orbs = true →
    ∀ m, lo ≤ m → m < lo + count →
      degOk m = true → isCanon eps m = true → reachOk m = true → m ∈ orbs := by
  intro count
  induction count with
  | zero => intro lo orbs _ m h1 h2; omega
  | succ c ih =>
    intro lo orbs hscan m h1 h2 hdeg hcan hreach
    unfold scanCanon at hscan
    dsimp only [scanCanon.go] at hscan
    by_cases hmlo : m = lo
    · subst hmlo
      simp only [hdeg, hcan, hreach, Bool.and_true, ite_true] at hscan
      cases orbs with
      | nil => simp at hscan
      | cons h tl =>
        dsimp only at hscan
        split_ifs at hscan with hhm
        · rw [← beq_iff_eq.mp hhm]; exact List.mem_cons_self
    · have h1' : lo + 1 ≤ m := by omega
      have h2' : m < (lo + 1) + c := by omega
      split_ifs at hscan with hlo
      · cases orbs with
        | nil => simp at hscan
        | cons h tl =>
          dsimp only at hscan
          split_ifs at hscan with hhm
          · exact List.mem_cons_of_mem _ (ih (lo + 1) tl hscan m h1' h2' hdeg hcan hreach)
      · exact ih (lo + 1) orbs hscan m h1' h2' hdeg hcan hreach

end RC.Hub.Seven
