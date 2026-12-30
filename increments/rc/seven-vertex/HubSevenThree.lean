import HubSevenMasks
import HubSevenSound
import HubSevenCover

set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

noncomputable section
open Finset
namespace RC.Hub.Seven
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub RC.Hub.Base

theorem mask_K5_3term_nonneg (m : ℕ)
    (hd3 : degInList (3 : Fin 5) (maskFinEdges edgesK5Fin m) ≠ 1 ∧
           degInList (3 : Fin 5) (maskFinEdges edgesK5Fin m) ≠ 2)
    (hd4 : degInList (4 : Fin 5) (maskFinEdges edgesK5Fin m) ≠ 1 ∧
           degInList (4 : Fin 5) (maskFinEdges edgesK5Fin m) ≠ 2)
    (h01 : CE (0 : Fin 5) 1 (listEd (maskFinEdges edgesK5Fin m)))
    (h02 : CE (0 : Fin 5) 2 (listEd (maskFinEdges edgesK5Fin m))) :
    ∀ k, 0 ≤ C_list (0 : Fin 5) 1 0 2 (maskFinEdges edgesK5Fin m) k := by
  have hvalid : ∀ ep ∈ eperms3, ep.length = 10 ∧ ∀ x ∈ ep, x < 10 := by
    intro ep hep
    have hv := List.all_eq_true.mp eperms3_valid ep hep
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hv
    exact hv
  obtain ⟨ep₀, hep₀, hm0_lt, hcanon⟩ := exists_orbit_canon (by decide) eperms3_closed hvalid m
  let m₀ := applyEPerm ep₀ m
  have hvp_ex := List.all_eq_true.mp eperms3_has_vp ep₀ hep₀
  rw [List.any_eq_true] at hvp_ex
  obtain ⟨vp, hvp_mem, hvp_ok⟩ := hvp_ex
  simp only [Bool.and_eq_true] at hvp_ok
  obtain ⟨σ, hσ⟩ := equivOfPermList hvp_ok.1
  have hperm := sym2_perm_applyEPerm edgesK5Fin_nodup hσ (by rw [edgesK5Fin_map]; exact hvp_ok.2) m
  have hvpP := vperms3_props vp hvp_mem
  have hσ0 : σ 0 = 0 := Fin.ext (by rw [hσ 0]; exact hvpP.1)
  have hσ12 : (σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 1 = 2 ∧ σ 2 = 1) := by
    rcases hvpP.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨Fin.ext (by rw [hσ 1]; exact h1), Fin.ext (by rw [hσ 2]; exact h2)⟩
    · right; exact ⟨Fin.ext (by rw [hσ 1]; exact h1), Fin.ext (by rw [hσ 2]; exact h2)⟩
  have hσ34 : (σ 3 = 3 ∧ σ 4 = 4) ∨ (σ 3 = 4 ∧ σ 4 = 3) := by
    rcases hvpP.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨Fin.ext (by rw [hσ 3]; exact h1), Fin.ext (by rw [hσ 4]; exact h2)⟩
    · right; exact ⟨Fin.ext (by rw [hσ 3]; exact h1), Fin.ext (by rw [hσ 4]; exact h2)⟩
  have hD4 : D4Pres (0 : Fin 5) 1 0 2 σ := by
    rcases hσ12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨Or.inl ⟨hσ0, h1⟩, Or.inl ⟨hσ0, h2⟩⟩
    · right; exact ⟨Or.inl ⟨hσ0, h1⟩, Or.inl ⟨hσ0, h2⟩⟩
  have hCeq : ∀ k, C_list (0 : Fin 5) 1 0 2 (maskFinEdges edgesK5Fin m) k =
      C_list (0 : Fin 5) 1 0 2 (maskFinEdges edgesK5Fin m₀) k := by
    intro k
    rw [C_list_eq_of_sym2_perm 0 1 0 2 k hperm]
    exact (C_list_equiv σ _ _ _ _ k _).symm.trans (C_list_D4 hD4 _ k)
  have hEd_eq : listEd (maskFinEdges edgesK5Fin m₀) =
      (listEd (maskFinEdges edgesK5Fin m)).image (Sym2.map σ) := by
    ext e
    simp only [listEd, List.mem_toFinset, Finset.mem_image]
    have hm_iff : e ∈ (maskFinEdges edgesK5Fin m₀).map toSym2 ↔
        e ∈ ((maskFinEdges edgesK5Fin m).map (Prod.map σ σ)).map toSym2 := hperm.mem_iff
    simp only [List.mem_map, toSym2] at hm_iff ⊢
    rw [hm_iff]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨s(p.1, p.2), ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨(σ p.1, σ p.2), ⟨p, hp, rfl⟩, rfl⟩
  have h01' : CE (0 : Fin 5) 1 (listEd (maskFinEdges edgesK5Fin m₀)) := by
    rw [hEd_eq]
    rcases hσ12 with ⟨h1, _⟩ | ⟨h1, h2⟩
    · rw [← hσ0, ← h1]; exact (spanningGraph_equiv σ _ 0 1).mp h01
    · rw [← hσ0, ← h2]; exact (spanningGraph_equiv σ _ 0 2).mp h02
  have h02' : CE (0 : Fin 5) 2 (listEd (maskFinEdges edgesK5Fin m₀)) := by
    rw [hEd_eq]
    rcases hσ12 with ⟨_, h2⟩ | ⟨h1, _⟩
    · rw [← hσ0, ← h2]; exact (spanningGraph_equiv σ _ 0 2).mp h02
    · rw [← hσ0, ← h1]; exact (spanningGraph_equiv σ _ 0 1).mp h01
  have hreach : reachOk3 m₀ = true := by
    simp only [reachOk3, Bool.and_eq_true, ← edgesK5Fin_map]
    exact ⟨reachPair_of_CE (by decide) edgesK5Fin m₀ (x := 0) (y := 1) h01',
           reachPair_of_CE (by decide) edgesK5Fin m₀ (x := 0) (y := 2) h02'⟩
  have hdeg : degOk3 m₀ = true := by
    have hd3' : degInList (3 : Fin 5) (maskFinEdges edgesK5Fin m₀) ≠ 1 ∧
        degInList (3 : Fin 5) (maskFinEdges edgesK5Fin m₀) ≠ 2 := by
      rw [degInList_eq_of_sym2_perm 3 hperm]
      rcases hσ34 with ⟨h3, _⟩ | ⟨_, h4⟩
      · rw [← h3, degInList_equiv]; exact hd3
      · rw [← h4, degInList_equiv]; exact hd4
    have hd4' : degInList (4 : Fin 5) (maskFinEdges edgesK5Fin m₀) ≠ 1 ∧
        degInList (4 : Fin 5) (maskFinEdges edgesK5Fin m₀) ≠ 2 := by
      rw [degInList_eq_of_sym2_perm 4 hperm]
      rcases hσ34 with ⟨_, h4⟩ | ⟨h3, _⟩
      · rw [← h4, degInList_equiv]; exact hd4
      · rw [← h3, degInList_equiv]; exact hd3
    rw [deg_K5_3] at hd3'; rw [deg_K5_4] at hd4'
    simp only [degOk3, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨hd3'.1, hd3'.2⟩, hd4'.1⟩, hd4'.2⟩
  have hm0_mem : m₀ ∈ orbits3 :=
    scanCanon_mem degOk3 reachOk3 eperms3 1024 0 orbits3 scan3_all m₀ (Nat.zero_le _) hm0_lt hdeg hcanon hreach
  have hchk : check3 ((maskFinEdges edgesK5Fin m₀).map fun p => (p.1.val, p.2.val)) = true := by
    rw [maskFinEdges_map, edgesK5Fin_map]
    exact List.all_eq_true.mp all_orbits3_ok m₀ hm0_mem
  have hnl : ∀ p ∈ maskFinEdges edgesK5Fin m₀, p.1 ≠ p.2 :=
    fun p hp => edgesK5Fin_no_loops p ((maskFinEdges_sublist edgesK5Fin m₀).subset hp)
  intro k
  rw [hCeq k]
  exact check3_sound (maskFinEdges edgesK5Fin m₀) (maskFinEdges_length_le edgesK5Fin m₀) hnl hchk k

end RC.Hub.Seven
