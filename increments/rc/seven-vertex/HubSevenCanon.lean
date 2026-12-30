import HubSevenThree
import HubSevenSix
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

theorem mask_G0_n7_nonneg (m : ℕ)
    (hd4 : 3 ≤ degInList (4 : Fin 7) (maskFinEdges edgesG0Fin m))
    (hd5 : 3 ≤ degInList (5 : Fin 7) (maskFinEdges edgesG0Fin m))
    (hd6 : 3 ≤ degInList (6 : Fin 7) (maskFinEdges edgesG0Fin m))
    (h01 : CE (0 : Fin 7) 1 (listEd (maskFinEdges edgesG0Fin m)))
    (h23 : CE (2 : Fin 7) 3 (listEd (maskFinEdges edgesG0Fin m)))
    (h02 : CE (0 : Fin 7) 2 (listEd (maskFinEdges edgesG0Fin m))) :
    ∀ k, 0 ≤ C_list (0 : Fin 7) 1 2 3 (maskFinEdges edgesG0Fin m) k := by
  have hvalid : ∀ ep ∈ epermsG0, ep.length = 15 ∧ ∀ x ∈ ep, x < 15 := by
    intro ep hep
    have hv := List.all_eq_true.mp epermsG0_valid ep hep
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hv
    exact hv
  obtain ⟨ep₀, hep₀, hm0_lt, hcanon⟩ := exists_orbit_canon (by decide) epermsG0_closed hvalid m
  let m₀ := applyEPerm ep₀ m
  have hvp_ex := List.all_eq_true.mp epermsG0_has_vp ep₀ hep₀
  rw [List.any_eq_true] at hvp_ex
  obtain ⟨vp, hvp_mem, hvp_ok⟩ := hvp_ex
  simp only [Bool.and_eq_true] at hvp_ok
  obtain ⟨σ, hσ⟩ := equivOfPermList hvp_ok.1
  have hperm := sym2_perm_applyEPerm edgesG0Fin_nodup hσ (by rw [edgesG0Fin_map]; exact hvp_ok.2) m
  have hvpP := vpermsG0_props vp hvp_mem
  have hD4 : D4Pres (0 : Fin 7) 1 2 3 σ := by
    rcases hvpP.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      constructor
      · rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
        · left; exact ⟨Fin.ext (by rw [hσ 0]; exact a), Fin.ext (by rw [hσ 1]; exact b)⟩
        · right; exact ⟨Fin.ext (by rw [hσ 0]; exact a), Fin.ext (by rw [hσ 1]; exact b)⟩
      · rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
        · left; exact ⟨Fin.ext (by rw [hσ 2]; exact a), Fin.ext (by rw [hσ 3]; exact b)⟩
        · right; exact ⟨Fin.ext (by rw [hσ 2]; exact a), Fin.ext (by rw [hσ 3]; exact b)⟩
    · right
      constructor
      · rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
        · left; exact ⟨Fin.ext (by rw [hσ 0]; exact a), Fin.ext (by rw [hσ 1]; exact b)⟩
        · right; exact ⟨Fin.ext (by rw [hσ 0]; exact a), Fin.ext (by rw [hσ 1]; exact b)⟩
      · rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
        · left; exact ⟨Fin.ext (by rw [hσ 2]; exact a), Fin.ext (by rw [hσ 3]; exact b)⟩
        · right; exact ⟨Fin.ext (by rw [hσ 2]; exact a), Fin.ext (by rw [hσ 3]; exact b)⟩
  have hσ_unm : ∀ x : Fin 7, 4 ≤ x.val → 4 ≤ (σ x).val := by
    intro x hx
    have hcases : x = 4 ∨ x = 5 ∨ x = 6 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [hσ 4]; change 4 ≤ vp[4]?.getD 0; rcases hvpP.2.1 with h | h | h <;> omega
    · rw [hσ 5]; change 4 ≤ vp[5]?.getD 0; rcases hvpP.2.2.1 with h | h | h <;> omega
    · rw [hσ 6]; change 4 ≤ vp[6]?.getD 0; rcases hvpP.2.2.2 with h | h | h <;> omega
  have hσ_symm_unm : ∀ y : Fin 7, 4 ≤ y.val → 4 ≤ (σ.symm y).val := by
    intro y hy
    by_contra hlt
    have hlt4 : (σ.symm y).val < 4 := by omega
    have hterm : (σ (σ.symm y)).val < 4 := by
      have h03 : (σ.symm y) = 0 ∨ (σ.symm y) = 1 ∨ (σ.symm y) = 2 ∨ (σ.symm y) = 3 := by omega
      rcases h03 with h | h | h | h <;> rw [h] <;>
        rcases hD4 with ⟨⟨ha, hb⟩ | ⟨ha, hb⟩, ⟨hc, hd⟩ | ⟨hc, hd⟩⟩ | ⟨⟨ha, hb⟩ | ⟨ha, hb⟩, ⟨hc, hd⟩ | ⟨hc, hd⟩⟩ <;>
        first | rw [ha]; decide | rw [hb]; decide | rw [hc]; decide | rw [hd]; decide
    rw [Equiv.apply_symm_apply] at hterm
    omega
  have hCeq : ∀ k, C_list (0 : Fin 7) 1 2 3 (maskFinEdges edgesG0Fin m) k =
      C_list (0 : Fin 7) 1 2 3 (maskFinEdges edgesG0Fin m₀) k := by
    intro k
    rw [C_list_eq_of_sym2_perm 0 1 2 3 k hperm]
    exact (C_list_equiv σ _ _ _ _ k _).symm.trans (C_list_D4 hD4 _ k)
  have hEd_eq : listEd (maskFinEdges edgesG0Fin m₀) =
      (listEd (maskFinEdges edgesG0Fin m)).image (Sym2.map σ) := by
    ext e
    simp only [listEd, List.mem_toFinset, Finset.mem_image]
    have hm_iff : e ∈ (maskFinEdges edgesG0Fin m₀).map toSym2 ↔
        e ∈ ((maskFinEdges edgesG0Fin m).map (Prod.map σ σ)).map toSym2 := hperm.mem_iff
    simp only [List.mem_map, toSym2] at hm_iff ⊢
    rw [hm_iff]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨s(p.1, p.2), ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨(σ p.1, σ p.2), ⟨p, hp, rfl⟩, rfl⟩
  have hall_m : ∀ i j : Fin 4, CE ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (listEd (maskFinEdges edgesG0Fin m)) := by
    intro i j
    have h0 : ∀ t : Fin 4, CE (0 : Fin 7) ⟨t.val, by omega⟩ (listEd (maskFinEdges edgesG0Fin m)) := by
      intro t; fin_cases t
      · exact SimpleGraph.Reachable.rfl
      · exact h01
      · exact h02
      · exact h02.trans h23
    exact (h0 i).symm.trans (h0 j)
  have hall_m0 : ∀ x y : Fin 7, x.val < 4 → y.val < 4 →
      CE x y (listEd (maskFinEdges edgesG0Fin m₀)) := by
    intro x y hx hy
    have hσ_term : ∀ t : Fin 7, t.val < 4 → (σ.symm t).val < 4 := by
      intro t ht
      by_contra hge
      have := hσ_unm (σ.symm t) (by omega)
      rw [Equiv.apply_symm_apply] at this
      omega
    rw [hEd_eq, ← Equiv.apply_symm_apply σ x, ← Equiv.apply_symm_apply σ y]
    exact (spanningGraph_equiv σ _ _ _).mp
      (hall_m ⟨(σ.symm x).val, hσ_term x hx⟩ ⟨(σ.symm y).val, hσ_term y hy⟩)
  have hreach : reachOkG0 m₀ = true := by
    simp only [reachOkG0, Bool.and_eq_true, ← edgesG0Fin_map]
    exact ⟨⟨reachPair_of_CE (by decide) edgesG0Fin m₀ (x := 0) (y := 1) (hall_m0 0 1 (by decide) (by decide)),
            reachPair_of_CE (by decide) edgesG0Fin m₀ (x := 2) (y := 3) (hall_m0 2 3 (by decide) (by decide))⟩,
           reachPair_of_CE (by decide) edgesG0Fin m₀ (x := 0) (y := 2) (hall_m0 0 2 (by decide) (by decide))⟩
  have hdeg_ge3 : ∀ v : Fin 7, 4 ≤ v.val → 3 ≤ degInList v (maskFinEdges edgesG0Fin m₀) := by
    intro v hv
    rw [degInList_eq_of_sym2_perm v hperm, ← Equiv.apply_symm_apply σ v, degInList_equiv]
    have hsv := hσ_symm_unm v hv
    have hcases : σ.symm v = 4 ∨ σ.symm v = 5 ∨ σ.symm v = 6 := by omega
    rcases hcases with h | h | h <;> rw [h]
    · exact hd4
    · exact hd5
    · exact hd6
  have hdeg : degOkG0 m₀ = true := by
    have h4 := hdeg_ge3 4 (by decide)
    have h5 := hdeg_ge3 5 (by decide)
    have h6 := hdeg_ge3 6 (by decide)
    rw [deg_G0_4] at h4; rw [deg_G0_5] at h5; rw [deg_G0_6] at h6
    simp only [degOkG0, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h4, h5⟩, h6⟩
  have hm0_mem : m₀ ∈ orbitsG0 := orbitsG0_mem_of_scan hm0_lt hdeg hcanon hreach
  have hchk : check4 ((maskFinEdges edgesG0Fin m₀).map fun p => (p.1.val, p.2.val)) = true := by
    rw [maskFinEdges_map, edgesG0Fin_map]
    exact List.all_eq_true.mp all_orbitsG0_ok m₀ hm0_mem
  have hnl : ∀ p ∈ maskFinEdges edgesG0Fin m₀, p.1 ≠ p.2 :=
    fun p hp => edgesG0Fin_no_loops p ((maskFinEdges_sublist edgesG0Fin m₀).subset hp)
  intro k
  rw [hCeq k]
  exact check4_sound (maskFinEdges edgesG0Fin m₀) (maskFinEdges_length_le edgesG0Fin m₀) hnl hchk k

end RC.Hub.Seven
