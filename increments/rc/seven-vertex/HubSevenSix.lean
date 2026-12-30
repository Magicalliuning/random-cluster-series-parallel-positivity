import HubSevenIndex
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

theorem mask_K6_4term_nonneg (m : ℕ)
    (hd4 : degInList (4 : Fin 6) (maskFinEdges edgesK6Fin m) ≠ 1 ∧
           degInList (4 : Fin 6) (maskFinEdges edgesK6Fin m) ≠ 2)
    (hd5 : degInList (5 : Fin 6) (maskFinEdges edgesK6Fin m) ≠ 1 ∧
           degInList (5 : Fin 6) (maskFinEdges edgesK6Fin m) ≠ 2)
    (h01 : CE (0 : Fin 6) 1 (listEd (maskFinEdges edgesK6Fin m)))
    (h23 : CE (2 : Fin 6) 3 (listEd (maskFinEdges edgesK6Fin m)))
    (h02 : CE (0 : Fin 6) 2 (listEd (maskFinEdges edgesK6Fin m))) :
    ∀ k, 0 ≤ C_list (0 : Fin 6) 1 2 3 (maskFinEdges edgesK6Fin m) k := by
  have hvalid : ∀ ep ∈ eperms6, ep.length = 15 ∧ ∀ x ∈ ep, x < 15 := by
    intro ep hep
    have hv := List.all_eq_true.mp eperms6_valid ep hep
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hv
    exact hv
  obtain ⟨ep₀, hep₀, hm0_lt, hcanon⟩ := exists_orbit_canon (by decide) eperms6_closed hvalid m
  let m₀ := applyEPerm ep₀ m
  have hvp_ex := List.all_eq_true.mp eperms6_has_vp ep₀ hep₀
  rw [List.any_eq_true] at hvp_ex
  obtain ⟨vp, hvp_mem, hvp_ok⟩ := hvp_ex
  simp only [Bool.and_eq_true] at hvp_ok
  obtain ⟨σ, hσ⟩ := equivOfPermList hvp_ok.1
  have hperm := sym2_perm_applyEPerm edgesK6Fin_nodup hσ (by rw [edgesK6Fin_map]; exact hvp_ok.2) m
  have hvpP := vperms6_props vp hvp_mem
  have hD4 : D4Pres (0 : Fin 6) 1 2 3 σ := by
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
  have hσ45 : (σ 4 = 4 ∧ σ 5 = 5) ∨ (σ 4 = 5 ∧ σ 5 = 4) := by
    rcases hvpP.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨Fin.ext (by rw [hσ 4]; exact h1), Fin.ext (by rw [hσ 5]; exact h2)⟩
    · right; exact ⟨Fin.ext (by rw [hσ 4]; exact h1), Fin.ext (by rw [hσ 5]; exact h2)⟩
  have hCeq : ∀ k, C_list (0 : Fin 6) 1 2 3 (maskFinEdges edgesK6Fin m) k =
      C_list (0 : Fin 6) 1 2 3 (maskFinEdges edgesK6Fin m₀) k := by
    intro k
    rw [C_list_eq_of_sym2_perm 0 1 2 3 k hperm]
    exact (C_list_equiv σ _ _ _ _ k _).symm.trans (C_list_D4 hD4 _ k)
  have hEd_eq : listEd (maskFinEdges edgesK6Fin m₀) =
      (listEd (maskFinEdges edgesK6Fin m)).image (Sym2.map σ) := by
    ext e
    simp only [listEd, List.mem_toFinset, Finset.mem_image]
    have hm_iff : e ∈ (maskFinEdges edgesK6Fin m₀).map toSym2 ↔
        e ∈ ((maskFinEdges edgesK6Fin m).map (Prod.map σ σ)).map toSym2 := hperm.mem_iff
    simp only [List.mem_map, toSym2] at hm_iff ⊢
    rw [hm_iff]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨s(p.1, p.2), ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨(σ p.1, σ p.2), ⟨p, hp, rfl⟩, rfl⟩
  -- All 4 terminals are in one connected component in m, hence also in m₀!
  have hall_m : ∀ i j : Fin 4, CE ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (listEd (maskFinEdges edgesK6Fin m)) := by
    intro i j
    have h0 : ∀ t : Fin 4, CE (0 : Fin 6) ⟨t.val, by omega⟩ (listEd (maskFinEdges edgesK6Fin m)) := by
      intro t; fin_cases t
      · exact SimpleGraph.Reachable.rfl
      · exact h01
      · exact h02
      · exact h02.trans h23
    exact (h0 i).symm.trans (h0 j)
  have hall_m0 : ∀ x y : Fin 6, x.val < 4 → y.val < 4 →
      CE x y (listEd (maskFinEdges edgesK6Fin m₀)) := by
    intro x y hx hy
    have hσ_term : ∀ t : Fin 6, t.val < 4 → (σ.symm t).val < 4 := by
      intro t ht
      by_contra hge
      have h45 : σ.symm t = 4 ∨ σ.symm t = 5 := by omega
      rcases h45 with h4 | h5
      · have : t = σ 4 := by rw [← h4, Equiv.apply_symm_apply]
        rcases hσ45 with ⟨hs, _⟩ | ⟨hs, _⟩ <;> rw [this, hs] at ht <;> simp at ht
      · have : t = σ 5 := by rw [← h5, Equiv.apply_symm_apply]
        rcases hσ45 with ⟨_, hs⟩ | ⟨_, hs⟩ <;> rw [this, hs] at ht <;> simp at ht
    rw [hEd_eq, ← Equiv.apply_symm_apply σ x, ← Equiv.apply_symm_apply σ y]
    exact (spanningGraph_equiv σ _ _ _).mp
      (hall_m ⟨(σ.symm x).val, hσ_term x hx⟩ ⟨(σ.symm y).val, hσ_term y hy⟩)
  have hreach : reachOk6 m₀ = true := by
    simp only [reachOk6, Bool.and_eq_true, ← edgesK6Fin_map]
    exact ⟨⟨reachPair_of_CE (by decide) edgesK6Fin m₀ (x := 0) (y := 1) (hall_m0 0 1 (by decide) (by decide)),
            reachPair_of_CE (by decide) edgesK6Fin m₀ (x := 2) (y := 3) (hall_m0 2 3 (by decide) (by decide))⟩,
           reachPair_of_CE (by decide) edgesK6Fin m₀ (x := 0) (y := 2) (hall_m0 0 2 (by decide) (by decide))⟩
  have hdeg : degOk6 m₀ = true := by
    have hd4' : degInList (4 : Fin 6) (maskFinEdges edgesK6Fin m₀) ≠ 1 ∧
        degInList (4 : Fin 6) (maskFinEdges edgesK6Fin m₀) ≠ 2 := by
      rw [degInList_eq_of_sym2_perm 4 hperm]
      rcases hσ45 with ⟨h4, _⟩ | ⟨_, h5⟩
      · rw [← h4, degInList_equiv]; exact hd4
      · rw [← h5, degInList_equiv]; exact hd5
    have hd5' : degInList (5 : Fin 6) (maskFinEdges edgesK6Fin m₀) ≠ 1 ∧
        degInList (5 : Fin 6) (maskFinEdges edgesK6Fin m₀) ≠ 2 := by
      rw [degInList_eq_of_sym2_perm 5 hperm]
      rcases hσ45 with ⟨_, h5⟩ | ⟨h4, _⟩
      · rw [← h5, degInList_equiv]; exact hd5
      · rw [← h4, degInList_equiv]; exact hd4
    rw [deg_K6_4] at hd4'; rw [deg_K6_5] at hd5'
    simp only [degOk6, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨hd4'.1, hd4'.2⟩, hd5'.1⟩, hd5'.2⟩
  have hm0_mem : m₀ ∈ orbits6 := orbits6_mem_of_scan hm0_lt hdeg hcanon hreach
  let es7 : List (Fin 7 × Fin 7) := (maskFinEdges edgesK6Fin m₀).map (Prod.map Fin.castSucc Fin.castSucc)
  have hchk : check4 (es7.map fun p => (p.1.val, p.2.val)) = true := by
    have hmap7 : es7.map (fun p => (p.1.val, p.2.val)) =
        (maskFinEdges edgesK6Fin m₀).map (fun p => (p.1.val, p.2.val)) := by
      simp [es7, List.map_map, Function.comp_def]
    rw [hmap7, maskFinEdges_map, edgesK6Fin_map]
    exact List.all_eq_true.mp all_orbits6_ok m₀ hm0_mem
  have hnl7 : ∀ p ∈ es7, p.1 ≠ p.2 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    intro heq
    exact edgesK6Fin_no_loops q ((maskFinEdges_sublist edgesK6Fin m₀).subset hq)
      (Fin.castSucc_injective 6 heq)
  intro k
  rw [hCeq k, C_list_fin6_eq_fin7]
  exact check4_sound es7 (by simp only [es7, List.length_map]; exact maskFinEdges_length_le edgesK6Fin m₀)
    hnl7 hchk (k + 2)

end RC.Hub.Seven
