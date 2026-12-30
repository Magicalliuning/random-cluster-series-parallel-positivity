import HubSevenCanon
import HubSevenReduce

noncomputable section
open Finset
namespace RC.Hub.Seven
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub RC.Hub.Base

theorem C_list_allowed_nonneg :
    ∀ M : ℕ, ∀ (n : ℕ) (a b c d : Fin n) (es : List (Fin n × Fin n)),
      n + es.length = M → Allowed n a b c d es → ∀ k, 0 ≤ C_list a b c d es k := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro n a b c d es hM hall k
    -- Step 1: Terminal degeneracies
    by_cases hab : a = b
    · subst hab; unfold C_list; rw [C_acc_eq_ab]
    by_cases hcd : c = d
    · subst hcd; unfold C_list; rw [C_acc_eq_cd]
    by_cases hsame1 : a = c ∧ b = d
    · rcases hsame1 with ⟨rfl, rfl⟩; exact C_acc_same_pair_nonneg a b k es ∅ ∅
    by_cases hsame2 : a = d ∧ b = c
    · rcases hsame2 with ⟨rfl, rfl⟩
      unfold C_list; rw [C_acc_swap_cd]; exact C_acc_same_pair_nonneg a b k es ∅ ∅
    -- Step 2: Self-loop reduction
    by_cases hloop : ∃ e ∈ es, e.1 = e.2
    · obtain ⟨e, he_mem, heq⟩ := hloop
      obtain ⟨rest, hperm⟩ := peel_member he_mem
      have hlen : rest.length < es.length := by
        have := hperm.length_eq; simp at this; omega
      have hC : C_list a b c d es k = 2 * C_list a b c d rest k := by
        unfold C_list
        rw [C_acc_perm a b c d k hperm.symm]
        rcases e with ⟨u, v⟩; dsimp only at heq; subst heq
        exact C_list_loop a b c d u rest k
      rw [hC]
      have hall_rest : Allowed n a b c d rest := by
        rcases hall with h5 | ⟨h6, hp4, hntp⟩ | ⟨h7, hp4, hs, hnte⟩
        · exact Or.inl h5
        · refine Or.inr (Or.inl ⟨h6, hp4, ?_⟩)
          have hsub : (rest.map toSym2).Sublist ((e :: rest).map toSym2) :=
            List.Sublist.cons _ (List.Sublist.refl _)
          have hnt' := NoTermPar_of_sublist_perm hntp (Or.inr (hperm.symm.map toSym2))
          exact NoTermPar_of_sublist_perm hnt' (Or.inl hsub)
        · exact absurd heq (hs.1 e he_mem)
      have hih := ih (n + rest.length) (by omega) n a b c d rest rfl hall_rest k
      linarith
    push Not at hloop
    -- Step 3: Parallel edge reduction
    by_cases hpar : ¬ (es.map toSym2).Nodup
    · -- Extract two copies of some unordered pair `s(u, v)`
      have hex2 : ∀ l : List (Fin n × Fin n), ¬ (l.map toSym2).Nodup →
          ∃ u v rest, (l.map toSym2).Perm (((u, v) :: (u, v) :: rest).map toSym2) ∧
            rest.length + 2 = l.length := by
        intro l
        induction l with
        | nil => intro h0; exact absurd List.nodup_nil h0
        | cons e tl ihl =>
          intro hnd
          rw [List.map_cons, List.nodup_cons] at hnd
          by_cases hm : toSym2 e ∈ tl.map toSym2
          · obtain ⟨e', he'_mem, he'_eq⟩ := List.mem_map.mp hm
            obtain ⟨rest, hptl⟩ := peel_member he'_mem
            refine ⟨e.1, e.2, rest, ?_, ?_⟩
            · have hp1 : (tl.map toSym2).Perm ((e' :: rest).map toSym2) := hptl.symm.map toSym2
              rw [List.map_cons, he'_eq] at hp1
              simpa [List.map_cons] using hp1.cons (toSym2 e)
            · have := hptl.length_eq; simp at this ⊢; omega
          · have hnd_tl : ¬ (tl.map toSym2).Nodup := fun h => hnd ⟨hm, h⟩
            obtain ⟨u, v, rest, hptl, hlen⟩ := ihl hnd_tl
            refine ⟨u, v, e :: rest, ?_, by simp [hlen]⟩
            have hp1 := hptl.cons (toSym2 e)
            simp only [List.map_cons] at hp1 ⊢
            exact hp1.trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))
      obtain ⟨u, v, rest, hperm_sym, hlen2⟩ := hex2 es hpar
      have huv : u ≠ v := by
        have hm : s(u, v) ∈ es.map toSym2 := hperm_sym.symm.subset List.mem_cons_self
        obtain ⟨e, he_mem, he_eq⟩ := List.mem_map.mp hm
        rcases Sym2.eq_iff.mp he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hloop _ he_mem
        · exact (hloop _ he_mem).symm
      -- `n ≥ 2` since `u ≠ v`
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := u.isLt; omega⟩
      obtain ⟨p, hp_surj, hp_ker⟩ := exists_merge_map huv
      rw [C_list_eq_of_sym2_perm a b c d k hperm_sym,
          C_list_parallel huv p hp_surj hp_ker a b c d rest k]
      -- Term 1: `((u, v) :: rest)` has length `es.length - 1`
      have hall1 : Allowed (n' + 1) a b c d ((u, v) :: rest) := by
        rcases hall with h5 | ⟨h6, hp4, hntp⟩ | ⟨h7, hp4, hs, _⟩
        · exact Or.inl h5
        · refine Or.inr (Or.inl ⟨h6, hp4, ?_⟩)
          have hnt' := NoTermPar_of_sublist_perm hntp (Or.inr hperm_sym)
          exact NoTermPar_of_sublist_perm hnt' (Or.inl (List.Sublist.cons _ (List.Sublist.refl _)))
        · exact absurd hs.2 hpar
      -- Term 2: contracted graph has `n'` vertices; since `n = 7` was excluded by `ListSimple`, `n' ≤ 5`!
      have hall2 : Allowed n' (p a) (p b) (p c) (p d) (rest.map (Prod.map p p)) := by
        rcases hall with h5 | ⟨h6, _, _⟩ | ⟨_, _, hs, _⟩
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact absurd hs.2 hpar
      have h1 := ih ((n' + 1) + ((u, v) :: rest).length) (by simp; omega)
        (n' + 1) a b c d ((u, v) :: rest) rfl hall1 k
      have h2 := ih (n' + (rest.map (Prod.map p p)).length) (by simp; omega)
        n' (p a) (p b) (p c) (p d) (rest.map (Prod.map p p)) rfl hall2 k
      linarith
    push Not at hpar
    -- Now `es` is SIMPLE (`ListSimple es`)!
    -- Step 4: Disconnected terminals -> 0
    by_cases hcab : ¬ CE a b (listEd es)
    · unfold C_list
      rw [C_acc_disconnected_ab a b c d k es ∅ ∅ (by simpa using hcab)]
    push Not at hcab
    by_cases hccd : ¬ CE c d (listEd es)
    · unfold C_list
      rw [C_acc_disconnected_cd a b c d k es ∅ ∅ (by simpa using hccd)]
    push Not at hccd
    by_cases hcac : ¬ CE a c (listEd es)
    · rw [C_list_disconnected_ac a b c d k es hcac]
    push Not at hcac
    -- Step 5: Unmarked vertex with `deg = 0` (when `n = 7`) or `deg ∈ {1, 2}` (any `n`)
    by_cases hlow : ∃ v : Fin n, ¬ IsTerm a b c d v ∧
        (degInList v es = 1 ∨ degInList v es = 2 ∨ (n = 7 ∧ degInList v es = 0))
    · obtain ⟨v, hv_unm, hdegv⟩ := hlow
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := v.isLt; omega⟩
      let sw : Fin (n' + 1) ≃ Fin (n' + 1) := Equiv.swap v (Fin.last n')
      let es_sw := es.map (Prod.map sw sw)
      have hC_sw : C_list a b c d es k = C_list (sw a) (sw b) (sw c) (sw d) es_sw k :=
        (C_list_equiv sw a b c d k es).symm
      have hsw_last : sw v = Fin.last n' := Equiv.swap_apply_left _ _
      have hnl_sw : ∀ e ∈ es_sw, e.1 ≠ e.2 := by
        intro e he; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
        exact fun h => hloop q hq (sw.injective h)
      have hdeg_sw : degInList (Fin.last n') es_sw = degInList v es := by
        rw [← hsw_last]; exact degInList_equiv sw v es
      have ha_ne : sw a ≠ Fin.last n' := fun h => hv_unm (Or.inl (sw.injective (h.trans hsw_last.symm)).symm)
      have hb_ne : sw b ≠ Fin.last n' := fun h => hv_unm (Or.inr (Or.inl (sw.injective (h.trans hsw_last.symm)).symm))
      have hc_ne : sw c ≠ Fin.last n' := fun h => hv_unm (Or.inr (Or.inr (Or.inl (sw.injective (h.trans hsw_last.symm)).symm)))
      have hd_ne : sw d ≠ Fin.last n' := fun h => hv_unm (Or.inr (Or.inr (Or.inr (sw.injective (h.trans hsw_last.symm)).symm)))
      let a' : Fin n' := ⟨(sw a).val, by have := (sw a).isLt; by_contra hc; exact ha_ne (Fin.ext (by simp [Fin.val_last]; omega))⟩
      let b' : Fin n' := ⟨(sw b).val, by have := (sw b).isLt; by_contra hc; exact hb_ne (Fin.ext (by simp [Fin.val_last]; omega))⟩
      let c' : Fin n' := ⟨(sw c).val, by have := (sw c).isLt; by_contra hc; exact hc_ne (Fin.ext (by simp [Fin.val_last]; omega))⟩
      let d' : Fin n' := ⟨(sw d).val, by have := (sw d).isLt; by_contra hc; exact hd_ne (Fin.ext (by simp [Fin.val_last]; omega))⟩
      have ha_cs : a'.castSucc = sw a := rfl
      have hb_cs : b'.castSucc = sw b := rfl
      have hc_cs : c'.castSucc = sw c := rfl
      have hd_cs : d'.castSucc = sw d := rfl
      obtain ⟨nbrs, rest, hnbr_len, hnbr_ne, hrest_ne, hperm_sw⟩ := split_incident (Fin.last n') es_sw hnl_sw
      obtain ⟨rest', hrest'_len, hrest'_eq⟩ := lift_edges_not_incident rest hrest_ne
      have hrest_lt : rest'.length + nbrs.length = es.length := by
        have hp_len := hperm_sw.length_eq
        simp only [List.length_map, List.length_append, es_sw] at hp_len
        omega
      -- Helper: if `n' = 6` (so `n = 7`), `rest'` has `NoTermEdges` and `a', b', c', d'` are `Pairwise4`!
      have h6_base : n' = 6 → Pairwise4 a' b' c' d' ∧ NoTermEdges a' b' c' d' rest' := by
        intro hn6
        rcases hall with h5 | ⟨h6, _, _⟩ | ⟨_, hp4, _, hnte⟩
        · omega
        · omega
        · have hp4' : Pairwise4 a' b' c' d' := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
              have hcs := congrArg Fin.castSucc h <;> simp only [ha_cs, hb_cs, hc_cs, hd_cs] at hcs
            · exact hp4.1 (sw.injective hcs)
            · exact hp4.2.1 (sw.injective hcs)
            · exact hp4.2.2.1 (sw.injective hcs)
            · exact hp4.2.2.2.1 (sw.injective hcs)
            · exact hp4.2.2.2.2.1 (sw.injective hcs)
            · exact hp4.2.2.2.2.2 (sw.injective hcs)
          have hnte' : NoTermEdges a' b' c' d' rest' := by
            intro e he ⟨h1, h2⟩
            have he_rest : (e.1.castSucc, e.2.castSucc) ∈ rest := by
              rw [hrest'_eq]; exact List.mem_map.mpr ⟨e, he, rfl⟩
            have hmem_sym : s(e.1.castSucc, e.2.castSucc) ∈ es_sw.map toSym2 :=
              hperm_sw.symm.subset (List.mem_map.mpr ⟨_, List.mem_append_right _ he_rest, rfl⟩)
            obtain ⟨q, hq_sw, hq_eq⟩ := List.mem_map.mp hmem_sym
            obtain ⟨r, hr_es, rfl⟩ := List.mem_map.mp hq_sw
            have hterm_map : ∀ x : Fin n', IsTerm a' b' c' d' x → IsTerm a b c d (sw.symm x.castSucc) := by
              intro x hx
              rcases hx with rfl | rfl | rfl | rfl
              · left; rw [ha_cs, Equiv.symm_apply_apply]
              · right; left; rw [hb_cs, Equiv.symm_apply_apply]
              · right; right; left; rw [hc_cs, Equiv.symm_apply_apply]
              · right; right; right; rw [hd_cs, Equiv.symm_apply_apply]
            have ht1 := hterm_map e.1 h1
            have ht2 := hterm_map e.2 h2
            rcases Sym2.eq_iff.mp hq_eq with ⟨h1q, h2q⟩ | ⟨h1q, h2q⟩
            · have hr1 : r.1 = sw.symm e.1.castSucc := by rw [← h1q]; exact (sw.symm_apply_apply r.1).symm
              have hr2 : r.2 = sw.symm e.2.castSucc := by rw [← h2q]; exact (sw.symm_apply_apply r.2).symm
              exact hnte r hr_es ⟨hr1 ▸ ht1, hr2 ▸ ht2⟩
            · have hr1 : r.1 = sw.symm e.2.castSucc := by rw [← h1q]; exact (sw.symm_apply_apply r.1).symm
              have hr2 : r.2 = sw.symm e.1.castSucc := by rw [← h2q]; exact (sw.symm_apply_apply r.2).symm
              exact hnte r hr_es ⟨hr1 ▸ ht2, hr2 ▸ ht1⟩
          exact ⟨hp4', hnte'⟩
      have hall_rest' : Allowed n' a' b' c' d' rest' := by
        rcases hall with h5 | ⟨h6, _, _⟩ | ⟨h7, _, _, _⟩
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · obtain ⟨hp4', hnte'⟩ := h6_base (by omega)
          refine Or.inr (Or.inl ⟨by omega, hp4', fun i j hi _ _ _ ht1 ht2 => ?_⟩)
          exact absurd ⟨ht1, ht2⟩ (hnte' _ (List.getElem_mem hi))
      rw [hC_sw, C_list_eq_of_sym2_perm _ _ _ _ k hperm_sw, ← ha_cs, ← hb_cs, ← hc_cs, ← hd_cs, hrest'_eq]
      rcases hdegv with hd1 | hd2 | ⟨hn7, hd0⟩
      · -- Case deg = 1
        have hlen1 : nbrs.length = 1 := by omega
        obtain ⟨u0, rfl⟩ : ∃ u0, nbrs = [u0] := by
          cases nbrs with | nil => simp at hlen1 | cons u0 tl => cases tl with | nil => exact ⟨u0, rfl⟩ | cons _ _ => simp at hlen1
        have hu0_ne : u0 ≠ Fin.last n' := hnbr_ne u0 List.mem_cons_self
        let u' : Fin n' := ⟨u0.val, by have := u0.isLt; by_contra hc; exact hu0_ne (Fin.ext (by simp [Fin.val_last]; omega))⟩
        have hu_cs : u'.castSucc = u0 := rfl
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, ← hu_cs]
        rw [C_list_deg1]
        split_ifs
        · have hih := ih (n' + rest'.length) (by omega) n' a' b' c' d' rest' rfl hall_rest' (k - 1)
          linarith
        · rfl
      · -- Case deg = 2
        have hlen2' : nbrs.length = 2 := by omega
        obtain ⟨u0, w0, rfl⟩ : ∃ u0 w0, nbrs = [u0, w0] := by
          cases nbrs with
          | nil => simp at hlen2'
          | cons u0 tl =>
            cases tl with
            | nil => simp at hlen2'
            | cons w0 tl2 =>
              cases tl2 with
              | nil => exact ⟨u0, w0, rfl⟩
              | cons _ _ => simp at hlen2'
        have hu0_ne : u0 ≠ Fin.last n' := hnbr_ne u0 List.mem_cons_self
        have hw0_ne : w0 ≠ Fin.last n' := hnbr_ne w0 (List.mem_cons_of_mem _ List.mem_cons_self)
        let u' : Fin n' := ⟨u0.val, by have := u0.isLt; by_contra hc; exact hu0_ne (Fin.ext (by simp [Fin.val_last]; omega))⟩
        let w' : Fin n' := ⟨w0.val, by have := w0.isLt; by_contra hc; exact hw0_ne (Fin.ext (by simp [Fin.val_last]; omega))⟩
        have hu_cs : u'.castSucc = u0 := rfl
        have hw_cs : w'.castSucc = w0 := rfl
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, ← hu_cs, ← hw_cs]
        rw [C_list_deg2]
        have hall_uw : Allowed n' a' b' c' d' ((u', w') :: rest') := by
          rcases hall with h5 | ⟨h6, _, _⟩ | ⟨h7, _, _, _⟩
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
          · obtain ⟨hp4', hnte'⟩ := h6_base (by omega)
            refine Or.inr (Or.inl ⟨by omega, hp4', ?_⟩)
            intro i j hi hj hne heq ht1 ht2
            -- At most one edge (`index 0`) can be terminal-terminal since `rest'` has `NoTermEdges`!
            cases i with
            | zero =>
              cases j with
              | zero => exact absurd rfl hne
              | succ j' =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq ht1 ht2
                have hrest_j := List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
                rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact absurd ⟨h1 ▸ ht1, h2 ▸ ht2⟩ (hnte' _ hrest_j)
                · exact absurd ⟨h2 ▸ ht2, h1 ▸ ht1⟩ (hnte' _ hrest_j)
            | succ i' =>
              simp only [List.getElem_cons_succ] at ht1 ht2
              exact absurd ⟨ht1, ht2⟩ (hnte' _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hi)))
        have h1 : 0 ≤ (if 1 ≤ k then C_list a' b' c' d' ((u', w') :: rest') (k - 1) else 0) := by
          split_ifs
          · exact ih (n' + ((u', w') :: rest').length) (by simp; omega)
              n' a' b' c' d' ((u', w') :: rest') rfl hall_uw (k - 1)
          · rfl
        have h2 := ih (n' + rest'.length) (by simp at hrest_lt; omega)
          n' a' b' c' d' rest' rfl hall_rest' k
        linarith
      · -- Case n = 7, deg = 0
        have hlen0 : nbrs.length = 0 := by omega
        have hnbr_nil : nbrs = [] := List.eq_nil_of_length_eq_zero hlen0
        subst hnbr_nil
        simp only [List.map_nil, List.nil_append]
        rw [C_list_deg0]
        split_ifs
        · exact ih (n' + rest'.length) (by simp at hrest_lt; omega)
            n' a' b' c' d' rest' rfl hall_rest' (k - 2)
        · rfl
    push Not at hlow
    -- Step 6: Base case — simple, connected, reduced! Split into 3-terminal vs 4-terminal (n ≤ 6 vs n = 7)!
    by_cases hp4 : Pairwise4 a b c d
    · -- 4 distinct terminals
      rcases hall with h5 | ⟨h6, _, _⟩ | ⟨h7, _, _, hnte⟩
      · -- Subcase 6a: `n ≤ 5` (embeds into `Fin 6`)
        obtain ⟨f, hfa, hfb, hfc, hfd⟩ := exists_emb4 (m := 6) (by omega) (by decide) hp4
        change f a = (0 : Fin 6) at hfa
        change f b = (1 : Fin 6) at hfb
        change f c = (2 : Fin 6) at hfc
        change f d = (3 : Fin 6) at hfd
        let es6 := es.map (Prod.map f f)
        have hnd6 : (es6.map toSym2).Nodup := by
          have : es6.map toSym2 = (es.map toSym2).map (Sym2.map f) := by
            simp [es6, List.map_map, Function.comp_def, toSym2]
          rw [this]; exact hpar.map (Sym2.map.injective f.injective)
        have hcov6 : ∀ p ∈ es6, ∃ q ∈ edgesK6Fin, s(q.1, q.2) = s(p.1, p.2) := by
          intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          exact edgesK6Fin_cover (f q.1) (f q.2) (fun h => hloop q hq (f.injective h))
        let m := edgesToMask edgesK6Fin (listEd es6)
        have hpsym := sym2_perm_maskFinEdges_of_simple edgesK6Fin_nodup hnd6 hcov6
        have hEd_eq : listEd (maskFinEdges edgesK6Fin m) = listEd es6 :=
          listEd_maskFinEdges_edgesToMask (fun e he => by
            simp only [listEd, List.mem_toFinset, List.mem_map] at he
            obtain ⟨p, hp, rfl⟩ := he; exact hcov6 p hp)
        have hdeg_unm : ∀ y : Fin 6, y = 4 ∨ y = 5 →
            degInList y (maskFinEdges edgesK6Fin m) ≠ 1 ∧ degInList y (maskFinEdges edgesK6Fin m) ≠ 2 := by
          intro y hy
          rw [← degInList_eq_of_sym2_perm y hpsym, degInList_map_emb]
          split_ifs with hex
          · have hx := Classical.choose_spec hex
            have hunm : ¬ IsTerm a b c d (Classical.choose hex) := by
              rintro (h | h | h | h) <;> rw [h] at hx
              · rw [hfa] at hx; rcases hy with rfl | rfl <;> exact absurd hx (by decide)
              · rw [hfb] at hx; rcases hy with rfl | rfl <;> exact absurd hx (by decide)
              · rw [hfc] at hx; rcases hy with rfl | rfl <;> exact absurd hx (by decide)
              · rw [hfd] at hx; rcases hy with rfl | rfl <;> exact absurd hx (by decide)
            have hl := hlow _ hunm
            exact ⟨hl.1, hl.2.1⟩
          · exact ⟨by decide, by decide⟩
        have h01 : CE (0 : Fin 6) 1 (listEd (maskFinEdges edgesK6Fin m)) := by
          rw [hEd_eq, ← hfa, ← hfb]; exact CE_map_emb f es a b hcab
        have h23 : CE (2 : Fin 6) 3 (listEd (maskFinEdges edgesK6Fin m)) := by
          rw [hEd_eq, ← hfc, ← hfd]; exact CE_map_emb f es c d hccd
        have h02 : CE (0 : Fin 6) 2 (listEd (maskFinEdges edgesK6Fin m)) := by
          rw [hEd_eq, ← hfa, ← hfc]; exact CE_map_emb f es a c hcac
        rw [← C_list_emb_pad f a b c d es k, hfa, hfb, hfc, hfd,
            C_list_eq_of_sym2_perm 0 1 2 3 _ hpsym]
        exact mask_K6_4term_nonneg m (hdeg_unm 4 (Or.inl rfl)) (hdeg_unm 5 (Or.inr rfl)) h01 h23 h02 _
      · -- Subcase 6b: `n = 6` (embeds into `Fin 6`)
        subst h6
        obtain ⟨f, hfa, hfb, hfc, hfd⟩ := exists_emb4 (m := 6) le_rfl (by decide) hp4
        change f a = (0 : Fin 6) at hfa
        change f b = (1 : Fin 6) at hfb
        change f c = (2 : Fin 6) at hfc
        change f d = (3 : Fin 6) at hfd
        let es6 := es.map (Prod.map f f)
        have hnd6 : (es6.map toSym2).Nodup := by
          have : es6.map toSym2 = (es.map toSym2).map (Sym2.map f) := by
            simp [es6, List.map_map, Function.comp_def, toSym2]
          rw [this]; exact hpar.map (Sym2.map.injective f.injective)
        have hcov6 : ∀ p ∈ es6, ∃ q ∈ edgesK6Fin, s(q.1, q.2) = s(p.1, p.2) := by
          intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          exact edgesK6Fin_cover (f q.1) (f q.2) (fun h => hloop q hq (f.injective h))
        let m := edgesToMask edgesK6Fin (listEd es6)
        have hpsym := sym2_perm_maskFinEdges_of_simple edgesK6Fin_nodup hnd6 hcov6
        have hEd_eq : listEd (maskFinEdges edgesK6Fin m) = listEd es6 :=
          listEd_maskFinEdges_edgesToMask (fun e he => by
            simp only [listEd, List.mem_toFinset, List.mem_map] at he
            obtain ⟨p, hp, rfl⟩ := he; exact hcov6 p hp)
        have hdeg_unm : ∀ y : Fin 6, y = 4 ∨ y = 5 →
            degInList y (maskFinEdges edgesK6Fin m) ≠ 1 ∧ degInList y (maskFinEdges edgesK6Fin m) ≠ 2 := by
          intro y hy
          rw [← degInList_eq_of_sym2_perm y hpsym, degInList_map_emb]
          split_ifs with hex
          · have hx := Classical.choose_spec hex
            have hunm : ¬ IsTerm a b c d (Classical.choose hex) := by
              rintro (h | h | h | h) <;> rw [h] at hx
              · rw [hfa] at hx; rcases hy with rfl | rfl <;> exact absurd hx (by decide)
              · rw [hfb] at hx; rcases hy with rfl | rfl <;> exact absurd hx (by decide)
              · rw [hfc] at hx; rcases hy with rfl | rfl <;> exact absurd hx (by decide)
              · rw [hfd] at hx; rcases hy with rfl | rfl <;> exact absurd hx (by decide)
            have hl := hlow _ hunm
            exact ⟨hl.1, hl.2.1⟩
          · exact ⟨by decide, by decide⟩
        have h01 : CE (0 : Fin 6) 1 (listEd (maskFinEdges edgesK6Fin m)) := by
          rw [hEd_eq, ← hfa, ← hfb]; exact CE_map_emb f es a b hcab
        have h23 : CE (2 : Fin 6) 3 (listEd (maskFinEdges edgesK6Fin m)) := by
          rw [hEd_eq, ← hfc, ← hfd]; exact CE_map_emb f es c d hccd
        have h02 : CE (0 : Fin 6) 2 (listEd (maskFinEdges edgesK6Fin m)) := by
          rw [hEd_eq, ← hfa, ← hfc]; exact CE_map_emb f es a c hcac
        rw [← C_list_emb_pad f a b c d es k, hfa, hfb, hfc, hfd,
            C_list_eq_of_sym2_perm 0 1 2 3 _ hpsym]
        exact mask_K6_4term_nonneg m (hdeg_unm 4 (Or.inl rfl)) (hdeg_unm 5 (Or.inr rfl)) h01 h23 h02 _
      · -- Subcase 6c: `n = 7` with `NoTermEdges` (embeds into `G_0`)
        subst h7
        obtain ⟨f, hfa, hfb, hfc, hfd⟩ := exists_emb4 (m := 7) le_rfl (by decide) hp4
        change f a = (0 : Fin 7) at hfa
        change f b = (1 : Fin 7) at hfb
        change f c = (2 : Fin 7) at hfc
        change f d = (3 : Fin 7) at hfd
        have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp f.injective
        let es7 := es.map (Prod.map f f)
        have hnd7 : (es7.map toSym2).Nodup := by
          have : es7.map toSym2 = (es.map toSym2).map (Sym2.map f) := by
            simp [es7, List.map_map, Function.comp_def, toSym2]
          rw [this]; exact hpar.map (Sym2.map.injective f.injective)
        have hf_lt4 : ∀ x : Fin 7, (f x).val < 4 → IsTerm a b c d x := by
          intro x hx
          have hcases : f x = 0 ∨ f x = 1 ∨ f x = 2 ∨ f x = 3 := by omega
          rcases hcases with h | h | h | h
          · left; exact f.injective (h.trans hfa.symm)
          · right; left; exact f.injective (h.trans hfb.symm)
          · right; right; left; exact f.injective (h.trans hfc.symm)
          · right; right; right; exact f.injective (h.trans hfd.symm)
        have hcov7 : ∀ p ∈ es7, ∃ q ∈ edgesG0Fin, s(q.1, q.2) = s(p.1, p.2) := by
          intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          refine edgesG0Fin_cover (f q.1) (f q.2) (fun h => hloop q hq (f.injective h)) ?_
          rintro ⟨h1, h2⟩
          exact hnte q hq ⟨hf_lt4 q.1 h1, hf_lt4 q.2 h2⟩
        let m := edgesToMask edgesG0Fin (listEd es7)
        have hpsym := sym2_perm_maskFinEdges_of_simple edgesG0Fin_nodup hnd7 hcov7
        have hEd_eq : listEd (maskFinEdges edgesG0Fin m) = listEd es7 :=
          listEd_maskFinEdges_edgesToMask (fun e he => by
            simp only [listEd, List.mem_toFinset, List.mem_map] at he
            obtain ⟨p, hp, rfl⟩ := he; exact hcov7 p hp)
        have hdeg_ge3 : ∀ y : Fin 7, 4 ≤ y.val → 3 ≤ degInList y (maskFinEdges edgesG0Fin m) := by
          intro y hy
          rw [← degInList_eq_of_sym2_perm y hpsym, degInList_map_emb]
          have hex : ∃ x : Fin 7, f x = y := hf_surj y
          rw [dif_pos hex]
          have hx := Classical.choose_spec hex
          have hunm : ¬ IsTerm a b c d (Classical.choose hex) := by
            rintro (h | h | h | h) <;> rw [h] at hx
            · rw [hfa] at hx; rw [← hx] at hy; simp at hy
            · rw [hfb] at hx; rw [← hx] at hy; simp at hy
            · rw [hfc] at hx; rw [← hx] at hy; simp at hy
            · rw [hfd] at hx; rw [← hx] at hy; simp at hy
          have hl := hlow _ hunm
          have h0 := hl.2.2 rfl
          omega
        have h01 : CE (0 : Fin 7) 1 (listEd (maskFinEdges edgesG0Fin m)) := by
          rw [hEd_eq, ← hfa, ← hfb]; exact CE_map_emb f es a b hcab
        have h23 : CE (2 : Fin 7) 3 (listEd (maskFinEdges edgesG0Fin m)) := by
          rw [hEd_eq, ← hfc, ← hfd]; exact CE_map_emb f es c d hccd
        have h02 : CE (0 : Fin 7) 2 (listEd (maskFinEdges edgesG0Fin m)) := by
          rw [hEd_eq, ← hfa, ← hfc]; exact CE_map_emb f es a c hcac
        rw [← C_list_emb_pad f a b c d es k, hfa, hfb, hfc, hfd,
            C_list_eq_of_sym2_perm 0 1 2 3 _ hpsym]
        exact mask_G0_n7_nonneg m (hdeg_ge3 4 (by decide)) (hdeg_ge3 5 (by decide))
          (hdeg_ge3 6 (by decide)) h01 h23 h02 _
    · -- 3 distinct terminals (`¬ Pairwise4 a b c d`), so `n ≤ 5`!
      have hn5 : n ≤ 5 := by
        rcases hall with h5 | ⟨_, hp, _⟩ | ⟨_, hp, _, _⟩
        · exact h5
        · exact absurd hp hp4
        · exact absurd hp hp4
      -- Reduce any of the 4 overlap patterns (`a=c`, `a=d`, `b=c`, `b=d`) to `(x, y, x, z)` with `x, y, z` distinct!
      have h3core : ∀ (x y z : Fin n), x ≠ y → x ≠ z → y ≠ z →
          CE x y (listEd es) → CE x z (listEd es) →
          (∀ v : Fin n, v ≠ x → v ≠ y → v ≠ z → degInList v es ≠ 1 ∧ degInList v es ≠ 2) →
          0 ≤ C_list x y x z es k := by
        intro x y z hxy hxz hyz hcxy hcxz hdeg3
        obtain ⟨f, hfx, hfy, hfz⟩ := exists_emb3 (m := 5) hn5 (by decide) hxy hxz hyz
        change f x = (0 : Fin 5) at hfx
        change f y = (1 : Fin 5) at hfy
        change f z = (2 : Fin 5) at hfz
        let es5 := es.map (Prod.map f f)
        have hnd5 : (es5.map toSym2).Nodup := by
          have : es5.map toSym2 = (es.map toSym2).map (Sym2.map f) := by
            simp [es5, List.map_map, Function.comp_def, toSym2]
          rw [this]; exact hpar.map (Sym2.map.injective f.injective)
        have hcov5 : ∀ p ∈ es5, ∃ q ∈ edgesK5Fin, s(q.1, q.2) = s(p.1, p.2) := by
          intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          exact edgesK5Fin_cover (f q.1) (f q.2) (fun h => hloop q hq (f.injective h))
        let m := edgesToMask edgesK5Fin (listEd es5)
        have hpsym := sym2_perm_maskFinEdges_of_simple edgesK5Fin_nodup hnd5 hcov5
        have hEd_eq : listEd (maskFinEdges edgesK5Fin m) = listEd es5 :=
          listEd_maskFinEdges_edgesToMask (fun e he => by
            simp only [listEd, List.mem_toFinset, List.mem_map] at he
            obtain ⟨p, hp, rfl⟩ := he; exact hcov5 p hp)
        have hdeg_unm : ∀ w : Fin 5, w = 3 ∨ w = 4 →
            degInList w (maskFinEdges edgesK5Fin m) ≠ 1 ∧ degInList w (maskFinEdges edgesK5Fin m) ≠ 2 := by
          intro w hw
          rw [← degInList_eq_of_sym2_perm w hpsym, degInList_map_emb]
          split_ifs with hex
          · have hv := Classical.choose_spec hex
            refine hdeg3 _ ?_ ?_ ?_
            · intro h; rw [h, hfx] at hv; rcases hw with rfl | rfl <;> exact absurd hv (by decide)
            · intro h; rw [h, hfy] at hv; rcases hw with rfl | rfl <;> exact absurd hv (by decide)
            · intro h; rw [h, hfz] at hv; rcases hw with rfl | rfl <;> exact absurd hv (by decide)
          · exact ⟨by decide, by decide⟩
        have h01 : CE (0 : Fin 5) 1 (listEd (maskFinEdges edgesK5Fin m)) := by
          rw [hEd_eq, ← hfx, ← hfy]; exact CE_map_emb f es x y hcxy
        have h02 : CE (0 : Fin 5) 2 (listEd (maskFinEdges edgesK5Fin m)) := by
          rw [hEd_eq, ← hfx, ← hfz]; exact CE_map_emb f es x z hcxz
        rw [← C_list_emb_pad f x y x z es k, hfx, hfy, hfz,
            C_list_eq_of_sym2_perm 0 1 0 2 _ hpsym]
        exact mask_K5_3term_nonneg m (hdeg_unm 3 (Or.inl rfl)) (hdeg_unm 4 (Or.inr rfl)) h01 h02 _
      have hoverlap : a = c ∨ a = d ∨ b = c ∨ b = d := by
        unfold Pairwise4 at hp4; tauto
      rcases hoverlap with rfl | rfl | rfl | rfl
      · exact h3core a b d hab hcd (fun h => hsame1 ⟨rfl, h⟩) hcab hccd
          (fun v h1 h2 h3 => by have hl := hlow v (by unfold IsTerm; tauto); exact ⟨hl.1, hl.2.1⟩)
      · unfold C_list; rw [C_acc_swap_cd]
        exact h3core a b c hab (Ne.symm hcd) (fun h => hsame2 ⟨rfl, h⟩) hcab hccd.symm
          (fun v h1 h2 h3 => by have hl := hlow v (by unfold IsTerm; tauto); exact ⟨hl.1, hl.2.1⟩)
      · unfold C_list; rw [C_acc_swap_ab]
        exact h3core b a d (Ne.symm hab) hcd (fun h => hsame2 ⟨h, rfl⟩) hcab.symm hccd
          (fun v h1 h2 h3 => by have hl := hlow v (by unfold IsTerm; tauto); exact ⟨hl.1, hl.2.1⟩)
      · unfold C_list; rw [C_acc_swap_ab, C_acc_swap_cd]
        exact h3core b a c (Ne.symm hab) (Ne.symm hcd) (fun h => hsame1 ⟨h, rfl⟩) hcab.symm hccd.symm
          (fun v h1 h2 h3 => by have hl := hlow v (by unfold IsTerm; tauto); exact ⟨hl.1, hl.2.1⟩)

/-! ### Part 7: `S₂`-contraction induction, `g0_seven_cov_nonneg`, `seven_vertex_correlation`, and `ultra_seven_core_iff` -/

-- Contraction of `S₂` starting from `n ≤ 5` (unrestricted!)

end RC.Hub.Seven
