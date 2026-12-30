import HubAllowance

/-!
Descent of violated crossing allowances. Only edge deletions are used.
This keeps every activity on every retained edge, even at a specified
finite palette.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Hub.Triple
variable {V : Type*} [Fintype V]

lemma single_direct (E : Ed V) (z : Sym2 V → ℝ) (q s : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1) (hs : 0 ≤ s)
    (hz : ∀ e ∈ E, 0 ≤ z e) (i j : Fin 4) (he : s(a i,a j) ∈ E)
    (h : AllowedLoss (baseLaw (E.erase s(a i,a j)) z q a) s) :
    AllowedLoss (baseLaw E z q a) s := by
  let e := s(a i,a j)
  have hu : E.erase e ∪ {e} = E := by rw [union_comm,singleton_union,insert_erase he]
  have hd : Disjoint (E.erase e) {e} := disjoint_singleton_right.mpr (notMem_erase _ _)
  have hm : MeetsAtMarks (E.erase e) {e} a := by
    intro u v w _ hw
    rcases Sym2.eq_iff.mp (mem_singleton.mp hw) with ⟨h₁,_⟩|⟨h₁,_⟩
    · exact ⟨i,h₁.symm⟩
    · exact ⟨j,h₁.symm⟩
  have ho : ∃ k, ∀ x, s(a k,x) ∉ ({e} : Ed V) := by
    have hex : ∀ u v : Fin 4, ∃ k, k ≠ u ∧ k ≠ v := by decide
    obtain ⟨k,hk,hl⟩ := hex i j
    refine ⟨k,fun x hx => ?_⟩
    rcases Sym2.eq_iff.mp (mem_singleton.mp hx) with ⟨h₁,_⟩|⟨h₁,_⟩
    · exact hk (ha h₁)
    · exact hl (ha h₁)
  have hh := allowance _ _ z q s a ha hd hm ho hq hq' hs (by rw [hu];exact hz) h
  rwa [hu] at hh

theorem loss_descent (E : Ed V) (z : Sym2 V → ℝ) (q s : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1) (hs : 0 ≤ s)
    (hz : ∀ e ∈ E, 0 ≤ z e)
    (h : ¬ AllowedLoss (baseLaw E z q a) s) :
    ∃ K ⊆ E, NoMarkEdges K a ∧ FourContact K a ∧ ¬ AllowedLoss (baseLaw K z q a) s := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases hn : NoMarkEdges E a
    · by_cases hc : FourContact E a
      · exact ⟨E,Subset.refl _,hn,hc,h⟩
      unfold FourContact at hc
      push Not at hc
      obtain ⟨S,p,m,u,hu,v,he⟩ := hc
      have hlt : off E S ⊂ E :=
        (ssubset_iff_of_subset (off_sub E S)).mpr
          ⟨_,he,fun hh => ((off_pair _ _ _ _).mp hh).2.1 hu⟩
      have hbad : ¬ AllowedLoss (baseLaw (off E S) z q a) s := by
        intro hh
        have hun := union_sdiff_of_subset hlt.1
        have ho := allowance (off E S) (E \ off E S) z q s a ha disjoint_sdiff p.shared
          (p.omit_mark m) hq hq' hs (by rw [hun];exact hz) hh
        exact h (hun ▸ ho)
      obtain ⟨K,hk,hr⟩ := ih _ hlt (fun e he => hz e (hlt.1 he)) hbad
      exact ⟨K,hk.trans hlt.1,hr⟩
    unfold NoMarkEdges at hn
    push Not at hn
    obtain ⟨i,j,he⟩ := hn
    have hbad := mt (single_direct E z q s a ha hq hq' hs hz i j he) h
    obtain ⟨K,hk,hr⟩ := ih _ (erase_ssubset he)
      (fun e he => hz e (mem_of_mem_erase he)) hbad
    exact ⟨K,hk.trans (erase_subset _ _),hr⟩

theorem loss_graph (G : SimpleGraph V) (z : Sym2 V → ℝ) (q s : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1) (hs : 0 ≤ s)
    (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (h : ¬ AllowedLoss (baseLaw G.edgeFinset z q a) s) :
    ∃ H : SimpleGraph V, H ≤ G ∧ NoMarkEdges H.edgeFinset a ∧ FourContact H.edgeFinset a ∧
      ¬ AllowedLoss (baseLaw H.edgeFinset z q a) s := by
  obtain ⟨K,hk,hr⟩ := loss_descent _ z q s a ha hq hq' hs
    (fun e he => (hz e (SimpleGraph.mem_edgeFinset.mp he)).le) h
  let H := G.deleteEdges ↑(G.edgeFinset \ K)
  refine ⟨H,SimpleGraph.deleteEdges_le _,?_⟩
  rwa [gcut H G K hk rfl]

end RC.Hub.Triple
