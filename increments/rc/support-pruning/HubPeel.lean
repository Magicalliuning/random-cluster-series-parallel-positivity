import HubResidual

/-!
Fixed-activity peeling of any number of leaf layers. A surviving bad
subgraph can have new marks, but every remaining edge keeps its original
weight. We may first delete all terminal edges and isolated one- and
two-vertex unmarked components, before taking any number of rounds.
-/

noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming connectivityEvent → CE
namespace RC.Hub.Support
variable {V : Type*} [Fintype V]

def Bad (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) : Prop :=
  Function.Injective a ∧ ¬ 0 ≤ (baseLaw E z q a).cov

theorem bad_incident {E : Ed V} {z : Sym2 V → ℝ} {q : ℝ} {a : Quad V}
    (h : Bad E z q a) (i : Fin 4) : ∃ x, s(a i,x) ∈ E := by
  have h01 : CE (a 0) (a 1) E := by
    by_contra hn
    exact h.2 (cov_zero_of_unreach_01 E z q a hn).ge
  have h23 : CE (a 2) (a 3) E := by
    by_contra hn
    exact h.2 (cov_zero_of_unreach_23 E z q a hn).ge
  by_contra! hn
  fin_cases i
  · exact missing_endpoint hn (h.1.ne (by decide)) h01
  · exact missing_endpoint hn (h.1.ne (by decide)) h01.symm
  · exact missing_endpoint hn (h.1.ne (by decide)) h23
  · exact missing_endpoint hn (h.1.ne (by decide)) h23.symm

def AtLeastTwo (E : Ed V) (v : V) : Prop :=
  ∃ x y, x ≠ y ∧ s(v,x) ∈ E ∧ s(v,y) ∈ E

def Stable (E : Ed V) : Prop := ∀ v u, s(v,u) ∈ E → AtLeastTwo E v

def surviving (E : Ed V) : Finset V := univ.filter (AtLeastTwo E)

def rounds (E : Ed V) : ℕ → Ed V
  | 0 => E
  | r+1 => induced (rounds E r) (surviving (rounds E r))

def removeDirect (E : Ed V) (a : Quad V) : Ed V :=
  E.filter (fun e => ∀ i j, e ≠ s(a i,a j))

def firstGraph (E : Ed V) (a : Quad V) : Ed V :=
  removeDirect (induced E (keepVerts E a)) a

omit [Fintype V] in
lemma keep_remove {E : Ed V} {a : Quad V} : removeDirect E a ⊆ E :=
  filter_subset _ _

lemma stable_subset {K E : Ed V} (hs : Stable K) (h : K ⊆ E) (r : ℕ) :
    K ⊆ rounds E r := by
  induction r with
  | zero => exact h
  | succ r ih =>
    have hm (x y : V) (he : s(x,y) ∈ K) : x ∈ surviving (rounds E r) := by
      obtain ⟨u,v,huv,hu,hv⟩ := hs x y he
      simp only [surviving,mem_filter]
      exact ⟨mem_univ _,u,v,huv,ih hu,ih hv⟩
    intro e he
    simp only [rounds,induced,mem_filter]
    refine ⟨ih he,?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      intro w hw
      rcases Sym2.mem_iff.mp hw with rfl|rfl
      · exact hm _ _ he
      · exact hm _ _ (show s(w,x) ∈ K by rwa [Sym2.eq_swap])

theorem remove_bad {E : Ed V} {z : Sym2 V → ℝ} {q : ℝ} {a : Quad V}
    (h : Bad E z q a) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ E, 0 ≤ z e) (hl : ∀ v, s(v,v) ∉ E) :
    Bad (removeDirect E a) z q a := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases hm : NoMarkEdges E a
    · have heq : removeDirect E a = E := by
        ext e
        simp only [removeDirect,mem_filter]
        exact ⟨And.left,fun he => ⟨he,fun i j hij => hm i j (hij ▸ he)⟩⟩
      rwa [heq]
    unfold NoMarkEdges at hm
    push Not at hm
    obtain ⟨i,j,he⟩ := hm
    let e := s(a i,a j)
    have hij : i ≠ j := by rintro rfl; exact hl _ he
    have hne : Bad (E.erase e) z q a := by
      refine ⟨h.1,fun hh => h.2 ?_⟩
      have hr := mark_edge_any (E.erase e) z q a h.1 hq hq' i j hij
        (by rw [insert_erase he];exact hz) (notMem_erase _ _) hh
      rwa [insert_erase he] at hr
    have ht : removeDirect (E.erase e) a = removeDirect E a := by
      ext f
      simp only [removeDirect,mem_filter,mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2 i j,h.1⟩,h.2⟩⟩
    rw [← ht]
    exact ih _ (erase_ssubset he) hne (fun f hf => hz f (mem_of_mem_erase hf))
      (fun v hv => hl v (mem_of_mem_erase hv))

lemma leaf_sep {E : Ed V} {v u : V} (hvu : v ≠ u) (he : s(v,u) ∈ E)
    (hone : ∀ x, s(v,x) ∈ E → x = u) :
    OneSep E u ({v} : Finset V)ᶜ {v,u} (trim E v) {s(v,u)} := by
  have hE := insert_trim_one E v u he hone
  let T : Finset V := {v,u}
  let S : Finset V := ({v} : Finset V)ᶜ
  have hsep : OneSep E u S T (trim E v) {s(v,u)} := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · ext x; simp only [S,T,mem_union,mem_compl,mem_singleton,mem_insert,mem_univ,iff_true]
      by_cases hx : x = v <;> simp [hx]
    · ext x; simp only [S,T,mem_inter,mem_compl,mem_singleton,mem_insert]
      constructor
      · rintro ⟨hx,hx'|hx'⟩
        · exact absurd hx' hx
        · exact hx'
      · rintro rfl
        exact ⟨hvu.symm,Or.inr rfl⟩
    · ext e; conv_rhs => rw [hE]
      simp
    · rw [disjoint_left]
      intro e h1 h2
      exact trimmed E v u (mem_singleton.mp h2 ▸ h1)
    · intro x y hxy
      simp only [trim,mem_filter] at hxy
      simp only [S,mem_compl,mem_singleton]
      exact ⟨fun hx => hxy.2 (by simp [hx]), fun hy => hxy.2 (by simp [hy])⟩
    · intro x y hxy
      rcases Sym2.eq_iff.mp (mem_singleton.mp hxy) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [T]
  exact hsep

theorem trim_bad {E : Ed V} {z : Sym2 V → ℝ} {q : ℝ} {a : Quad V}
    (h : Bad E z q a) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ E, 0 ≤ z e) (hl : ∀ v, s(v,v) ∉ E)
    (v u : V) (he : s(v,u) ∈ E) (hlow : ¬ AtLeastTwo E v) :
    ∃ b, Bad (trim E v) z q b := by
  have hvu : v ≠ u := not_diag_of_loopless E hl he
  have hone : ∀ x, s(v,x) ∈ E → x = u := by
    intro x hx
    by_contra hne
    exact hlow ⟨x,u,hne,hx,he⟩
  have hE := insert_trim_one E v u he hone
  by_cases hv : Unmarked a v
  · refine ⟨a,h.1,fun hc => h.2 ?_⟩
    have hh := deg1_cov (trim E v) z q v u a (trimmed E v) hvu hv hq hc
    rwa [← hE] at hh
  unfold Unmarked at hv
  push Not at hv
  obtain ⟨i,hi⟩ := hv
  have hsep := leaf_sep hvu he hone
  exact one_sep_single_mark_strict hsep z q a h.1 i
    (by simp [hi,hvu])
    (fun j hj => by simp only [mem_compl,mem_singleton];exact fun heq => hj (h.1 (heq.trans hi.symm)))
    hq hq' hz h.2

theorem stable_bad {E : Ed V} {z : Sym2 V → ℝ} {q : ℝ} {a : Quad V}
    (h : Bad E z q a) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ E, 0 ≤ z e) (hl : ∀ v, s(v,v) ∉ E) :
    ∃ K ⊆ E, ∃ b, Stable K ∧ Bad K z q b := by
  induction E using Finset.strongInductionOn generalizing a with
  | _ E ih =>
    by_cases hs : Stable E
    · exact ⟨E,Subset.refl _,a,hs,h⟩
    unfold Stable at hs
    push Not at hs
    obtain ⟨v,u,he,hn⟩ := hs
    obtain ⟨b,hb⟩ := trim_bad h hq hq' hz hl v u he hn
    have hlt : trim E v ⊂ E :=
      (ssubset_iff_of_subset (trim_sub E v)).mpr ⟨_,he,trimmed E v u⟩
    obtain ⟨K,hK,c,hc,hbad⟩ := ih _ hlt hb (fun f hf => hz f (hlt.1 hf))
      (fun w hw => hl w (hlt.1 hw))
    exact ⟨K,hK.trans hlt.1,c,hc,hbad⟩

theorem peeled_bad {E : Ed V} {z : Sym2 V → ℝ} {q : ℝ} {a : Quad V}
    (h : Bad E z q a) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ E, 0 ≤ z e) (hl : ∀ v, s(v,v) ∉ E) :
    ∃ K ⊆ E, ∃ b, Bad K z q b ∧ Stable K ∧ ∀ r, K ⊆ rounds (firstGraph E a) r := by
  let D := induced E (keepVerts E a)
  have hD : D ⊆ E := sub_induced
  have hd : Bad D z q a :=
    ⟨h.1,mt (restore_small E z q a h.1 hq hq' hl hz) h.2⟩
  have hf : Bad (firstGraph E a) z q a :=
    remove_bad hd hq hq' (fun e he => hz e (hD he)) (fun v hv => hl v (hD hv))
  have hF : firstGraph E a ⊆ E := (keep_remove (E := D) (a := a)).trans hD
  obtain ⟨K,hK,b,hs,hb⟩ := stable_bad hf hq hq'
    (fun e he => hz e (hF he)) (fun v hv => hl v (hF hv))
  exact ⟨K,hK.trans hF,b,hb,hs,stable_subset hs hK⟩

end RC.Hub.Support
