import HubSevenBits

noncomputable section
open Finset
namespace RC.Hub.Seven
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub RC.Hub.Base

private def visit (active u v : ℕ) : ℕ :=
  if active.testBit u then active ||| (1 <<< v)
  else if active.testBit v then active ||| (1 <<< u) else active

private lemma visit_mono {x active : ℕ} (u v : ℕ) (hx : active.testBit x = true) :
    (visit active u v).testBit x = true := by
  unfold visit
  split_ifs <;> simp [hx]

private lemma one_step (mask idx active a b : ℕ) (rest : List (ℕ × ℕ)) :
    reachPair.step mask active idx ((a,b)::rest) =
      if mask.testBit idx then reachPair.step mask (visit active a b) (idx+1) rest
      else reachPair.step mask active (idx+1) rest := by
  simp only [reachPair.step,shift_and_one_eq_testBit,visit]

private lemma reachPair_step_mono (mask : ℕ) :
    ∀ (es : List (ℕ × ℕ)) (idx active x : ℕ),
    active.testBit x = true → (reachPair.step mask active idx es).testBit x = true := by
  intro es
  induction es with
  | nil => intro idx active x hx; exact hx
  | cons e rest ih =>
    rcases e with ⟨u,v⟩
    intro idx active x hx
    rw [one_step]
    split
    · exact ih _ _ _ (visit_mono _ _ hx)
    · exact ih _ _ _ hx

private lemma reachPair_step_edge (mask : ℕ) :
    ∀ (es : List (ℕ × ℕ)) (idx active u v : ℕ),
    active.testBit u = true →
    (∃ i, ∃ hi : i < es.length, (es[i] = (u, v) ∨ es[i] = (v, u)) ∧ mask.testBit (idx + i) = true) →
    (reachPair.step mask active idx es).testBit v = true := by
  intro es
  induction es with
  | nil => intro idx active u v _ ⟨_, hi, _⟩; exact absurd hi (Nat.not_lt_zero _)
  | cons e rest ih =>
    rcases e with ⟨a,b⟩
    intro idx active u v hu ⟨i,hi,heq,hbit⟩
    rw [one_step]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero,Prod.mk.injEq,Nat.add_zero] at heq hbit
      rw [if_pos hbit]
      apply reachPair_step_mono
      rcases heq with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> subst a <;> subst b
      · simp [visit,hu,Nat.testBit_shiftLeft]
      · by_cases hv : active.testBit v = true
        · exact visit_mono _ _ hv
        simp [visit,hv,hu,Nat.testBit_shiftLeft]
    | succ i' =>
      simp only [List.getElem_cons_succ] at heq
      have htail : ∀ x : ℕ, x.testBit u = true →
          (reachPair.step mask x (idx + 1) rest).testBit v = true := by
        intro x hx
        exact ih (idx + 1) x u v hx
          ⟨i', Nat.lt_of_succ_lt_succ hi, heq, by rwa [show idx + 1 + i' = idx + (i' + 1) by omega]⟩
      split
      · exact htail _ (visit_mono _ _ hu)
      · exact htail _ hu

private def iterStep (es : List (ℕ × ℕ)) (mask : ℕ) : ℕ → ℕ → ℕ
  | 0, active => active
  | k + 1, active => reachPair.step mask (iterStep es mask k active) 0 es

private lemma iterStep_mono (es : List (ℕ × ℕ)) (mask : ℕ) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ active x,
    (iterStep es mask k₁ active).testBit x = true →
    (iterStep es mask k₂ active).testBit x = true := by
  intro k₁ k₂ hle active x hx
  induction hle with
  | refl => exact hx
  | step _ ih => exact reachPair_step_mono mask es 0 _ x ih

private lemma iterStep_walk {n : ℕ} (base : List (Fin n × Fin n)) (mask : ℕ) :
    ∀ {x y : Fin n} (w : (spanningGraph (listEd (maskFinEdges base mask))).Walk x y) (active : ℕ),
    active.testBit x.val = true →
    (iterStep (base.map fun p => (p.1.val, p.2.val)) mask w.length active).testBit y.val = true := by
  intro x y w
  induction w with
  | nil => intro active hx; exact hx
  | @cons u v z hadj rest ih =>
    intro active hu
    have hmem : s(u, v) ∈ listEd (maskFinEdges base mask) := by
      simp only [spanningGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hadj
      exact hadj.1
    simp only [listEd, List.mem_toFinset, List.mem_map] at hmem
    obtain ⟨p, hp, hpuv⟩ := hmem
    obtain ⟨i, hi, rfl, hbit⟩ := (mem_maskFinEdges base mask p).mp hp
    have hstep1 : (reachPair.step mask active 0 (base.map fun q => (q.1.val, q.2.val))).testBit v.val = true := by
      refine reachPair_step_edge mask _ 0 active u.val v.val hu ⟨i, by simp [hi], ?_, by simpa using hbit⟩
      rcases Sym2.eq_iff.mp hpuv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; simp [h1, h2]
      · right; simp [h1, h2]
    have hshift : ∀ k a, iterStep (base.map fun q => (q.1.val, q.2.val)) mask (k + 1) a =
        iterStep (base.map fun q => (q.1.val, q.2.val)) mask k
          (reachPair.step mask a 0 (base.map fun q => (q.1.val, q.2.val))) := by
      intro k
      induction k with
      | zero => intro a; rfl
      | succ k' ihk =>
        intro a
        exact congrArg (fun t => reachPair.step mask t 0 (base.map fun q => (q.1.val,q.2.val))) (ihk a)
    simp only [SimpleGraph.Walk.length_cons]
    rw [hshift]
    exact ih _ hstep1

lemma reachPair_of_CE {n : ℕ} (hn : n ≤ 7) (base : List (Fin n × Fin n)) (mask : ℕ)
    {x y : Fin n} (h : CE x y (listEd (maskFinEdges base mask))) :
    reachPair (base.map fun p => (p.1.val, p.2.val)) mask x.val y.val = true := by
  obtain ⟨w⟩ := h
  let p := w.toPath
  have hlen : p.1.length ≤ 6 := by
    have hlt := p.2.length_lt
    simp only [Fintype.card_fin] at hlt
    omega
  have hx0 : (1 <<< x.val).testBit x.val = true := by
    rw [Nat.testBit_shiftLeft]; simp
  have hwalk := iterStep_walk base mask p.1 (1 <<< x.val) hx0
  have h6 := iterStep_mono (base.map fun q => (q.1.val, q.2.val)) mask hlen (1 <<< x.val) y.val hwalk
  unfold reachPair
  rw [shift_and_one_eq_testBit]
  exact h6

def degInList {n : ℕ} (v : Fin n) (es : List (Fin n × Fin n)) : ℕ :=
  es.countP fun e => decide (e.1 = v ∨ e.2 = v)

lemma degInList_eq_of_sym2_perm {n : ℕ} (v : Fin n) {es₁ es₂ : List (Fin n × Fin n)}
    (hp : (es₁.map toSym2).Perm (es₂.map toSym2)) :
    degInList v es₁ = degInList v es₂ := by
  have h1 : ∀ es : List (Fin n × Fin n),
      degInList v es = (es.map toSym2).countP (fun e => decide (v ∈ e)) := by
    intro es
    unfold degInList
    rw [List.countP_map]
    congr 1
    funext e
    simp [toSym2, Sym2.mem_iff, eq_comm]
  rw [h1 es₁, h1 es₂]
  exact hp.countP_eq _

lemma degInList_equiv {n : ℕ} (σ : Fin n ≃ Fin n) (v : Fin n) (es : List (Fin n × Fin n)) :
    degInList (σ v) (es.map (Prod.map σ σ)) = degInList v es := by
  unfold degInList
  rw [List.countP_map]
  congr 1
  funext e
  simp [σ.injective.eq_iff]

private lemma countP_cond {α : Type*} (p : α → Bool) (c : Bool) (x : α) (l : List α) :
    (if c = true then x :: l else l).countP p = (if c && p x then 1 else 0) + l.countP p := by
  cases c <;> simp [List.countP_cons]
  cases p x <;> simp [Nat.add_comm]

/-! ### Part 4: Concrete base graphs (`edgesK5Fin`, `edgesK6Fin`, `edgesG0Fin`) and `D_4 × S_k` symmetries -/

def edgesK5Fin : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4)]

def edgesK6Fin : List (Fin 6 × Fin 6) :=
  [(0,1),(2,3),(0,2),(0,3),(1,2),(1,3),
   (0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)]

def edgesG0Fin : List (Fin 7 × Fin 7) :=
  [(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,5),(4,6),(5,6)]

lemma edgesK5Fin_map : edgesK5Fin.map (fun p => (p.1.val, p.2.val)) = edgesK5 := rfl
lemma edgesK6Fin_map : edgesK6Fin.map (fun p => (p.1.val, p.2.val)) = edgesK6 := rfl
lemma edgesG0Fin_map : edgesG0Fin.map (fun p => (p.1.val, p.2.val)) = edgesG0 := rfl

lemma edgesK5Fin_nodup : (edgesK5Fin.map toSym2).Nodup := by decide
lemma edgesK6Fin_nodup : (edgesK6Fin.map toSym2).Nodup := by decide
lemma edgesG0Fin_nodup : (edgesG0Fin.map toSym2).Nodup := by decide

lemma edgesK5Fin_no_loops : ∀ p ∈ edgesK5Fin, p.1 ≠ p.2 := by decide
lemma edgesK6Fin_no_loops : ∀ p ∈ edgesK6Fin, p.1 ≠ p.2 := by decide
lemma edgesG0Fin_no_loops : ∀ p ∈ edgesG0Fin, p.1 ≠ p.2 := by decide

lemma edgesK5Fin_cover : ∀ u v : Fin 5, u ≠ v → ∃ q ∈ edgesK5Fin, s(q.1, q.2) = s(u, v) := by
  decide
lemma edgesK6Fin_cover : ∀ u v : Fin 6, u ≠ v → ∃ q ∈ edgesK6Fin, s(q.1, q.2) = s(u, v) := by
  decide
lemma edgesG0Fin_cover : ∀ u v : Fin 7, u ≠ v →
    ¬((u.val < 4) ∧ (v.val < 4)) → ∃ q ∈ edgesG0Fin, s(q.1, q.2) = s(u, v) := by
  decide

lemma deg_K5_3 (m : ℕ) :
    degInList (3 : Fin 5) (maskFinEdges edgesK5Fin m) =
      bit m 3 + bit m 4 + bit m 5 + bit m 9 := by
  simp only [degInList, maskFinEdges, edgesK5Fin, maskFinEdges.go, countP_cond, List.countP_nil,
    bit_eq_ite]
  norm_num [Fin.ext_iff]; ring

lemma deg_K5_4 (m : ℕ) :
    degInList (4 : Fin 5) (maskFinEdges edgesK5Fin m) =
      bit m 6 + bit m 7 + bit m 8 + bit m 9 := by
  simp only [degInList, maskFinEdges, edgesK5Fin, maskFinEdges.go, countP_cond, List.countP_nil,
    bit_eq_ite]
  norm_num [Fin.ext_iff]; ring

lemma deg_K6_4 (m : ℕ) :
    degInList (4 : Fin 6) (maskFinEdges edgesK6Fin m) =
      bit m 6 + bit m 7 + bit m 8 + bit m 9 + bit m 14 := by
  simp only [degInList, maskFinEdges, edgesK6Fin, maskFinEdges.go, countP_cond, List.countP_nil,
    bit_eq_ite]
  norm_num [Fin.ext_iff]; ring

lemma deg_K6_5 (m : ℕ) :
    degInList (5 : Fin 6) (maskFinEdges edgesK6Fin m) =
      bit m 10 + bit m 11 + bit m 12 + bit m 13 + bit m 14 := by
  simp only [degInList, maskFinEdges, edgesK6Fin, maskFinEdges.go, countP_cond, List.countP_nil,
    bit_eq_ite]
  norm_num [Fin.ext_iff]; ring

lemma deg_G0_4 (m : ℕ) :
    degInList (4 : Fin 7) (maskFinEdges edgesG0Fin m) =
      bit m 0 + bit m 1 + bit m 2 + bit m 3 + bit m 12 + bit m 13 := by
  simp only [degInList, maskFinEdges, edgesG0Fin, maskFinEdges.go, countP_cond, List.countP_nil,
    bit_eq_ite]
  norm_num [Fin.ext_iff]; ring

lemma deg_G0_5 (m : ℕ) :
    degInList (5 : Fin 7) (maskFinEdges edgesG0Fin m) =
      bit m 4 + bit m 5 + bit m 6 + bit m 7 + bit m 12 + bit m 14 := by
  simp only [degInList, maskFinEdges, edgesG0Fin, maskFinEdges.go, countP_cond, List.countP_nil,
    bit_eq_ite]
  norm_num [Fin.ext_iff]; ring

lemma deg_G0_6 (m : ℕ) :
    degInList (6 : Fin 7) (maskFinEdges edgesG0Fin m) =
      bit m 8 + bit m 9 + bit m 10 + bit m 11 + bit m 13 + bit m 14 := by
  simp only [degInList, maskFinEdges, edgesG0Fin, maskFinEdges.go, countP_cond, List.countP_nil,
    bit_eq_ite]
  norm_num [Fin.ext_iff]; ring

-- Explicit vertex-permutation tables for the 3 symmetry groups:
def d4List : List (List ℕ) :=
  [[0,1,2,3], [0,1,3,2], [1,0,2,3], [1,0,3,2],
   [2,3,0,1], [2,3,1,0], [3,2,0,1], [3,2,1,0]]

def s3List : List (List ℕ) :=
  [[4,5,6], [4,6,5], [5,4,6], [5,6,4], [6,4,5], [6,5,4]]

def vperms3 : List (List ℕ) :=
  [[0,1,2,3,4], [0,2,1,3,4], [0,1,2,4,3], [0,2,1,4,3]]

def vperms6 : List (List ℕ) :=
  d4List.flatMap fun p => [[4,5], [5,4]].map fun q => p ++ q

def vpermsG0 : List (List ℕ) :=
  d4List.flatMap fun p => s3List.map fun q => p ++ q

def isPermList (n : ℕ) (vp : List ℕ) : Bool :=
  vp.length == n && (List.range n).all fun y => vp.contains y

def isEdgePermOf (base : List (ℕ × ℕ)) (vp ep : List ℕ) : Bool :=
  ep.length == base.length &&
  (List.range base.length).all fun i =>
    let (u, v) := base[i]?.getD (0, 0)
    let j := ep[i]?.getD 0
    let (u', v') := base[j]?.getD (0, 0)
    let pu := vp[u]?.getD 0
    let pv := vp[v]?.getD 0
    j < base.length && ((pu == u' && pv == v') || (pu == v' && pv == u'))

theorem eperms3_valid :
    eperms3.all (fun ep => ep.length == 10 && ep.all (fun x => x < 10)) = true := by decide
theorem eperms6_valid :
    eperms6.all (fun ep => ep.length == 15 && ep.all (fun x => x < 15)) = true := by decide
theorem epermsG0_valid :
    epermsG0.all (fun ep => ep.length == 15 && ep.all (fun x => x < 15)) = true := by decide

theorem eperms3_has_vp :
    eperms3.all (fun ep => vperms3.any (fun vp => isPermList 5 vp && isEdgePermOf edgesK5 vp ep)) = true := by
  decide

theorem eperms6_has_vp :
    eperms6.all (fun ep => vperms6.any (fun vp => isPermList 6 vp && isEdgePermOf edgesK6 vp ep)) = true := by
  decide

theorem epermsG0_has_vp :
    epermsG0.all (fun ep => vpermsG0.any (fun vp => isPermList 7 vp && isEdgePermOf edgesG0 vp ep)) = true := by
  decide

lemma equivOfPermList {n : ℕ} {vp : List ℕ} (h : isPermList n vp = true) :
    ∃ σ : Fin n ≃ Fin n, ∀ x : Fin n, (σ x).val = vp[x.val]?.getD 0 := by
  simp only [isPermList, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨hlen, hsurj⟩ := h
  have hlt : ∀ x : Fin n, vp[x.val]?.getD 0 < n := by
    intro x
    have hx : x.val < vp.length := by omega
    rw [List.getElem?_eq_getElem hx, Option.getD_some]
    -- `vp` has length `n` and covers `0..n-1`, so all elements are `< n`
    by_contra hge
    have hcard_lt : (vp.toFinset.filter (· < n)).card < vp.length := by
      have hnot : vp[x.val] ∉ vp.toFinset.filter (· < n) := by simp [hge]
      have hsub : vp.toFinset.filter (· < n) ⊂ vp.toFinset := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨vp[x.val], List.mem_toFinset.mpr (List.getElem_mem hx), hnot⟩
      exact lt_of_lt_of_le (Finset.card_lt_card hsub) (List.toFinset_card_le vp)
    have hrange_sub : Finset.range n ⊆ vp.toFinset.filter (· < n) := by
      intro y hy
      rw [Finset.mem_range] at hy
      rw [Finset.mem_filter, List.mem_toFinset]
      exact ⟨hsurj y hy, hy⟩
    have := Finset.card_le_card hrange_sub
    rw [Finset.card_range] at this
    omega
  let f : Fin n → Fin n := fun x => ⟨vp[x.val]?.getD 0, hlt x⟩
  have hf_surj : Function.Surjective f := by
    intro y
    have hy : y.val ∈ vp := hsurj y.val y.isLt
    obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hy
    refine ⟨⟨i, by omega⟩, Fin.ext ?_⟩
    simp only [f, List.getElem?_eq_getElem hi, Option.getD_some, hiv]
  have hf_bij : Function.Bijective f :=
    ⟨Finite.injective_iff_surjective.mpr hf_surj,hf_surj⟩
  exact ⟨Equiv.ofBijective f hf_bij, fun x => rfl⟩

lemma sym2_perm_applyEPerm {n : ℕ} {base : List (Fin n × Fin n)}
    (hnd : (base.map toSym2).Nodup)
    {vp ep : List ℕ} {σ : Fin n ≃ Fin n}
    (hσ : ∀ x : Fin n, (σ x).val = vp[x.val]?.getD 0)
    (hep : isEdgePermOf (base.map fun p => (p.1.val, p.2.val)) vp ep = true)
    (m : ℕ) :
    ((maskFinEdges base (applyEPerm ep m)).map toSym2).Perm
      (((maskFinEdges base m).map (Prod.map σ σ)).map toSym2) := by
  simp only [isEdgePermOf, List.length_map, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hep
  obtain ⟨heplen, hall⟩ := hep
  have hnd1 : ((maskFinEdges base (applyEPerm ep m)).map toSym2).Nodup :=
    maskFinEdges_nodup_sym2 hnd _
  have hnd2 : (((maskFinEdges base m).map (Prod.map σ σ)).map toSym2).Nodup := by
    have hmap : (((maskFinEdges base m).map (Prod.map σ σ)).map toSym2) =
        ((maskFinEdges base m).map toSym2).map (Sym2.map σ) := by
      simp [List.map_map, Function.comp_def, toSym2]
    rw [hmap]
    exact (maskFinEdges_nodup_sym2 hnd m).map (Sym2.map.injective σ.injective)
  have hedge : ∀ i (hi : i < base.length),
      ep[i]?.getD 0 < base.length ∧
      s(σ (base[i]).1, σ (base[i]).2) =
        s((base[ep[i]?.getD 0]'(by
            have := (hall i hi).1; exact this)).1,
          (base[ep[i]?.getD 0]'(by
            have := (hall i hi).1; exact this)).2) := by
    intro i hi
    have h := hall i hi
    have hjlt : ep[i]?.getD 0 < base.length := h.1
    refine ⟨hjlt, ?_⟩
    have hi' : i < (base.map fun p => (p.1.val, p.2.val)).length := by simpa using hi
    have hj' : ep[i]?.getD 0 < (base.map fun p => (p.1.val, p.2.val)).length := by simpa using hjlt
    rw [List.getElem?_eq_getElem hi', Option.getD_some,
        List.getElem?_eq_getElem hj', Option.getD_some] at h
    simp only [List.getElem_map] at h
    rw [← hσ (base[i]).1, ← hσ (base[i]).2] at h
    rw [Sym2.eq_iff]
    rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
    · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
  rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
  intro e
  simp only [List.mem_map, toSym2]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, hj, rfl, htb⟩ := (mem_maskFinEdges base _ p).mp hp
    obtain ⟨i, hi, hij, hmi⟩ := (testBit_applyEPerm ep m j).mp htb
    have hi' : i < base.length := by omega
    have hged := hedge i hi'
    have hepi : ep[i]?.getD 0 = j := by rw [List.getElem?_eq_getElem hi, Option.getD_some, hij]
    refine ⟨(σ (base[i]).1, σ (base[i]).2),
      ⟨base[i], (mem_maskFinEdges base m _).mpr ⟨i, hi', rfl, hmi⟩, rfl⟩, ?_⟩
    have hsym := hged.2
    simp only [hepi] at hsym
    exact hsym
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨i, hi, rfl, hmi⟩ := (mem_maskFinEdges base m p).mp hp
    have hged := hedge i hi
    have hi_ep : i < ep.length := by omega
    have hepi : ep[i]?.getD 0 = ep[i] := by rw [List.getElem?_eq_getElem hi_ep, Option.getD_some]
    have hjlt : ep[i] < base.length := by rw [← hepi]; exact hged.1
    refine ⟨base[ep[i]], (mem_maskFinEdges base _ _).mpr ⟨ep[i], hjlt, rfl,
      (testBit_applyEPerm ep m ep[i]).mpr ⟨i, hi_ep, rfl, hmi⟩⟩, ?_⟩
    have hsym := hged.2
    simp only [hepi] at hsym
    exact hsym.symm

/-! ### Part 5: Combining `scanCanon` + `all_orbits*_ok` + `check*_sound` for all 3 families -/

lemma vperms3_props : ∀ vp ∈ vperms3,
    vp[0]?.getD 0 = 0 ∧
    ((vp[1]?.getD 0 = 1 ∧ vp[2]?.getD 0 = 2) ∨ (vp[1]?.getD 0 = 2 ∧ vp[2]?.getD 0 = 1)) ∧
    ((vp[3]?.getD 0 = 3 ∧ vp[4]?.getD 0 = 4) ∨ (vp[3]?.getD 0 = 4 ∧ vp[4]?.getD 0 = 3)) := by
  decide

lemma vperms6_props : ∀ vp ∈ vperms6,
    ((((vp[0]?.getD 0 = 0 ∧ vp[1]?.getD 0 = 1) ∨ (vp[0]?.getD 0 = 1 ∧ vp[1]?.getD 0 = 0)) ∧
      ((vp[2]?.getD 0 = 2 ∧ vp[3]?.getD 0 = 3) ∨ (vp[2]?.getD 0 = 3 ∧ vp[3]?.getD 0 = 2))) ∨
     (((vp[0]?.getD 0 = 2 ∧ vp[1]?.getD 0 = 3) ∨ (vp[0]?.getD 0 = 3 ∧ vp[1]?.getD 0 = 2)) ∧
      ((vp[2]?.getD 0 = 0 ∧ vp[3]?.getD 0 = 1) ∨ (vp[2]?.getD 0 = 1 ∧ vp[3]?.getD 0 = 0)))) ∧
    ((vp[4]?.getD 0 = 4 ∧ vp[5]?.getD 0 = 5) ∨ (vp[4]?.getD 0 = 5 ∧ vp[5]?.getD 0 = 4)) := by
  decide

lemma vpermsG0_props : ∀ vp ∈ vpermsG0,
    ((((vp[0]?.getD 0 = 0 ∧ vp[1]?.getD 0 = 1) ∨ (vp[0]?.getD 0 = 1 ∧ vp[1]?.getD 0 = 0)) ∧
      ((vp[2]?.getD 0 = 2 ∧ vp[3]?.getD 0 = 3) ∨ (vp[2]?.getD 0 = 3 ∧ vp[3]?.getD 0 = 2))) ∨
     (((vp[0]?.getD 0 = 2 ∧ vp[1]?.getD 0 = 3) ∨ (vp[0]?.getD 0 = 3 ∧ vp[1]?.getD 0 = 2)) ∧
      ((vp[2]?.getD 0 = 0 ∧ vp[3]?.getD 0 = 1) ∨ (vp[2]?.getD 0 = 1 ∧ vp[3]?.getD 0 = 0)))) ∧
    (vp[4]?.getD 0 = 4 ∨ vp[4]?.getD 0 = 5 ∨ vp[4]?.getD 0 = 6) ∧
    (vp[5]?.getD 0 = 4 ∨ vp[5]?.getD 0 = 5 ∨ vp[5]?.getD 0 = 6) ∧
    (vp[6]?.getD 0 = 4 ∨ vp[6]?.getD 0 = 5 ∨ vp[6]?.getD 0 = 6) := by
  decide

end RC.Hub.Seven
