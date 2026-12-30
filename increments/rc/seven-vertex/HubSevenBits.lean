import HubSevenBase
import HubSevenScan

noncomputable section
open Finset
namespace RC.Hub.Seven
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub RC.Hub.Base

/-! ### Part 1: Multiset-of-`Sym2` invariance and D₄ terminal symmetry -/

lemma peel_member {α : Type*} [DecidableEq α] {x : α} {l : List α}
    (h : x ∈ l) : ∃ t, (x :: t).Perm l :=
  ⟨l.erase x, (List.perm_cons_erase h).symm⟩

def toSym2 {n : ℕ} (e : Fin n × Fin n) : Sym2 (Fin n) := s(e.1, e.2)

lemma C_acc_eq_of_sym2_perm {n : ℕ} (a b c d : Fin n) (k : ℕ) :
    ∀ {es₁ es₂ : List (Fin n × Fin n)},
    (es₁.map toSym2).Perm (es₂.map toSym2) →
    ∀ A B, C_acc a b c d k es₁ A B = C_acc a b c d k es₂ A B := by
  intro es₁
  induction es₁ with
  | nil =>
    intro es₂ hp A B
    have hnil : es₂.map toSym2 = [] := hp.symm.eq_nil
    have h2 : es₂ = [] := List.map_eq_nil_iff.mp hnil
    subst h2; rfl
  | cons p t₁ ih =>
    intro es₂ hp A B
    have hmem : toSym2 p ∈ es₂.map toSym2 := hp.subset List.mem_cons_self
    obtain ⟨q, hq_mem, hqp⟩ := List.mem_map.mp hmem
    obtain ⟨t₂, ht₂⟩ := peel_member hq_mem
    have hperm2 : es₂.Perm (q :: t₂) := ht₂.symm
    have hp_cons : (toSym2 p :: t₁.map toSym2).Perm (toSym2 p :: t₂.map toSym2) := by
      have h1 : (es₂.map toSym2).Perm ((q :: t₂).map toSym2) := hperm2.map toSym2
      rw [List.map_cons, hqp] at h1
      exact hp.trans h1
    have ht_perm : (t₁.map toSym2).Perm (t₂.map toSym2) := hp_cons.cons_inv
    rw [C_acc_perm a b c d k hperm2 A B]
    rcases p with ⟨u, v⟩; rcases q with ⟨x, y⟩
    have hxy : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := Sym2.eq_iff.mp hqp
    rcases hxy with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> subst x <;> subst y
    · simp only [C_acc, ih ht_perm]
    · rw [C_acc_flip a b c d k v u t₂ A B]
      simp only [C_acc, ih ht_perm]

lemma C_list_eq_of_sym2_perm {n : ℕ} (a b c d : Fin n) (k : ℕ)
    {es₁ es₂ : List (Fin n × Fin n)} (hp : (es₁.map toSym2).Perm (es₂.map toSym2)) :
    C_list a b c d es₁ k = C_list a b c d es₂ k :=
  C_acc_eq_of_sym2_perm a b c d k hp ∅ ∅

def D4Pres (a b c d : Fin n) (σ : Fin n → Fin n) : Prop :=
  (((σ a = a ∧ σ b = b) ∨ (σ a = b ∧ σ b = a)) ∧
   ((σ c = c ∧ σ d = d) ∨ (σ c = d ∧ σ d = c))) ∨
  (((σ a = c ∧ σ b = d) ∨ (σ a = d ∧ σ b = c)) ∧
   ((σ c = a ∧ σ d = b) ∨ (σ c = b ∧ σ d = a)))

lemma C_list_D4 {n : ℕ} {a b c d : Fin n} {σ : Fin n → Fin n} (h : D4Pres a b c d σ)
    (es : List (Fin n × Fin n)) (k : ℕ) :
    C_list (σ a) (σ b) (σ c) (σ d) es k = C_list a b c d es k := by
  unfold C_list
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
      rw [ha, hb, hc, hd]
    · exact C_acc_swap_cd a b c d k es ∅ ∅
    · exact C_acc_swap_ab a b c d k es ∅ ∅
    · rw [C_acc_swap_ab, C_acc_swap_cd]
  · rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
      rw [ha, hb, hc, hd]
    · exact C_acc_swap_pairs a b c d k es ∅ ∅
    · rw [C_acc_swap_cd, C_acc_swap_pairs]
    · rw [C_acc_swap_ab, C_acc_swap_pairs]
    · rw [C_acc_swap_ab, C_acc_swap_cd, C_acc_swap_pairs]

lemma C_list_fin6_eq_fin7 (es : List (Fin 6 × Fin 6)) (k : ℕ) :
    C_list (0 : Fin 6) 1 2 3 es k =
    C_list (0 : Fin 7) 1 2 3 (es.map (Prod.map Fin.castSucc Fin.castSucc)) (k + 2) := by
  have h := C_list_deg0 (0 : Fin 6) 1 2 3 es (k + 2)
  have h0 : (0 : Fin 6).castSucc = (0 : Fin 7) := rfl
  have h1 : (1 : Fin 6).castSucc = (1 : Fin 7) := rfl
  have h2 : (2 : Fin 6).castSucc = (2 : Fin 7) := rfl
  have h3 : (3 : Fin 6).castSucc = (3 : Fin 7) := rfl
  rw [h0, h1, h2, h3] at h
  simp only [show 2 ≤ k + 2 by omega, ite_true, Nat.add_sub_cancel] at h
  exact h.symm

/-! ### Part 2: Bit-level algebra of `applyEPerm`, `edgesToMask`, and `maskFinEdges` -/

lemma bit_eq_ite (m i : ℕ) :
    bit m i = if ((m >>> i) &&& 1 == 1) = true then 1 else 0 := by
  unfold bit
  have h : (m >>> i) &&& 1 < 2 := by
    rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
  interval_cases ((m >>> i) &&& 1) <;> rfl

lemma shift_and_one_eq_testBit (m i : ℕ) : (((m >>> i) &&& 1) == 1) = m.testBit i := by
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  cases h : (m / 2 ^ i) % 2 == 1
  · simp [beq_eq_false_iff_ne.mp h]
  · simp [beq_iff_eq.mp h]

private lemma testBit_applyEPerm_go (m : ℕ) :
    ∀ (ep : List ℕ) (idx acc j : ℕ),
    (applyEPerm.go m idx ep acc).testBit j = true ↔
      acc.testBit j = true ∨ ∃ p : ℕ, ∃ hp : p < ep.length, ep[p] = j ∧ m.testBit (idx + p) = true := by
  intro ep
  induction ep with
  | nil =>
    intro idx acc j
    simp [applyEPerm.go]
  | cons target rest ih =>
    intro idx acc j
    unfold applyEPerm.go
    rw [shift_and_one_eq_testBit]
    split_ifs with hbit
    · rw [ih (idx + 1) (acc ||| (1 <<< target)) j]
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro ((hacc | ⟨hle, hsub⟩) | ⟨p, hp, heq, hmb⟩)
        · exact Or.inl hacc
        · have htj : target = j := by omega
          exact Or.inr ⟨0, Nat.zero_lt_succ _, htj, by simpa using hbit⟩
        · exact Or.inr ⟨p + 1, Nat.succ_lt_succ hp, heq, by rwa [show idx + (p + 1) = idx + 1 + p by omega]⟩
      · rintro (hacc | ⟨p, hp, heq, hmb⟩)
        · exact Or.inl (Or.inl hacc)
        · cases p with
          | zero =>
            simp only [List.getElem_cons_zero] at heq
            exact Or.inl (Or.inr ⟨by omega, by omega⟩)
          | succ p' =>
            simp only [List.getElem_cons_succ] at heq
            exact Or.inr ⟨p', Nat.lt_of_succ_lt_succ hp, heq, by rwa [show idx + 1 + p' = idx + (p' + 1) by omega]⟩
    · rw [ih (idx + 1) acc j]
      constructor
      · rintro (hacc | ⟨p, hp, heq, hmb⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨p + 1, Nat.succ_lt_succ hp, heq, by rwa [show idx + (p + 1) = idx + 1 + p by omega]⟩
      · rintro (hacc | ⟨p, hp, heq, hmb⟩)
        · exact Or.inl hacc
        · cases p with
          | zero =>
            simp only [Nat.add_zero] at hmb
            exact absurd hmb hbit
          | succ p' =>
            simp only [List.getElem_cons_succ] at heq
            exact Or.inr ⟨p', Nat.lt_of_succ_lt_succ hp, heq, by rwa [show idx + 1 + p' = idx + (p' + 1) by omega]⟩

lemma testBit_applyEPerm (ep : List ℕ) (m j : ℕ) :
    (applyEPerm ep m).testBit j = true ↔
      ∃ i, ∃ hi : i < ep.length, ep[i] = j ∧ m.testBit i = true := by
  have h := testBit_applyEPerm_go m ep 0 0 j
  simpa [applyEPerm] using h

lemma applyEPerm_lt {M : ℕ} {ep : List ℕ} (hb : ∀ x ∈ ep, x < M) (m : ℕ) :
    applyEPerm ep m < 2 ^ M := by
  refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
  by_contra h
  have ht : (applyEPerm ep m).testBit j = true := by cases h' : (applyEPerm ep m).testBit j <;> simp_all
  obtain ⟨i, hi, rfl, _⟩ := (testBit_applyEPerm ep m j).mp ht
  have := hb _ (List.getElem_mem hi)
  omega

lemma applyEPerm_comp {M : ℕ} {ep₁ ep₂ : List ℕ}
    (hl₂ : ep₂.length = M) (hb₁ : ∀ x ∈ ep₁, x < M) (m : ℕ) :
    applyEPerm ep₂ (applyEPerm ep₁ m) = applyEPerm (compEPerm ep₁ ep₂) m := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [testBit_applyEPerm, testBit_applyEPerm]
  constructor
  · rintro ⟨k, hk, hkj, hbit⟩
    obtain ⟨i, hi, hik, hmi⟩ := (testBit_applyEPerm ep₁ m k).mp hbit
    refine ⟨i, by simp [compEPerm, hi], ?_, hmi⟩
    simp only [compEPerm, List.getElem_map, hik]
    rw [List.getElem?_eq_getElem hk, Option.getD_some]
    exact hkj
  · rintro ⟨i, hi, hij, hmi⟩
    have hi₁ : i < ep₁.length := by simpa [compEPerm] using hi
    have hk : ep₁[i] < ep₂.length := by rw [hl₂]; exact hb₁ _ (List.getElem_mem hi₁)
    refine ⟨ep₁[i], hk, ?_, (testBit_applyEPerm ep₁ m ep₁[i]).mpr ⟨i, hi₁, rfl, hmi⟩⟩
    simp only [compEPerm, List.getElem_map] at hij
    rw [List.getElem?_eq_getElem hk, Option.getD_some] at hij
    exact hij

lemma exists_orbit_canon {M : ℕ} {eps : List (List ℕ)} (hne : eps ≠ [])
    (hclosed : eps.all (fun p => eps.all (fun q => (compEPerm p q) ∈ eps)) = true)
    (hvalid : ∀ ep ∈ eps, ep.length = M ∧ ∀ x ∈ ep, x < M) (m : ℕ) :
    ∃ ep₀ ∈ eps, applyEPerm ep₀ m < 2 ^ M ∧ isCanon eps (applyEPerm ep₀ m) = true := by
  have hne_fs : eps.toFinset.Nonempty := by
    cases eps with
    | nil => exact absurd rfl hne
    | cons a l => exact ⟨a, by simp⟩
  obtain ⟨ep₀, hep₀_fs, hmin⟩ := eps.toFinset.exists_min_image (fun ep => applyEPerm ep m) hne_fs
  have hep₀ : ep₀ ∈ eps := List.mem_toFinset.mp hep₀_fs
  refine ⟨ep₀, hep₀, applyEPerm_lt (hvalid ep₀ hep₀).2 m, ?_⟩
  rw [isCanon, List.all_eq_true]
  intro ep' hep'
  rw [decide_eq_true_eq]
  rw [applyEPerm_comp (hvalid ep' hep').1 (hvalid ep₀ hep₀).2 m]
  have hmem_comp : compEPerm ep₀ ep' ∈ eps := by
    rw [List.all_eq_true] at hclosed
    have h1 := hclosed ep₀ hep₀
    rw [List.all_eq_true] at h1
    exact of_decide_eq_true (h1 ep' hep')
  exact hmin (compEPerm ep₀ ep') (List.mem_toFinset.mpr hmem_comp)

def maskFinEdges {n : ℕ} (base : List (Fin n × Fin n)) (mask : ℕ) : List (Fin n × Fin n) :=
  let rec go : ℕ → List (Fin n × Fin n) → List (Fin n × Fin n)
    | _, [] => []
    | idx, e :: rest =>
      if (mask >>> idx) &&& 1 == 1 then e :: go (idx + 1) rest else go (idx + 1) rest
  go 0 base

private lemma maskFinEdges_go_map {n : ℕ} (mask : ℕ) :
    ∀ (base : List (Fin n × Fin n)) (idx : ℕ),
    (maskFinEdges.go mask idx base).map (fun p => (p.1.val, p.2.val)) =
      maskToEdges.go mask idx (base.map fun p => (p.1.val, p.2.val)) := by
  intro base
  induction base with
  | nil => intro idx; rfl
  | cons e rest ih =>
    intro idx
    simp only [maskFinEdges.go, List.map_cons, maskToEdges.go]
    split_ifs <;> simp [ih]

lemma maskFinEdges_map {n : ℕ} (base : List (Fin n × Fin n)) (mask : ℕ) :
    (maskFinEdges base mask).map (fun p => (p.1.val, p.2.val)) =
      maskToEdges (base.map fun p => (p.1.val, p.2.val)) mask :=
  maskFinEdges_go_map mask base 0

private lemma maskFinEdges_go_length_le {n : ℕ} (mask : ℕ) :
    ∀ (base : List (Fin n × Fin n)) (idx : ℕ),
    (maskFinEdges.go mask idx base).length ≤ base.length := by
  intro base
  induction base with
  | nil => intro idx; simp [maskFinEdges.go]
  | cons e rest ih =>
    intro idx
    simp only [maskFinEdges.go, List.length_cons]
    split_ifs
    · simp only [List.length_cons]; exact Nat.succ_le_succ (ih _)
    · exact Nat.le_succ_of_le (ih _)

lemma maskFinEdges_length_le {n : ℕ} (base : List (Fin n × Fin n)) (mask : ℕ) :
    (maskFinEdges base mask).length ≤ base.length :=
  maskFinEdges_go_length_le mask base 0

private lemma mem_maskFinEdges_go {n : ℕ} (mask : ℕ) :
    ∀ (base : List (Fin n × Fin n)) (idx : ℕ) (e : Fin n × Fin n),
    e ∈ maskFinEdges.go mask idx base ↔
      ∃ i, ∃ hi : i < base.length, base[i] = e ∧ mask.testBit (idx + i) = true := by
  intro base
  induction base with
  | nil => intro idx e; simp [maskFinEdges.go]
  | cons x rest ih =>
    intro idx e
    unfold maskFinEdges.go
    rw [shift_and_one_eq_testBit]
    split_ifs with hbit
    · rw [List.mem_cons, ih (idx + 1) e]
      constructor
      · rintro (rfl | ⟨i, hi, heq, hmb⟩)
        · exact ⟨0, Nat.zero_lt_succ _, rfl, by simpa using hbit⟩
        · exact ⟨i + 1, Nat.succ_lt_succ hi, heq, by rwa [show idx + (i + 1) = idx + 1 + i by omega]⟩
      · rintro ⟨i, hi, heq, hmb⟩
        cases i with
        | zero => exact Or.inl heq.symm
        | succ i' =>
          exact Or.inr ⟨i', Nat.lt_of_succ_lt_succ hi, heq, by rwa [show idx + 1 + i' = idx + (i' + 1) by omega]⟩
    · rw [ih (idx + 1) e]
      constructor
      · rintro ⟨i, hi, heq, hmb⟩
        exact ⟨i + 1, Nat.succ_lt_succ hi, heq, by rwa [show idx + (i + 1) = idx + 1 + i by omega]⟩
      · rintro ⟨i, hi, heq, hmb⟩
        cases i with
        | zero => simp only [Nat.add_zero] at hmb; exact absurd hmb hbit
        | succ i' =>
          exact ⟨i', Nat.lt_of_succ_lt_succ hi, heq, by rwa [show idx + 1 + i' = idx + (i' + 1) by omega]⟩

lemma mem_maskFinEdges {n : ℕ} (base : List (Fin n × Fin n)) (mask : ℕ) (e : Fin n × Fin n) :
    e ∈ maskFinEdges base mask ↔
      ∃ i, ∃ hi : i < base.length, base[i] = e ∧ mask.testBit i = true := by
  simpa [maskFinEdges] using mem_maskFinEdges_go mask base 0 e

private lemma maskFinEdges_go_sublist {n : ℕ} (mask : ℕ) :
    ∀ (base : List (Fin n × Fin n)) (idx : ℕ),
    (maskFinEdges.go mask idx base).Sublist base := by
  intro base
  induction base with
  | nil => intro idx; exact List.Sublist.slnil
  | cons x rest ih =>
    intro idx
    unfold maskFinEdges.go
    split_ifs
    · exact List.Sublist.cons_cons x (ih _)
    · exact List.Sublist.cons x (ih _)

lemma maskFinEdges_sublist {n : ℕ} (base : List (Fin n × Fin n)) (mask : ℕ) :
    (maskFinEdges base mask).Sublist base :=
  maskFinEdges_go_sublist mask base 0

lemma maskFinEdges_nodup_sym2 {n : ℕ} {base : List (Fin n × Fin n)}
    (hnd : (base.map toSym2).Nodup) (mask : ℕ) :
    ((maskFinEdges base mask).map toSym2).Nodup :=
  hnd.sublist ((maskFinEdges_sublist base mask).map toSym2)

def edgesToMask {n : ℕ} (base : List (Fin n × Fin n)) (E : Ed (Fin n)) : ℕ :=
  let rec go : ℕ → List (Fin n × Fin n) → ℕ → ℕ
    | _, [], acc => acc
    | idx, (u, v) :: rest, acc =>
      go (idx + 1) rest (if s(u, v) ∈ E then acc ||| (1 <<< idx) else acc)
  go 0 base 0

private lemma testBit_edgesToMask_go {n : ℕ} (E : Ed (Fin n)) :
    ∀ (base : List (Fin n × Fin n)) (idx acc j : ℕ),
    (edgesToMask.go E idx base acc).testBit j = true ↔
      acc.testBit j = true ∨
      ∃ p, ∃ hp : p < base.length, idx + p = j ∧ s((base[p]).1, (base[p]).2) ∈ E := by
  intro base
  induction base with
  | nil => intro idx acc j; simp [edgesToMask.go]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    intro idx acc j
    unfold edgesToMask.go
    split_ifs with hmem
    · rw [ih (idx + 1) (acc ||| (1 <<< idx)) j, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro ((hacc | ⟨hle, hsub⟩) | ⟨p, hp, heq, hme⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨0, Nat.zero_lt_succ _, by omega, hmem⟩
        · exact Or.inr ⟨p + 1, Nat.succ_lt_succ hp, by omega, hme⟩
      · rintro (hacc | ⟨p, hp, heq, hme⟩)
        · exact Or.inl (Or.inl hacc)
        · cases p with
          | zero => exact Or.inl (Or.inr ⟨by omega, by omega⟩)
          | succ p' => exact Or.inr ⟨p', Nat.lt_of_succ_lt_succ hp, by omega, hme⟩
    · rw [ih (idx + 1) acc j]
      constructor
      · rintro (hacc | ⟨p, hp, heq, hme⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨p + 1, Nat.succ_lt_succ hp, by omega, hme⟩
      · rintro (hacc | ⟨p, hp, heq, hme⟩)
        · exact Or.inl hacc
        · cases p with
          | zero => exact absurd hme hmem
          | succ p' => exact Or.inr ⟨p', Nat.lt_of_succ_lt_succ hp, by omega, hme⟩

lemma testBit_edgesToMask {n : ℕ} (base : List (Fin n × Fin n)) (E : Ed (Fin n)) (j : ℕ) :
    (edgesToMask base E).testBit j = true ↔
      ∃ hj : j < base.length, s((base[j]).1, (base[j]).2) ∈ E := by
  have h := testBit_edgesToMask_go E base 0 0 j
  simp only [edgesToMask, Nat.zero_testBit, Bool.false_eq_true, false_or, zero_add] at h ⊢
  rw [h]
  constructor
  · rintro ⟨p, hp, rfl, hme⟩; exact ⟨hp, hme⟩
  · rintro ⟨hj, hme⟩; exact ⟨j, hj, rfl, hme⟩

lemma edgesToMask_lt {n : ℕ} (base : List (Fin n × Fin n)) (E : Ed (Fin n)) :
    edgesToMask base E < 2 ^ base.length := by
  refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
  by_contra h
  have ht : (edgesToMask base E).testBit j = true := by
    cases h' : (edgesToMask base E).testBit j <;> simp_all
  obtain ⟨hjl, _⟩ := (testBit_edgesToMask base E j).mp ht
  omega

lemma listEd_maskFinEdges_edgesToMask {n : ℕ} {base : List (Fin n × Fin n)} {E : Ed (Fin n)}
    (hcov : ∀ e ∈ E, ∃ p ∈ base, s(p.1, p.2) = e) :
    listEd (maskFinEdges base (edgesToMask base E)) = E := by
  ext e
  simp only [listEd, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, hi, rfl, htb⟩ := (mem_maskFinEdges base _ p).mp hp
    exact ((testBit_edgesToMask base E i).mp htb).2
  · intro he
    obtain ⟨p, hp, rfl⟩ := hcov e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    refine ⟨base[i], (mem_maskFinEdges base _ _).mpr ⟨i, hi, rfl, ?_⟩, rfl⟩
    exact (testBit_edgesToMask base E i).mpr ⟨hi, he⟩

lemma sym2_perm_maskFinEdges_of_simple {n : ℕ} {base es : List (Fin n × Fin n)}
    (hnd_base : (base.map toSym2).Nodup)
    (hnd_es : (es.map toSym2).Nodup)
    (hcov : ∀ p ∈ es, ∃ q ∈ base, s(q.1, q.2) = s(p.1, p.2)) :
    (es.map toSym2).Perm ((maskFinEdges base (edgesToMask base (listEd es))).map toSym2) := by
  have hcovE : ∀ e ∈ listEd es, ∃ q ∈ base, s(q.1, q.2) = e := by
    intro e he
    simp only [listEd, List.mem_toFinset, List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he
    exact hcov p hp
  have hEd : listEd (maskFinEdges base (edgesToMask base (listEd es))) = listEd es :=
    listEd_maskFinEdges_edgesToMask hcovE
  rw [List.perm_ext_iff_of_nodup hnd_es (maskFinEdges_nodup_sym2 hnd_base _)]
  intro e
  have h1 : e ∈ es.map toSym2 ↔ e ∈ listEd es := by simp [listEd, toSym2]
  have h2 : e ∈ (maskFinEdges base (edgesToMask base (listEd es))).map toSym2 ↔
      e ∈ listEd (maskFinEdges base (edgesToMask base (listEd es))) := by simp [listEd, toSym2]
  rw [h1, h2, hEd]

/-! ### Part 3: `reachPair` soundness (`CE → reachPair = true`) and `degInList` -/

end RC.Hub.Seven
