import HubSevenLeaf

noncomputable section
open Finset
namespace RC.Hub.Seven
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub RC.Hub.Base

/-! ### Part 3: Exact soundness of `dfs4` / `check4` (`Fin 7`) and `dfs3` / `check3` (`Fin 5`) -/

def colorAt7 (a0 a1 a2 a3 a4 a5 a6 : ℕ) (x : Fin 7) : ℕ :=
  match x.val with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | _ => a6

def ValidColor7 (A : Ed (Fin 7)) (a0 a1 a2 a3 a4 a5 a6 accA : ℕ) : Prop :=
  (∀ x y : Fin 7, colorAt7 a0 a1 a2 a3 a4 a5 a6 x = colorAt7 a0 a1 a2 a3 a4 a5 a6 y ↔ CE x y A) ∧
  accA = CC A

lemma ValidColor7_empty : ValidColor7 (∅ : Ed (Fin 7)) 0 1 2 3 4 5 6 7 := by
  constructor
  · intro x y
    have hc : ∀ z : Fin 7, colorAt7 0 1 2 3 4 5 6 z = z.val := by
      intro z; fin_cases z <;> rfl
    rw [hc x, hc y]
    constructor
    · intro h; have : x = y := Fin.ext h; subst this; exact SimpleGraph.Reachable.rfl
    · intro h; exact congrArg Fin.val (walk_const id (fun _ _ hm => by simp at hm) h)
  · have : Nat.card (spanningGraph (∅ : Ed (Fin 7))).ConnectedComponent = Nat.card (Fin 7) :=
      (Nat.card_congr (Equiv.ofBijective (spanningGraph (∅ : Ed (Fin 7))).connectedComponentMk
        ⟨fun x y h => walk_const id (fun _ _ hm => by simp at hm) (SimpleGraph.ConnectedComponent.exact h),
         components_onto ∅⟩)).symm
    simpa [CC, Nat.card_eq_fintype_card] using this.symm

lemma ValidColor7_merge {A : Ed (Fin 7)} {a0 a1 a2 a3 a4 a5 a6 accA : ℕ}
    (hV : ValidColor7 A a0 a1 a2 a3 a4 a5 a6 accA) (u v : Fin 7) :
    let cua := colorAt7 a0 a1 a2 a3 a4 a5 a6 u
    let cva := colorAt7 a0 a1 a2 a3 a4 a5 a6 v
    (cua = cva → ValidColor7 (insert s(u, v) A) a0 a1 a2 a3 a4 a5 a6 accA) ∧
    (cua ≠ cva → ValidColor7 (insert s(u, v) A)
      (if a0 == cva then cua else a0) (if a1 == cva then cua else a1)
      (if a2 == cva then cua else a2) (if a3 == cva then cua else a3)
      (if a4 == cva then cua else a4) (if a5 == cva then cua else a5)
      (if a6 == cva then cua else a6) (accA - 1)) := by
  dsimp only
  set cua := colorAt7 a0 a1 a2 a3 a4 a5 a6 u
  set cva := colorAt7 a0 a1 a2 a3 a4 a5 a6 v
  constructor
  · intro heq
    have huv : CE u v A := (hV.1 u v).mp heq
    refine ⟨fun x y => ?_, ?_⟩
    · rw [conn_add_edge, ← hV.1 x y]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨hx, hy⟩ | ⟨hx, hy⟩)
        · exact h
        · exact ((hV.1 x y).mpr (hx.trans (huv.trans hy.symm)))
        · exact ((hV.1 x y).mpr (hx.trans (huv.symm.trans hy.symm)))
    · have hc := count_insert A u v
      rw [if_pos huv, add_zero] at hc
      rw [hV.2, hc]
  · intro hne
    have hnuv : ¬ CE u v A := fun hc => hne ((hV.1 u v).mpr hc)
    have hcol : ∀ z : Fin 7,
        colorAt7 (if a0 == cva then cua else a0) (if a1 == cva then cua else a1)
          (if a2 == cva then cua else a2) (if a3 == cva then cua else a3)
          (if a4 == cva then cua else a4) (if a5 == cva then cua else a5)
          (if a6 == cva then cua else a6) z =
        if colorAt7 a0 a1 a2 a3 a4 a5 a6 z = cva then cua else colorAt7 a0 a1 a2 a3 a4 a5 a6 z := by
      intro z; fin_cases z <;> simp [colorAt7]
    refine ⟨fun x y => ?_, ?_⟩
    · rw [hcol x, hcol y, conn_add_edge, ← hV.1 x y, ← hV.1 x u, ← hV.1 y v, ← hV.1 x v, ← hV.1 y u]
      exact merge_class _ _ _ _
    · have hc := count_insert A u v
      rw [if_neg hnuv] at hc
      rw [hV.2]
      omega

set_option maxHeartbeats 600000 in
lemma dfs4_spec (es : List (Fin 7 × Fin 7)) :
    ∀ (A B : Ed (Fin 7)) (a0 a1 a2 a3 a4 a5 a6 accA b0 b1 b2 b3 b4 b5 b6 accB : ℕ) (f : ℕ → ℤ),
    ValidColor7 A a0 a1 a2 a3 a4 a5 a6 accA →
    ValidColor7 B b0 b1 b2 b3 b4 b5 b6 accB →
    (∀ k < 15, |f k| + (2 : ℤ) ^ es.length < 32768) →
    dfs4 (es.map fun p => (p.1.val, p.2.val)) a0 a1 a2 a3 a4 a5 a6 accA
      b0 b1 b2 b3 b4 b5 b6 accB (packPoly f) =
    packPoly (fun k => f k + C_acc 0 1 2 3 k es A B) := by
  induction es with
  | nil =>
    intro A B a0 a1 a2 a3 a4 a5 a6 accA b0 b1 b2 b3 b4 b5 b6 accB f hVA hVB hf
    simp only [List.map_nil, dfs4]
    have hab1 : (a0 == a1) = decide (CE (0 : Fin 7) 1 A) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, decide_eq_true_eq]
      exact hVA.1 0 1
    have hcd1 : (a2 == a3) = decide (CE (2 : Fin 7) 3 A) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, decide_eq_true_eq]
      exact hVA.1 2 3
    have hab2 : (b0 == b1) = decide (CE (0 : Fin 7) 1 B) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, decide_eq_true_eq]
      exact hVB.1 0 1
    have hcd2 : (b2 == b3) = decide (CE (2 : Fin 7) 3 B) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, decide_eq_true_eq]
      exact hVB.1 2 3
    have hklt : accA + accB < 15 := by
      have hA := count_bound A; have hB := count_bound B
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hA hB
      rw [hVA.2, hVB.2]; omega
    have hfb : ∀ k < 15, -32768 ≤ f k ∧ f k < 32768 := by
      intro k hk
      have h0 := hf k hk
      simp only [List.length_nil,pow_zero] at h0
      have hh : |f k| < 32767 := by omega
      rw [abs_lt] at hh
      omega
    have hfs : -32768 ≤ f (accA + accB) - 1 := by
      have h0 := hf (accA + accB) hklt
      simp only [List.length_nil,pow_zero] at h0
      have hh : |f (accA + accB)| < 32767 := by omega
      rw [abs_lt] at hh
      omega
    rw [hab1, hcd1, hab2, hcd2]
    simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
      decide_eq_false_iff_not,and_assoc,C_acc,splitSign,← hVA.2,← hVB.2]
    exact terminal_update f (accA + accB) _ _ hklt hfb hfs
  | cons p rest ih =>
    intro A B a0 a1 a2 a3 a4 a5 a6 accA b0 b1 b2 b3 b4 b5 b6 accB f hVA hVB hf
    rcases p with ⟨u, v⟩
    simp only [List.map_cons, dfs4]
    have hab1 : (a0 == a1) = decide (CE (0 : Fin 7) 1 A) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, decide_eq_true_eq]
      exact hVA.1 0 1
    have hcd1 : (a2 == a3) = decide (CE (2 : Fin 7) 3 A) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, decide_eq_true_eq]
      exact hVA.1 2 3
    have hab2 : (b0 == b1) = decide (CE (0 : Fin 7) 1 B) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, decide_eq_true_eq]
      exact hVB.1 0 1
    have hcd2 : (b2 == b3) = decide (CE (2 : Fin 7) 3 B) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, decide_eq_true_eq]
      exact hVB.1 2 3
    split
    · rename_i hprune
      have hpr : (CE (0 : Fin 7) 1 A ∧ CE (0 : Fin 7) 1 B) ∨ (CE (2 : Fin 7) 3 A ∧ CE (2 : Fin 7) 3 B) := by
        rw [hab1, hcd1, hab2, hcd2] at hprune
        simpa [Bool.or_eq_true, Bool.and_eq_true] using hprune
      refine packPoly_congr fun k _ => ?_
      rw [C_acc_pruned 0 1 2 3 k ((u, v) :: rest) A B hpr, add_zero]
    · have hf1 : ∀ k < 15, |f k| + (2 : ℤ) ^ rest.length < 32768 := by
        intro k hk
        have hlt := hf k hk
        simp only [List.length_cons, pow_succ] at hlt
        have hp : (0 : ℤ) < 2 ^ rest.length := by positivity
        linarith
      have hA_step :
          (if colorAt7 a0 a1 a2 a3 a4 a5 a6 u == colorAt7 a0 a1 a2 a3 a4 a5 a6 v then
             dfs4 (rest.map fun p => (p.1.val, p.2.val)) a0 a1 a2 a3 a4 a5 a6 accA
               b0 b1 b2 b3 b4 b5 b6 accB (packPoly f)
           else
             dfs4 (rest.map fun p => (p.1.val, p.2.val))
               (if a0 == colorAt7 a0 a1 a2 a3 a4 a5 a6 v then colorAt7 a0 a1 a2 a3 a4 a5 a6 u else a0)
               (if a1 == colorAt7 a0 a1 a2 a3 a4 a5 a6 v then colorAt7 a0 a1 a2 a3 a4 a5 a6 u else a1)
               (if a2 == colorAt7 a0 a1 a2 a3 a4 a5 a6 v then colorAt7 a0 a1 a2 a3 a4 a5 a6 u else a2)
               (if a3 == colorAt7 a0 a1 a2 a3 a4 a5 a6 v then colorAt7 a0 a1 a2 a3 a4 a5 a6 u else a3)
               (if a4 == colorAt7 a0 a1 a2 a3 a4 a5 a6 v then colorAt7 a0 a1 a2 a3 a4 a5 a6 u else a4)
               (if a5 == colorAt7 a0 a1 a2 a3 a4 a5 a6 v then colorAt7 a0 a1 a2 a3 a4 a5 a6 u else a5)
               (if a6 == colorAt7 a0 a1 a2 a3 a4 a5 a6 v then colorAt7 a0 a1 a2 a3 a4 a5 a6 u else a6)
               (accA - 1) b0 b1 b2 b3 b4 b5 b6 accB (packPoly f)) =
          packPoly (fun k => f k + C_acc 0 1 2 3 k rest (insert s(u, v) A) B) := by
        obtain ⟨hm1, hm2⟩ := ValidColor7_merge hVA u v
        split <;> rename_i heq
        · exact ih (insert s(u, v) A) B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f (hm1 (beq_iff_eq.mp heq)) hVB hf1
        · exact ih (insert s(u, v) A) B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f (hm2 (by simpa using heq)) hVB hf1
      let g : ℕ → ℤ := fun k => f k + C_acc 0 1 2 3 k rest (insert s(u, v) A) B
      have hg : ∀ k < 15, |g k| + (2 : ℤ) ^ rest.length < 32768 := by
        intro k hk
        have hlt := hf k hk
        simp only [List.length_cons, pow_succ] at hlt
        have habs := C_acc_abs_le 0 1 2 3 k rest (insert s(u, v) A) B
        have htri : |g k| ≤ |f k| + |C_acc 0 1 2 3 k rest (insert s(u, v) A) B| := abs_add_le _ _
        linarith
      have hB_step :
          (if colorAt7 b0 b1 b2 b3 b4 b5 b6 u == colorAt7 b0 b1 b2 b3 b4 b5 b6 v then
             dfs4 (rest.map fun p => (p.1.val, p.2.val)) a0 a1 a2 a3 a4 a5 a6 accA
               b0 b1 b2 b3 b4 b5 b6 accB (packPoly g)
           else
             dfs4 (rest.map fun p => (p.1.val, p.2.val)) a0 a1 a2 a3 a4 a5 a6 accA
               (if b0 == colorAt7 b0 b1 b2 b3 b4 b5 b6 v then colorAt7 b0 b1 b2 b3 b4 b5 b6 u else b0)
               (if b1 == colorAt7 b0 b1 b2 b3 b4 b5 b6 v then colorAt7 b0 b1 b2 b3 b4 b5 b6 u else b1)
               (if b2 == colorAt7 b0 b1 b2 b3 b4 b5 b6 v then colorAt7 b0 b1 b2 b3 b4 b5 b6 u else b2)
               (if b3 == colorAt7 b0 b1 b2 b3 b4 b5 b6 v then colorAt7 b0 b1 b2 b3 b4 b5 b6 u else b3)
               (if b4 == colorAt7 b0 b1 b2 b3 b4 b5 b6 v then colorAt7 b0 b1 b2 b3 b4 b5 b6 u else b4)
               (if b5 == colorAt7 b0 b1 b2 b3 b4 b5 b6 v then colorAt7 b0 b1 b2 b3 b4 b5 b6 u else b5)
               (if b6 == colorAt7 b0 b1 b2 b3 b4 b5 b6 v then colorAt7 b0 b1 b2 b3 b4 b5 b6 u else b6)
               (accB - 1) (packPoly g)) =
          packPoly (fun k => g k + C_acc 0 1 2 3 k rest A (insert s(u, v) B)) := by
        obtain ⟨hm1, hm2⟩ := ValidColor7_merge hVB u v
        split <;> rename_i heq
        · exact ih A (insert s(u, v) B) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g hVA (hm1 (beq_iff_eq.mp heq)) hg
        · exact ih A (insert s(u, v) B) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g hVA (hm2 (by simpa using heq)) hg
      change (if colorAt7 b0 b1 b2 b3 b4 b5 b6 u == colorAt7 b0 b1 b2 b3 b4 b5 b6 v then
                dfs4 (rest.map fun p => (p.1.val, p.2.val)) a0 a1 a2 a3 a4 a5 a6 accA
                  b0 b1 b2 b3 b4 b5 b6 accB _
              else _) = _
      erw [hA_step, hB_step]
      refine packPoly_congr fun k _ => ?_
      simp only [g, C_acc, add_assoc]

theorem check4_sound (es : List (Fin 7 × Fin 7)) (hlen : es.length ≤ 15)
    (hnl : ∀ p ∈ es, p.1 ≠ p.2)
    (hok : check4 (es.map fun p => (p.1.val, p.2.val)) = true) :
    ∀ k, 0 ≤ C_list 0 1 2 3 es k := by
  cases es with
  | nil =>
    intro k
    have : C_list (0 : Fin 7) 1 2 3 [] k = 0 := by
      have h01 : ¬ CE (0 : Fin 7) 1 ∅ := fun h => by
        have := walk_const id (fun _ _ hm => by simp at hm) h; exact absurd this (by decide)
      simp [C_list, C_acc, splitSign, h01]
    rw [this]
  | cons p rest =>
    rcases p with ⟨u, v⟩
    have huv : u ≠ v := hnl (u, v) List.mem_cons_self
    have hrest : rest.length ≤ 14 := by simp at hlen; omega
    have hVA : ValidColor7 {s(u, v)}
        (if 0 == v.val then u.val else 0) (if 1 == v.val then u.val else 1)
        (if 2 == v.val then u.val else 2) (if 3 == v.val then u.val else 3)
        (if 4 == v.val then u.val else 4) (if 5 == v.val then u.val else 5)
        (if 6 == v.val then u.val else 6) 6 := by
      have hm := (ValidColor7_merge ValidColor7_empty u v).2
      have hcu : colorAt7 0 1 2 3 4 5 6 u = u.val := by fin_cases u <;> rfl
      have hcv : colorAt7 0 1 2 3 4 5 6 v = v.val := by fin_cases v <;> rfl
      rw [hcu, hcv] at hm
      exact hm (fun heq => huv (Fin.ext heq))
    have hpow : (2 : ℤ) ^ rest.length < 32768 := by
      calc (2 : ℤ) ^ rest.length ≤ 2 ^ 14 := pow_le_pow_right₀ (by norm_num) hrest
        _ < 32768 := by norm_num
    have hdfs := dfs4_spec rest {s(u, v)} ∅ _ _ _ _ _ _ _ _ 0 1 2 3 4 5 6 7 (fun _ => 0)
      hVA ValidColor7_empty (fun k _ => by simpa using hpow)
    rw [packPoly_zero] at hdfs
    simp only [List.map_cons, check4] at hok
    rw [hdfs] at hok
    have hbounds : ∀ k < 15, -32768 ≤ C_acc 0 1 2 3 k rest {s(u, v)} ∅ ∧
        C_acc 0 1 2 3 k rest {s(u, v)} ∅ < 32768 := by
      intro k _
      have ha := C_acc_abs_le 0 1 2 3 k rest {s(u, v)} ∅
      rw [abs_le] at ha
      omega
    have hpos := packPoly_lane_nonneg (f := fun k => 0 + C_acc 0 1 2 3 k rest {s(u, v)} ∅)
      (fun k hk => by simpa using hbounds k hk) hok
    intro k
    rw [C_list_cons_symm]
    by_cases hk : k < 15
    · have := hpos k hk; linarith
    · rw [C_acc_eq_zero_of_gt 0 1 2 3 (by omega) rest {s(u, v)} ∅]; norm_num

end RC.Hub.Seven
