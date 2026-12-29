import HubStrongCore

/-!
Strengthen the four-arm core equivalence at fixed q ∈ (0, 1) to `UltraCore`:
1. Connectedness / irrelevant components:
   - Unreachable same-pair marks or separated pairs give covariance 0.
   - Components disconnected from all four marks factor out strictly.
2. Cut-vertex / 1-separator elimination (ALL cut-vertices eliminated!):
   - Side with 0 strictly internal marks factors out and is deleted.
   - Side with 1 strictly internal mark either gives covariance ≥ 0 (if the
     cut vertex is marked, via 3-point correlation or pair separation) or
     strictly shrinks the graph by moving that mark onto the cut vertex.
   - Side with 2 strictly internal marks gives either covariance 0 (same-pair
     split) or covariance ≥ 0 (cross-pair split, via 3-point correlation on
     each side).
3. Two-terminal unmarked subgraph reduction:
   - Any subgraph E₂ meeting E₁ only at two distinct vertices {u, v} with no
     marks in T \ {u, v} is replaced by at most the single edge s(u, v) with
     positive effective weight z_eff = M₁ / M₀ (or deleted if M₁ = 0).

Together with `NoMarkEdges` and `NoCenter`, these automatically imply
`UnmarkedDeg3` (hence `StrongCore`) and `MarksDeg2`.
-/

noncomputable section
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

section Helpers
variable {V : Type*} [Finite V]

lemma baseLaw_cov_eq (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) :
    (baseLaw E z q a).cov =
      μ E z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A) * Z E z q ∅ -
      μ E z q ∅ (CE (a 0) (a 1)) * μ E z q ∅ (CE (a 2) (a 3)) := by
  unfold baseLaw
  rw [Law.cov_eq, readLaw_Z, readLaw_X, readLaw_Y]
  rfl

lemma μ_nonneg (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (I : Ed V) (X : Event V)
    (hq : 0 < q) (hz : ∀ e ∈ E, 0 ≤ z e) :
    0 ≤ μ E z q I X := by
  refine sum_nonneg fun A hA => mul_nonneg ?_ (prod_nonneg fun e he => hz e (mem_powerset.mp hA he))
  by_cases hX : X (I ∪ A)
  · rw [if_pos hX]; exact pow_nonneg hq.le _
  · rw [if_neg hX]

lemma Z_pos (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (I : Ed V)
    (hq : 0 < q) (hz : ∀ e ∈ E, 0 ≤ z e) :
    0 < Z E z q I := by
  have hmem : (∅ : Ed V) ∈ E.powerset := mem_powerset.mpr (empty_subset _)
  have hterm : 0 < q ^ CC (I ∪ ∅) * ∏ e ∈ (∅ : Ed V), z e := by
    simp only [prod_empty, mul_one]
    exact pow_pos hq _
  have hle : q ^ CC (I ∪ ∅) * ∏ e ∈ (∅ : Ed V), z e ≤ Z E z q I := by
    unfold Z μ
    simp only [if_true]
    exact single_le_sum (f := fun A => q ^ CC (I ∪ A) * ∏ e ∈ A, z e)
      (fun A hA => mul_nonneg (pow_nonneg hq.le _)
        (prod_nonneg fun e he => hz e (mem_powerset.mp hA he))) hmem
  exact lt_of_lt_of_le hterm hle

lemma three_point_cov_nonneg (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v x y : V)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E, 0 ≤ z e) :
    μ E z q ∅ (CE v x) * μ E z q ∅ (CE v y) ≤
      μ E z q ∅ (fun A => CE v x A ∧ CE v y A) * Z E z q ∅ := by
  have hb := (incident_bounds E z q ∅ v x y hq hq' hz).2.1
  let w := readLaw E z q ∅ v x v y
  have hW : 0 ≤ w.W := μ_nonneg E z q ∅ (fun F => CE v x F ∧ CE v y F) hq hz
  have hU : 0 ≤ w.U := μ_nonneg E z q ∅ (fun F => CE v x F ∧ ¬ CE v y F) hq hz
  have hJ : 0 ≤ w.J := μ_nonneg E z q ∅ (Jump v x v y) hq hz
  have hcov : 0 ≤ w.cov := by
    have : 0 ≤ w.cov - (w.W + w.U) * w.J := hb
    nlinarith
  rw [Law.cov_eq, readLaw_Z, readLaw_X, readLaw_Y] at hcov
  exact sub_nonneg.mp hcov

lemma μ_eq_zero_of_forall_not (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (X : Event V)
    (h : ∀ A ⊆ E, ¬ X A) :
    μ E z q ∅ X = 0 := by
  unfold μ
  refine sum_eq_zero fun A hA => ?_
  simp [h A (mem_powerset.mp hA)]

lemma μ_congr_event (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (I : Ed V) {X Y : Event V}
    (h : ∀ A ⊆ E, X (I ∪ A) ↔ Y (I ∪ A)) :
    μ E z q I X = μ E z q I Y := by
  unfold μ
  refine sum_congr rfl fun A hA => ?_
  simp [h A (mem_powerset.mp hA)]

lemma cov_nonneg_of_scale (E₁ E₂ : Ed V) (z₁ z₂ : Sym2 V → ℝ) (q c : ℝ) (a : Quad V)
    (h : ∀ X : Event V, Watches a X → μ E₁ z₁ q ∅ X = c * μ E₂ z₂ q ∅ X)
    (hc : 0 ≤ (baseLaw E₂ z₂ q a).cov) :
    0 ≤ (baseLaw E₁ z₁ q a).cov := by
  let f (P : Prop → Prop → Prop) := fun A : Ed V => P (CE (a 0) (a 1) A) (CE (a 2) (a 3) A)
  have hw (P : Prop → Prop → Prop) : Watches a (f P) :=
    fun _ _ he hf => iff_of_eq (congrArg₂ P (propext he) (propext hf))
  have hcov : (baseLaw E₁ z₁ q a).cov = c ^ 2 * (baseLaw E₂ z₂ q a).cov := by
    rw [baseLaw_cov_eq, baseLaw_cov_eq]
    have hZ : Z E₁ z₁ q ∅ = c * Z E₂ z₂ q ∅ := by
      have := h (f fun _ _ => True) (hw fun _ _ => True)
      simpa only [f, μ, Z, empty_union, if_true] using this
    rw [hZ,
        h (f fun x y => x ∧ y) (hw fun x y => x ∧ y),
        h (f fun x _ => x) (hw fun x _ => x),
        h (f fun _ y => y) (hw fun _ y => y)]
    change c * μ E₂ z₂ q ∅ (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A) * (c * Z E₂ z₂ q ∅) -
      c * μ E₂ z₂ q ∅ (CE (a 0) (a 1)) * (c * μ E₂ z₂ q ∅ (CE (a 2) (a 3))) = _
    ring
  rw [hcov]
  exact mul_nonneg (sq_nonneg c) hc

lemma cov_zero_of_unreach_01 (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (h : ¬ CE (a 0) (a 1) E) :
    (baseLaw E z q a).cov = 0 := by
  rw [baseLaw_cov_eq]
  have h1 : μ E z q ∅ (CE (a 0) (a 1)) = 0 :=
    μ_eq_zero_of_forall_not E z q _ fun A hA hc => h (inc_conn hA hc)
  have h2 : μ E z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A) = 0 :=
    μ_eq_zero_of_forall_not E z q _ fun A hA hc => h (inc_conn hA hc.1)
  rw [h1, h2]
  ring

lemma cov_zero_of_unreach_23 (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (h : ¬ CE (a 2) (a 3) E) :
    (baseLaw E z q a).cov = 0 := by
  rw [baseLaw_cov_eq]
  have h1 : μ E z q ∅ (CE (a 2) (a 3)) = 0 :=
    μ_eq_zero_of_forall_not E z q _ fun A hA hc => h (inc_conn hA hc)
  have h2 : μ E z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A) = 0 :=
    μ_eq_zero_of_forall_not E z q _ fun A hA hc => h (inc_conn hA hc.2)
  rw [h1, h2]
  ring

lemma μ_insert_disj_prod (E₁ E₂ : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (hd : Disjoint E₁ E₂) (k : ℕ)
    (X : Event V) (P₁ P₂ : Event V)
    (hcc : ∀ A₁ ⊆ E₁, ∀ A₂ ⊆ E₂, CC (A₁ ∪ A₂) + k = CC A₁ + CC A₂)
    (hX : ∀ A₁ ⊆ E₁, ∀ A₂ ⊆ E₂, X (A₁ ∪ A₂) ↔ P₁ A₁ ∧ P₂ A₂) :
    q ^ k * μ (E₁ ∪ E₂) z q ∅ X = μ E₁ z q ∅ P₁ * μ E₂ z q ∅ P₂ := by
  simp only [μ, empty_union]
  rw [separate_sum hd, mul_sum, sum_mul]
  refine sum_congr rfl fun A₁ hA₁ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun A₂ hA₂ => ?_
  have hA₁' := mem_powerset.mp hA₁
  have hA₂' := mem_powerset.mp hA₂
  have hdA : Disjoint A₁ A₂ := hd.mono hA₁' hA₂'
  rw [prod_union hdA, hX A₁ hA₁' A₂ hA₂']
  have hpow : q ^ k * q ^ CC (A₁ ∪ A₂) = q ^ CC A₁ * q ^ CC A₂ := by
    rw [← pow_add, add_comm k, hcc A₁ hA₁' A₂ hA₂', pow_add]
  by_cases hp1 : P₁ A₁ <;> by_cases hp2 : P₂ A₂ <;> simp only [hp1, hp2, and_self, and_false,
    false_and, if_true, if_false, zero_mul, mul_zero]
  linear_combination (∏ e ∈ A₁, z e) * (∏ e ∈ A₂, z e) * hpow

lemma baseLaw_cov_eq_zero_of_unmarked_swap (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (h : 0 ≤ (baseLaw E z q a).cov) :
    0 ≤ (baseLaw E z q ![a 1, a 0, a 2, a 3]).cov := by
  rwa [baseLaw_cov_swap01]

lemma baseLaw_cov_swap0123 (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) :
    (baseLaw E z q ![a 1, a 0, a 3, a 2]).cov = (baseLaw E z q a).cov := by
  have heq : (![a 1, a 0, a 3, a 2] : Quad V) =
      ![(![a 1, a 0, a 2, a 3] : Quad V) 0, (![a 1, a 0, a 2, a 3] : Quad V) 1,
        (![a 1, a 0, a 2, a 3] : Quad V) 3, (![a 1, a 0, a 2, a 3] : Quad V) 2] := by
    funext k; fin_cases k <;> rfl
  rw [heq, baseLaw_cov_swap23, baseLaw_cov_swap01]

lemma baseLaw_cov_swapPairs_23 (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) :
    (baseLaw E z q ![a 2, a 3, a 1, a 0]).cov = (baseLaw E z q a).cov := by
  have heq : (![a 2, a 3, a 1, a 0] : Quad V) =
      ![(![a 2, a 3, a 0, a 1] : Quad V) 0, (![a 2, a 3, a 0, a 1] : Quad V) 1,
        (![a 2, a 3, a 0, a 1] : Quad V) 3, (![a 2, a 3, a 0, a 1] : Quad V) 2] := by
    funext k; fin_cases k <;> rfl
  rw [heq, baseLaw_cov_swap23, baseLaw_cov_swapPairs]

omit [Finite V] in
lemma edge_endpoints_of_not_in_edge (E : Ed V) (S _T : Finset V)
    (h : ∀ x y, s(x, y) ∈ E → x ∈ S ∧ y ∈ S)
    {e : Sym2 V} (he : e ∈ E) {x : V} (hx : x ∈ e) : x ∈ S := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact (h x v he).1
    · exact (h u x he).2

omit [Finite V] in
lemma split_edges_by_cut (E : Ed V) (S T : Finset V)
    (hcov : ∀ x y, s(x, y) ∈ E → (x ∈ S ∧ y ∈ S) ∨ (x ∈ T ∧ y ∈ T)) :
    let E₁ := E.filter fun e => ∀ x ∈ e, x ∈ S
    let E₂ := E \ E₁
    E₁ ∪ E₂ = E ∧ Disjoint E₁ E₂ ∧
      (∀ x y, s(x, y) ∈ E₁ → x ∈ S ∧ y ∈ S) ∧
      (∀ x y, s(x, y) ∈ E₂ → x ∈ T ∧ y ∈ T) := by
  intro E₁ E₂
  refine ⟨union_sdiff_of_subset (filter_subset _ _), disjoint_sdiff, ?_, ?_⟩
  · intro x y h
    have hc := (mem_filter.mp h).2
    exact ⟨hc x (by simp), hc y (by simp)⟩
  · intro x y h
    have hE := (mem_sdiff.mp h).1
    have hnot := (mem_sdiff.mp h).2
    rcases hcov x y hE with hs | ht
    · exfalso; apply hnot
      refine mem_filter.mpr ⟨hE, fun z hz => ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hs.1
      · exact hs.2
    · exact ht

lemma card_compl_le_CC {V : Type*} [Fintype V] (A : Ed V) (S : Finset V)
    (ha : ∀ x y, s(x, y) ∈ A → x ∈ S ∧ y ∈ S) :
    Sᶜ.card ≤ CC A := by
  have h := isolated_count ha
  omega

lemma image_univ_card_eq_CC {V : Type*} [Fintype V] (A : Ed V) :
    (univ.image (spanningGraph A).connectedComponentMk).card = CC A := by
  let : Fintype (spanningGraph A).ConnectedComponent := Fintype.ofFinite _
  rw [image_univ_of_surjective (components_onto A), card_univ]
  exact Nat.card_eq_fintype_card.symm

end Helpers

section ZeroSep
variable {V : Type*} [Fintype V]

lemma count_zero_sep {S T : Finset V} (hU : S ∪ T = univ) (hd : Disjoint S T)
    {A₁ A₂ : Ed V}
    (ha : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x, y) ∈ A₂ → x ∈ T ∧ y ∈ T) :
    CC (A₁ ∪ A₂) + Nat.card V = CC A₁ + CC A₂ := by
  have h0 := disjoint_count hd ha hb
  rw [hU, compl_univ, card_empty, Nat.sub_zero] at h0
  have h1 := card_compl_le_CC A₁ S ha
  have h2 := card_compl_le_CC A₂ T hb
  have hST : S.card + T.card = Nat.card V := by
    rw [← card_union_of_disjoint hd, hU, card_univ, Nat.card_eq_fintype_card]
  have hSc : Sᶜ.card + S.card = Nat.card V := by
    rw [card_compl, Nat.card_eq_fintype_card]
    have := card_le_univ S; omega
  have hTc : Tᶜ.card + T.card = Nat.card V := by
    rw [card_compl, Nat.card_eq_fintype_card]
    have := card_le_univ T; omega
  omega

omit [Fintype V] in
lemma reach_zero_sep_S {S T : Finset V} (hd : Disjoint S T)
    {A₁ A₂ : Ed V}
    (ha : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x, y) ∈ A₂ → x ∈ T ∧ y ∈ T)
    {x y : V} (hx : x ∈ S) (_hy : y ∈ S) :
    CE x y (A₁ ∪ A₂) ↔ CE x y A₁ := by
  have hb' (u v) (h : s(u, v) ∈ A₂) : u ∉ S ∧ v ∉ S :=
    ⟨fun g => Finset.disjoint_left.mp hd g (hb _ _ h).1,
     fun g => Finset.disjoint_left.mp hd g (hb _ _ h).2⟩
  exact ⟨fun h => (side_reach ha hb' hx h).2, inc_conn subset_union_left⟩

omit [Fintype V] in
lemma reach_zero_sep_T {S T : Finset V} (hd : Disjoint S T)
    {A₁ A₂ : Ed V}
    (ha : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x, y) ∈ A₂ → x ∈ T ∧ y ∈ T)
    {x y : V} (hx : x ∈ T) (hy : y ∈ T) :
    CE x y (A₁ ∪ A₂) ↔ CE x y A₂ := by
  rw [union_comm]
  exact reach_zero_sep_S hd.symm hb ha hx hy

theorem cov_zero_of_zero_sep_pairs (E E₁ E₂ : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (S T : Finset V) (hU : S ∪ T = univ) (hdST : Disjoint S T)
    (hE : E₁ ∪ E₂ = E) (hdE : Disjoint E₁ E₂)
    (h1 : ∀ x y, s(x, y) ∈ E₁ → x ∈ S ∧ y ∈ S)
    (h2 : ∀ x y, s(x, y) ∈ E₂ → x ∈ T ∧ y ∈ T)
    (ha0 : a 0 ∈ S) (ha1 : a 1 ∈ S) (ha2 : a 2 ∈ T) (ha3 : a 3 ∈ T)
    (hq : 0 < q) :
    (baseLaw E z q a).cov = 0 := by
  have hsub1 (A₁ : Ed V) (hA₁ : A₁ ⊆ E₁) : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S :=
    fun x y h => h1 x y (hA₁ h)
  have hsub2 (A₂ : Ed V) (hA₂ : A₂ ⊆ E₂) : ∀ x y, s(x, y) ∈ A₂ → x ∈ T ∧ y ∈ T :=
    fun x y h => h2 x y (hA₂ h)
  have hcc (A₁ : Ed V) (hA₁ : A₁ ⊆ E₁) (A₂ : Ed V) (hA₂ : A₂ ⊆ E₂) :
      CC (A₁ ∪ A₂) + Nat.card V = CC A₁ + CC A₂ :=
    count_zero_sep hU hdST (hsub1 A₁ hA₁) (hsub2 A₂ hA₂)
  have hW := μ_insert_disj_prod E₁ E₂ z q hdE (Nat.card V)
    (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A) (CE (a 0) (a 1)) (CE (a 2) (a 3)) hcc
    (fun A₁ hA₁ A₂ hA₂ => by
      rw [reach_zero_sep_S hdST (hsub1 A₁ hA₁) (hsub2 A₂ hA₂) ha0 ha1,
          reach_zero_sep_T hdST (hsub1 A₁ hA₁) (hsub2 A₂ hA₂) ha2 ha3])
  have hZ := μ_insert_disj_prod E₁ E₂ z q hdE (Nat.card V)
    (fun _ => True) (fun _ => True) (fun _ => True) hcc (fun _ _ _ _ => by simp)
  have hX := μ_insert_disj_prod E₁ E₂ z q hdE (Nat.card V)
    (CE (a 0) (a 1)) (CE (a 0) (a 1)) (fun _ => True) hcc
    (fun A₁ hA₁ A₂ hA₂ => by
      simp [reach_zero_sep_S hdST (hsub1 A₁ hA₁) (hsub2 A₂ hA₂) ha0 ha1])
  have hY := μ_insert_disj_prod E₁ E₂ z q hdE (Nat.card V)
    (CE (a 2) (a 3)) (fun _ => True) (CE (a 2) (a 3)) hcc
    (fun A₁ hA₁ A₂ hA₂ => by
      simp [reach_zero_sep_T hdST (hsub1 A₁ hA₁) (hsub2 A₂ hA₂) ha2 ha3])
  rw [hE] at hW hZ hX hY
  have hZ' : q ^ Nat.card V * Z E z q ∅ = Z E₁ z q ∅ * Z E₂ z q ∅ := by
    simpa only [μ, Z, empty_union, if_true] using hZ
  have hmul : (q ^ Nat.card V) ^ 2 * (baseLaw E z q a).cov = 0 := by
    rw [baseLaw_cov_eq]
    calc (q ^ Nat.card V) ^ 2 *
          (μ E z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A) * Z E z q ∅ -
           μ E z q ∅ (CE (a 0) (a 1)) * μ E z q ∅ (CE (a 2) (a 3)))
        = (q ^ Nat.card V * μ E z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A)) *
            (q ^ Nat.card V * Z E z q ∅) -
          (q ^ Nat.card V * μ E z q ∅ (CE (a 0) (a 1))) *
            (q ^ Nat.card V * μ E z q ∅ (CE (a 2) (a 3))) := by ring
      _ = (μ E₁ z q ∅ (CE (a 0) (a 1)) * μ E₂ z q ∅ (CE (a 2) (a 3))) *
            (Z E₁ z q ∅ * Z E₂ z q ∅) -
          (μ E₁ z q ∅ (CE (a 0) (a 1)) * Z E₂ z q ∅) *
            (Z E₁ z q ∅ * μ E₂ z q ∅ (CE (a 2) (a 3))) := by
          rw [hW, hZ', hX, hY]
          simp only [μ, Z, empty_union, if_true]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (pow_ne_zero _ hq.ne'))

theorem cov_zero_of_sep_pairs (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (h02 : ¬ CE (a 0) (a 2) E) (h03 : ¬ CE (a 0) (a 3) E)
    (h12 : ¬ CE (a 1) (a 2) E) (h13 : ¬ CE (a 1) (a 3) E)
    (hq : 0 < q) :
    (baseLaw E z q a).cov = 0 := by
  let S : Finset V := univ.filter fun x => CE (a 0) x E ∨ CE (a 1) x E
  let T : Finset V := Sᶜ
  have hcov (x y : V) (he : s(x, y) ∈ E) : (x ∈ S ∧ y ∈ S) ∨ (x ∈ T ∧ y ∈ T) := by
    have hxy := mem_conn he
    have hiff : (CE (a 0) x E ∨ CE (a 1) x E) ↔ (CE (a 0) y E ∨ CE (a 1) y E) :=
      or_congr ⟨fun h => h.trans hxy, fun h => h.trans hxy.symm⟩
               ⟨fun h => h.trans hxy, fun h => h.trans hxy.symm⟩
    by_cases hx : x ∈ S
    · left; refine ⟨hx, ?_⟩
      simpa only [S, mem_filter, mem_univ, true_and] using hiff.mp (mem_filter.mp hx).2
    · right; refine ⟨mem_compl.mpr hx, mem_compl.mpr ?_⟩
      intro hy
      exact hx (mem_filter.mpr ⟨mem_univ _, hiff.mpr (mem_filter.mp hy).2⟩)
  obtain ⟨hE, hdE, h1, h2⟩ := split_edges_by_cut E S T hcov
  exact cov_zero_of_zero_sep_pairs E _ _ z q a S T (union_compl S) disjoint_compl_right hE hdE h1 h2
    (by simp [S]; exact Or.inl SimpleGraph.Reachable.rfl)
    (by simp [S]; exact Or.inr SimpleGraph.Reachable.rfl)
    (by simp [T, S, h02, h12])
    (by simp [T, S, h03, h13])
    hq

theorem drop_zero_sep_cov (E E₁ E₂ : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (S T : Finset V) (hU : S ∪ T = univ) (hdST : Disjoint S T)
    (hE : E₁ ∪ E₂ = E) (hdE : Disjoint E₁ E₂)
    (h1 : ∀ x y, s(x, y) ∈ E₁ → x ∈ S ∧ y ∈ S)
    (h2 : ∀ x y, s(x, y) ∈ E₂ → x ∈ T ∧ y ∈ T)
    (ha : ∀ i, a i ∈ S)
    (hq : 0 < q)
    (h : 0 ≤ (baseLaw E₁ z q a).cov) :
    0 ≤ (baseLaw E z q a).cov := by
  refine cov_nonneg_of_scale E E₁ z z q (Z E₂ z q ∅ / q ^ Nat.card V) a ?_ h
  intro X hX
  have hcc (A₁ : Ed V) (hA₁ : A₁ ⊆ E₁) (A₂ : Ed V) (hA₂ : A₂ ⊆ E₂) :
      CC (A₁ ∪ A₂) + Nat.card V = CC A₁ + CC A₂ :=
    count_zero_sep hU hdST (fun x y g => h1 x y (hA₁ g)) (fun x y g => h2 x y (hA₂ g))
  have hprod := μ_insert_disj_prod E₁ E₂ z q hdE (Nat.card V) X X (fun _ => True) hcc
    (fun A₁ hA₁ A₂ hA₂ => by
      simp only [and_true]
      exact hX _ _
        (reach_zero_sep_S hdST (fun x y g => h1 x y (hA₁ g)) (fun x y g => h2 x y (hA₂ g))
          (ha 0) (ha 1))
        (reach_zero_sep_S hdST (fun x y g => h1 x y (hA₁ g)) (fun x y g => h2 x y (hA₂ g))
          (ha 2) (ha 3)))
  rw [hE] at hprod
  have hZ2 : μ E₂ z q ∅ (fun _ => True) = Z E₂ z q ∅ := by
    simp only [μ, Z, empty_union, if_true]
  rw [hZ2] at hprod
  apply mul_left_cancel₀ (pow_ne_zero (Nat.card V) hq.ne')
  rw [hprod]
  rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero (Nat.card V) hq.ne'), mul_comm]

def AllConnected (E : Ed V) (a : Quad V) : Prop :=
  (∀ i : Fin 4, CE (a 0) (a i) E) ∧ ∀ x y, s(x, y) ∈ E → CE (a 0) x E

theorem drop_irrelevant_comp (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (hq : 0 < q) :
    let S : Finset V := univ.filter fun x => CE (a 0) x E
    let E₁ : Ed V := E.filter fun e => ∀ x ∈ e, x ∈ S
    (∀ i, a i ∈ S) →
    0 ≤ (baseLaw E₁ z q a).cov →
    0 ≤ (baseLaw E z q a).cov := by
  intro S E₁ ha hc
  let T : Finset V := Sᶜ
  have hcov (x y : V) (he : s(x, y) ∈ E) : (x ∈ S ∧ y ∈ S) ∨ (x ∈ T ∧ y ∈ T) := by
    have hxy := mem_conn he
    have hiff : CE (a 0) x E ↔ CE (a 0) y E :=
      ⟨fun h => h.trans hxy, fun h => h.trans hxy.symm⟩
    by_cases hx : x ∈ S
    · left; exact ⟨hx, mem_filter.mpr ⟨mem_univ _, hiff.mp (mem_filter.mp hx).2⟩⟩
    · right; refine ⟨mem_compl.mpr hx, mem_compl.mpr ?_⟩
      intro hy
      exact hx (mem_filter.mpr ⟨mem_univ _, hiff.mpr (mem_filter.mp hy).2⟩)
  obtain ⟨hE, hdE, h1, h2⟩ := split_edges_by_cut E S T hcov
  dsimp only [E₁] at hc
  exact drop_zero_sep_cov E _ _ z q a S T (union_compl S) disjoint_compl_right hE hdE h1 h2 ha hq
    (by convert hc)

end ZeroSep

section OneSep
variable {V : Type*} [Fintype V]

omit [Fintype V] in
lemma reach_one_sep_same_S {v : V} {S T : Finset V} (hI : ∀ x, x ∈ S → x ∈ T → x = v)
    (_hvS : v ∈ S) {A₁ A₂ : Ed V}
    (ha : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x, y) ∈ A₂ → x ∈ T ∧ y ∈ T)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    CE x y (A₁ ∪ A₂) ↔ CE x y A₁ := by
  refine ⟨fun hc => ?_, inc_conn subset_union_left⟩
  let p₁ := (spanningGraph A₁).connectedComponentMk
  let g (t : V) := if t ∈ S then p₁ t else p₁ v
  have hg_T (t : V) (ht : t ∈ T) : g t = p₁ v := by
    unfold g
    by_cases h : t ∈ S
    · rw [if_pos h, hI t h ht]
    · exact if_neg h
  have he : g x = g y := walk_const g (by
    intro u w huw
    rcases mem_union.mp huw with h | h
    · obtain ⟨hu, hw⟩ := ha u w h
      simp only [g, if_pos hu, if_pos hw]
      exact SimpleGraph.ConnectedComponent.sound (mem_conn h)
    · obtain ⟨hu, hw⟩ := hb u w h
      rw [hg_T u hu, hg_T w hw]) hc
  simp only [g, if_pos hx, if_pos hy] at he
  exact SimpleGraph.ConnectedComponent.exact he

omit [Fintype V] in
lemma reach_one_sep_same_T {v : V} {S T : Finset V} (hI : ∀ x, x ∈ S → x ∈ T → x = v)
    (hvT : v ∈ T) {A₁ A₂ : Ed V}
    (ha : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x, y) ∈ A₂ → x ∈ T ∧ y ∈ T)
    {x y : V} (hx : x ∈ T) (hy : y ∈ T) :
    CE x y (A₁ ∪ A₂) ↔ CE x y A₂ := by
  rw [union_comm]
  exact reach_one_sep_same_S (fun t ht hs => hI t hs ht) hvT hb ha hx hy

omit [Fintype V] in
lemma reach_one_sep_cross {v : V} {S T : Finset V} (hI : ∀ x, x ∈ S → x ∈ T → x = v)
    (hvS : v ∈ S) (hvT : v ∈ T) {A₁ A₂ : Ed V}
    (ha : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x, y) ∈ A₂ → x ∈ T ∧ y ∈ T)
    {x y : V} (hx : x ∈ S) (hy : y ∈ T) :
    CE x y (A₁ ∪ A₂) ↔ CE x v A₁ ∧ CE v y A₂ := by
  constructor
  · intro hc
    have h1 : CE x v A₁ := by
      let g (t : V) : Prop := if t ∈ S then CE x t A₁ else CE x v A₁
      have hg_T (t : V) (ht : t ∈ T) : g t = CE x v A₁ := by
        unfold g
        by_cases h : t ∈ S
        · rw [if_pos h, hI t h ht]
        · exact if_neg h
      have he : g x = g y := walk_const g (by
        intro u w huw
        rcases mem_union.mp huw with h | h
        · obtain ⟨hu, hw⟩ := ha u w h
          simp only [g, if_pos hu, if_pos hw]
          exact propext (conn_equiv (mem_conn h) x)
        · obtain ⟨hu, hw⟩ := hb u w h
          rw [hg_T u hu, hg_T w hw]) hc
      rw [show g x = CE x x A₁ from if_pos hx, hg_T y hy] at he
      exact he.mp SimpleGraph.Reachable.rfl
    have h2 : CE v y A₂ := by
      have hvx : CE v y (A₁ ∪ A₂) :=
        ((reach_one_sep_same_S hI hvS ha hb hx hvS).mpr h1).symm.trans hc
      exact (reach_one_sep_same_T hI hvT ha hb hvT hy).mp hvx
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact (inc_conn subset_union_left h1).trans (inc_conn subset_union_right h2)

lemma count_one_sep {v : V} {S T : Finset V} (hU : S ∪ T = univ) (hI : S ∩ T = {v})
    {A₁ A₂ : Ed V}
    (ha : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x, y) ∈ A₂ → x ∈ T ∧ y ∈ T) :
    CC (A₁ ∪ A₂) + Nat.card V = CC A₁ + CC A₂ := by
  have hvS : v ∈ S := (mem_inter.mp (hI.symm ▸ mem_singleton_self v)).1
  have hvT : v ∈ T := (mem_inter.mp (hI.symm ▸ mem_singleton_self v)).2
  have hI' (x : V) (hx : x ∈ S) (hy : x ∈ T) : x = v :=
    mem_singleton.mp (hI ▸ mem_inter.mpr ⟨hx, hy⟩)
  let p := (spanningGraph (A₁ ∪ A₂)).connectedComponentMk
  let p₁ := (spanningGraph A₁).connectedComponentMk
  let p₂ := (spanningGraph A₂).connectedComponentMk
  have himgU : S.image p ∪ T.image p = univ.image p := by rw [← image_union, hU]
  have himgI : S.image p ∩ T.image p = {p v} := by
    ext c
    simp only [mem_inter, mem_image, mem_singleton]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
      have hxy := SimpleGraph.ConnectedComponent.exact hyx.symm
      have hx1 := ((reach_one_sep_cross hI' hvS hvT ha hb hx hy).mp hxy).1
      exact SimpleGraph.ConnectedComponent.sound (inc_conn subset_union_left hx1)
    · rintro rfl
      exact ⟨⟨v, hvS, rfl⟩, ⟨v, hvT, rfl⟩⟩
  have hci := card_union_add_card_inter (S.image p) (T.image p)
  rw [himgU, himgI, card_singleton, image_univ_card_eq_CC] at hci
  have hcS : (S.image p).card = (S.image p₁).card := by
    refine counted_quotient p p₁ S fun x hx y hy => ?_
    simp only [p, p₁, SimpleGraph.ConnectedComponent.eq]
    exact reach_one_sep_same_S hI' hvS ha hb hx hy
  have hcT : (T.image p).card = (T.image p₂).card := by
    refine counted_quotient p p₂ T fun x hx y hy => ?_
    simp only [p, p₂, SimpleGraph.ConnectedComponent.eq]
    exact reach_one_sep_same_T hI' hvT ha hb hx hy
  have h1 := isolated_count ha
  have h2 := isolated_count hb
  have hcard : S.card + T.card = Nat.card V + 1 := by
    have := card_union_add_card_inter S T
    rw [hU, hI, card_univ, card_singleton, ← Nat.card_eq_fintype_card] at this
    exact this.symm
  have hSc : Sᶜ.card + S.card = Nat.card V := by
    rw [card_compl, Nat.card_eq_fintype_card]
    have := card_le_univ S; omega
  have hTc : Tᶜ.card + T.card = Nat.card V := by
    rw [card_compl, Nat.card_eq_fintype_card]
    have := card_le_univ T; omega
  have hposS : 0 < S.card := card_pos.mpr ⟨v, hvS⟩
  dsimp only [p₁, p₂] at hcS hcT
  omega

structure OneSep (E : Ed V) (v : V) (S T : Finset V) (E₁ E₂ : Ed V) : Prop where
  union_V : S ∪ T = univ
  inter_V : S ∩ T = {v}
  union_E : E₁ ∪ E₂ = E
  disj_E : Disjoint E₁ E₂
  edges_1 : ∀ x y, s(x, y) ∈ E₁ → x ∈ S ∧ y ∈ S
  edges_2 : ∀ x y, s(x, y) ∈ E₂ → x ∈ T ∧ y ∈ T

lemma OneSep.symm {E : Ed V} {v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : OneSep E v S T E₁ E₂) : OneSep E v T S E₂ E₁ :=
  ⟨by rw [union_comm, h.union_V], by rw [inter_comm, h.inter_V],
   by rw [union_comm, h.union_E], h.disj_E.symm, h.edges_2, h.edges_1⟩

lemma OneSep.mem_S {E : Ed V} {v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : OneSep E v S T E₁ E₂) : v ∈ S :=
  (mem_inter.mp (h.inter_V.symm ▸ mem_singleton_self v)).1

lemma OneSep.mem_T {E : Ed V} {v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : OneSep E v S T E₁ E₂) : v ∈ T :=
  (mem_inter.mp (h.inter_V.symm ▸ mem_singleton_self v)).2

lemma OneSep.inter_eq {E : Ed V} {v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : OneSep E v S T E₁ E₂) {x : V} (hx : x ∈ S) (hy : x ∈ T) : x = v :=
  mem_singleton.mp (h.inter_V ▸ mem_inter.mpr ⟨hx, hy⟩)

lemma OneSep.factor {E : Ed V} {v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : OneSep E v S T E₁ E₂) (z : Sym2 V → ℝ) (q : ℝ)
    (X P₁ P₂ : Event V)
    (hX : ∀ A₁ ⊆ E₁, ∀ A₂ ⊆ E₂, X (A₁ ∪ A₂) ↔ P₁ A₁ ∧ P₂ A₂) :
    q ^ Nat.card V * μ E z q ∅ X = μ E₁ z q ∅ P₁ * μ E₂ z q ∅ P₂ := by
  have hm := μ_insert_disj_prod E₁ E₂ z q h.disj_E (Nat.card V) X P₁ P₂
    (fun A₁ hA₁ A₂ hA₂ => count_one_sep h.union_V h.inter_V
      (fun x y g => h.edges_1 x y (hA₁ g)) (fun x y g => h.edges_2 x y (hA₂ g)))
    hX
  rwa [h.union_E] at hm

theorem one_sep_drop_cov {E : Ed V} {v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : OneSep E v S T E₁ E₂) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : ∀ i, a i ∈ S) (hq : 0 < q)
    (hc : 0 ≤ (baseLaw E₁ z q a).cov) :
    0 ≤ (baseLaw E z q a).cov := by
  refine cov_nonneg_of_scale E E₁ z z q (Z E₂ z q ∅ / q ^ Nat.card V) a ?_ hc
  intro X hX
  have hf := h.factor z q X X (fun _ => True) fun A₁ hA₁ A₂ hA₂ => by
    simp only [and_true]
    exact hX _ _
      (reach_one_sep_same_S (fun _ hx hy => h.inter_eq hx hy) h.mem_S
        (fun x y g => h.edges_1 x y (hA₁ g)) (fun x y g => h.edges_2 x y (hA₂ g)) (ha 0) (ha 1))
      (reach_one_sep_same_S (fun _ hx hy => h.inter_eq hx hy) h.mem_S
        (fun x y g => h.edges_1 x y (hA₁ g)) (fun x y g => h.edges_2 x y (hA₂ g)) (ha 2) (ha 3))
  have hZ2 : μ E₂ z q ∅ (fun _ => True) = Z E₂ z q ∅ := by
    simp only [μ, Z, empty_union, if_true]
  rw [hZ2] at hf
  apply mul_left_cancel₀ (pow_ne_zero (Nat.card V) hq.ne')
  rw [hf]
  rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero (Nat.card V) hq.ne'), mul_comm]

theorem one_sep_zero_cov {E : Ed V} {v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : OneSep E v S T E₁ E₂) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha0 : a 0 ∈ S) (ha1 : a 1 ∈ S) (ha2 : a 2 ∈ T) (ha3 : a 3 ∈ T)
    (hq : 0 < q) :
    (baseLaw E z q a).cov = 0 := by
  have hW := h.factor z q (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A)
    (CE (a 0) (a 1)) (CE (a 2) (a 3)) fun A₁ hA₁ A₂ hA₂ => by
      rw [reach_one_sep_same_S (fun _ hx hy => h.inter_eq hx hy) h.mem_S
            (fun x y g => h.edges_1 x y (hA₁ g)) (fun x y g => h.edges_2 x y (hA₂ g)) ha0 ha1,
          reach_one_sep_same_T (fun _ hx hy => h.inter_eq hx hy) h.mem_T
            (fun x y g => h.edges_1 x y (hA₁ g)) (fun x y g => h.edges_2 x y (hA₂ g)) ha2 ha3]
  have hZ := h.factor z q (fun _ => True) (fun _ => True) (fun _ => True) (fun _ _ _ _ => by simp)
  have hX := h.factor z q (CE (a 0) (a 1)) (CE (a 0) (a 1)) (fun _ => True)
    fun A₁ hA₁ A₂ hA₂ => by
      simp [reach_one_sep_same_S (fun _ hx hy => h.inter_eq hx hy) h.mem_S
              (fun x y g => h.edges_1 x y (hA₁ g)) (fun x y g => h.edges_2 x y (hA₂ g)) ha0 ha1]
  have hY := h.factor z q (CE (a 2) (a 3)) (fun _ => True) (CE (a 2) (a 3))
    fun A₁ hA₁ A₂ hA₂ => by
      simp [reach_one_sep_same_T (fun _ hx hy => h.inter_eq hx hy) h.mem_T
              (fun x y g => h.edges_1 x y (hA₁ g)) (fun x y g => h.edges_2 x y (hA₂ g)) ha2 ha3]
  have hmul : (q ^ Nat.card V) ^ 2 * (baseLaw E z q a).cov = 0 := by
    rw [baseLaw_cov_eq]
    have hZ' : q ^ Nat.card V * Z E z q ∅ = Z E₁ z q ∅ * Z E₂ z q ∅ := by
      simpa only [μ, Z, empty_union, if_true] using hZ
    calc (q ^ Nat.card V) ^ 2 *
          (μ E z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A) * Z E z q ∅ -
           μ E z q ∅ (CE (a 0) (a 1)) * μ E z q ∅ (CE (a 2) (a 3)))
        = (q ^ Nat.card V * μ E z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A)) *
            (q ^ Nat.card V * Z E z q ∅) -
          (q ^ Nat.card V * μ E z q ∅ (CE (a 0) (a 1))) *
            (q ^ Nat.card V * μ E z q ∅ (CE (a 2) (a 3))) := by ring
      _ = (μ E₁ z q ∅ (CE (a 0) (a 1)) * μ E₂ z q ∅ (CE (a 2) (a 3))) *
            (Z E₁ z q ∅ * Z E₂ z q ∅) -
          (μ E₁ z q ∅ (CE (a 0) (a 1)) * Z E₂ z q ∅) *
            (Z E₁ z q ∅ * μ E₂ z q ∅ (CE (a 2) (a 3))) := by
          rw [hW, hZ', hX, hY]
          simp only [μ, Z, empty_union, if_true]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (pow_ne_zero _ hq.ne'))

theorem one_sep_cross_cov {E : Ed V} {v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : OneSep E v S T E₁ E₂) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha0 : a 0 ∈ S) (ha2 : a 2 ∈ S) (ha1 : a 1 ∈ T) (ha3 : a 3 ∈ T)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E, 0 ≤ z e) :
    0 ≤ (baseLaw E z q a).cov := by
  have hz1 : ∀ e ∈ E₁, 0 ≤ z e := fun e he => hz e (h.union_E ▸ mem_union_left _ he)
  have hz2 : ∀ e ∈ E₂, 0 ≤ z e := fun e he => hz e (h.union_E ▸ mem_union_right _ he)
  have hc01 (A₁ : Ed V) (hA₁ : A₁ ⊆ E₁) (A₂ : Ed V) (hA₂ : A₂ ⊆ E₂) :
      CE (a 0) (a 1) (A₁ ∪ A₂) ↔ CE v (a 0) A₁ ∧ CE v (a 1) A₂ := by
    rw [reach_one_sep_cross (fun _ hx hy => h.inter_eq hx hy) h.mem_S h.mem_T
          (fun x y g => h.edges_1 x y (hA₁ g)) (fun x y g => h.edges_2 x y (hA₂ g)) ha0 ha1]
    exact and_congr ⟨fun hc => hc.symm, fun hc => hc.symm⟩ Iff.rfl
  have hc23 (A₁ : Ed V) (hA₁ : A₁ ⊆ E₁) (A₂ : Ed V) (hA₂ : A₂ ⊆ E₂) :
      CE (a 2) (a 3) (A₁ ∪ A₂) ↔ CE v (a 2) A₁ ∧ CE v (a 3) A₂ := by
    rw [reach_one_sep_cross (fun _ hx hy => h.inter_eq hx hy) h.mem_S h.mem_T
          (fun x y g => h.edges_1 x y (hA₁ g)) (fun x y g => h.edges_2 x y (hA₂ g)) ha2 ha3]
    exact and_congr ⟨fun hc => hc.symm, fun hc => hc.symm⟩ Iff.rfl
  have hW := h.factor z q (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A)
    (fun A => CE v (a 0) A ∧ CE v (a 2) A) (fun A => CE v (a 1) A ∧ CE v (a 3) A)
    fun A₁ hA₁ A₂ hA₂ => by
      rw [hc01 A₁ hA₁ A₂ hA₂, hc23 A₁ hA₁ A₂ hA₂]; tauto
  have hZ := h.factor z q (fun _ => True) (fun _ => True) (fun _ => True) (fun _ _ _ _ => by simp)
  have hX := h.factor z q (CE (a 0) (a 1)) (CE v (a 0)) (CE v (a 1)) hc01
  have hY := h.factor z q (CE (a 2) (a 3)) (CE v (a 2)) (CE v (a 3)) hc23
  have hZ' : q ^ Nat.card V * Z E z q ∅ = Z E₁ z q ∅ * Z E₂ z q ∅ := by
    simpa only [μ, Z, empty_union, if_true] using hZ
  have h1 := three_point_cov_nonneg E₁ z q v (a 0) (a 2) hq hq' hz1
  have h2 := three_point_cov_nonneg E₂ z q v (a 1) (a 3) hq hq' hz2
  have hnn1 : 0 ≤ μ E₁ z q ∅ (CE v (a 0)) * μ E₁ z q ∅ (CE v (a 2)) :=
    mul_nonneg (μ_nonneg E₁ z q ∅ _ hq hz1) (μ_nonneg E₁ z q ∅ _ hq hz1)
  have hnn2 : 0 ≤ μ E₂ z q ∅ (CE v (a 1)) * μ E₂ z q ∅ (CE v (a 3)) :=
    mul_nonneg (μ_nonneg E₂ z q ∅ _ hq hz2) (μ_nonneg E₂ z q ∅ _ hq hz2)
  have hprod : 0 ≤ (q ^ Nat.card V) ^ 2 * (baseLaw E z q a).cov := by
    rw [baseLaw_cov_eq]
    calc 0 ≤ (μ E₁ z q ∅ (fun A => CE v (a 0) A ∧ CE v (a 2) A) * Z E₁ z q ∅) *
              (μ E₂ z q ∅ (fun A => CE v (a 1) A ∧ CE v (a 3) A) * Z E₂ z q ∅) -
             (μ E₁ z q ∅ (CE v (a 0)) * μ E₁ z q ∅ (CE v (a 2))) *
              (μ E₂ z q ∅ (CE v (a 1)) * μ E₂ z q ∅ (CE v (a 3))) := by
              nlinarith
      _ = (q ^ Nat.card V * μ E z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A)) *
            (q ^ Nat.card V * Z E z q ∅) -
          (q ^ Nat.card V * μ E z q ∅ (CE (a 0) (a 1))) *
            (q ^ Nat.card V * μ E z q ∅ (CE (a 2) (a 3))) := by
          rw [hW, hZ', hX, hY]; ring
      _ = (q ^ Nat.card V) ^ 2 *
          (μ E z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A) * Z E z q ∅ -
           μ E z q ∅ (CE (a 0) (a 1)) * μ E z q ∅ (CE (a 2) (a 3))) := by ring
  exact nonneg_of_mul_nonneg_right hprod (pow_pos (pow_pos hq _) 2)

theorem one_sep_move_3_eq {E : Ed V} {v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : OneSep E v S T E₁ E₂) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha0 : a 0 ∈ S) (ha1 : a 1 ∈ S) (ha2 : a 2 ∈ S) (ha3 : a 3 ∈ T) :
    (q ^ Nat.card V) ^ 2 * (baseLaw E z q a).cov =
      μ E₂ z q ∅ (CE v (a 3)) * Z E₂ z q ∅ *
        (baseLaw E₁ z q ![a 0, a 1, a 2, v]).cov := by
  have hc01 (A₁ : Ed V) (hA₁ : A₁ ⊆ E₁) (A₂ : Ed V) (hA₂ : A₂ ⊆ E₂) :
      CE (a 0) (a 1) (A₁ ∪ A₂) ↔ CE (a 0) (a 1) A₁ :=
    reach_one_sep_same_S (fun _ hx hy => h.inter_eq hx hy) h.mem_S
      (fun x y g => h.edges_1 x y (hA₁ g)) (fun x y g => h.edges_2 x y (hA₂ g)) ha0 ha1
  have hc23 (A₁ : Ed V) (hA₁ : A₁ ⊆ E₁) (A₂ : Ed V) (hA₂ : A₂ ⊆ E₂) :
      CE (a 2) (a 3) (A₁ ∪ A₂) ↔ CE (a 2) v A₁ ∧ CE v (a 3) A₂ :=
    reach_one_sep_cross (fun _ hx hy => h.inter_eq hx hy) h.mem_S h.mem_T
      (fun x y g => h.edges_1 x y (hA₁ g)) (fun x y g => h.edges_2 x y (hA₂ g)) ha2 ha3
  have hW := h.factor z q (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A)
    (fun A => CE (a 0) (a 1) A ∧ CE (a 2) v A) (CE v (a 3))
    fun A₁ hA₁ A₂ hA₂ => by
      rw [hc01 A₁ hA₁ A₂ hA₂, hc23 A₁ hA₁ A₂ hA₂]; tauto
  have hZ := h.factor z q (fun _ => True) (fun _ => True) (fun _ => True) (fun _ _ _ _ => by simp)
  have hX := h.factor z q (CE (a 0) (a 1)) (CE (a 0) (a 1)) (fun _ => True)
    fun A₁ hA₁ A₂ hA₂ => by simp [hc01 A₁ hA₁ A₂ hA₂]
  have hY := h.factor z q (CE (a 2) (a 3)) (CE (a 2) v) (CE v (a 3)) hc23
  have hZ' : q ^ Nat.card V * Z E z q ∅ = Z E₁ z q ∅ * Z E₂ z q ∅ := by
    simpa only [μ, Z, empty_union, if_true] using hZ
  have hX' : q ^ Nat.card V * μ E z q ∅ (CE (a 0) (a 1)) =
      μ E₁ z q ∅ (CE (a 0) (a 1)) * Z E₂ z q ∅ := by
    simpa only [μ, Z, empty_union, if_true] using hX
  rw [baseLaw_cov_eq, baseLaw_cov_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc (q ^ Nat.card V) ^ 2 *
        (μ E z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A) * Z E z q ∅ -
         μ E z q ∅ (CE (a 0) (a 1)) * μ E z q ∅ (CE (a 2) (a 3)))
      = (q ^ Nat.card V * μ E z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A)) *
          (q ^ Nat.card V * Z E z q ∅) -
        (q ^ Nat.card V * μ E z q ∅ (CE (a 0) (a 1))) *
          (q ^ Nat.card V * μ E z q ∅ (CE (a 2) (a 3))) := by ring
    _ = (μ E₁ z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE (a 2) v A) * μ E₂ z q ∅ (CE v (a 3))) *
          (Z E₁ z q ∅ * Z E₂ z q ∅) -
        (μ E₁ z q ∅ (CE (a 0) (a 1)) * Z E₂ z q ∅) *
          (μ E₁ z q ∅ (CE (a 2) v) * μ E₂ z q ∅ (CE v (a 3))) := by
        rw [hW, hZ', hX', hY]
    _ = μ E₂ z q ∅ (CE v (a 3)) * Z E₂ z q ∅ *
          (μ E₁ z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE (a 2) v A) * Z E₁ z q ∅ -
           μ E₁ z q ∅ (CE (a 0) (a 1)) * μ E₁ z q ∅ (CE (a 2) v)) := by ring

theorem one_sep_move_3_cov {E : Ed V} {v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : OneSep E v S T E₁ E₂) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha0 : a 0 ∈ S) (ha1 : a 1 ∈ S) (ha2 : a 2 ∈ S) (ha3 : a 3 ∈ T)
    (hq : 0 < q) (hz : ∀ e ∈ E, 0 ≤ z e)
    (hc : 0 ≤ (baseLaw E₁ z q ![a 0, a 1, a 2, v]).cov) :
    0 ≤ (baseLaw E z q a).cov := by
  have hz2 : ∀ e ∈ E₂, 0 ≤ z e := fun e he => hz e (h.union_E ▸ mem_union_right _ he)
  have heq := one_sep_move_3_eq h z q a ha0 ha1 ha2 ha3
  have hrhs : 0 ≤ μ E₂ z q ∅ (CE v (a 3)) * Z E₂ z q ∅ *
      (baseLaw E₁ z q ![a 0, a 1, a 2, v]).cov :=
    mul_nonneg (mul_nonneg (μ_nonneg E₂ z q ∅ _ hq hz2) (Z_pos E₂ z q ∅ hq hz2).le) hc
  rw [← heq] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs (pow_pos (pow_pos hq _) 2)

lemma one_sep_move_3_marked {E : Ed V} {v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : OneSep E v S T E₁ E₂) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha0 : a 0 ∈ S) (ha1 : a 1 ∈ S) (ha2 : a 2 ∈ S) (ha3 : a 3 ∈ T)
    (hv : a 0 = v ∨ a 1 = v ∨ a 2 = v)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E, 0 ≤ z e) :
    0 ≤ (baseLaw E z q a).cov := by
  have hz1 : ∀ e ∈ E₁, 0 ≤ z e := fun e he => hz e (h.union_E ▸ mem_union_left _ he)
  rcases hv with hv | hv | hv
  · refine one_sep_move_3_cov h z q a ha0 ha1 ha2 ha3 hq hz ?_
    rw [baseLaw_cov_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hv]
    have he (x y : V) : CE x y = CE y x :=
      funext fun F => propext ⟨fun g => g.symm, fun g => g.symm⟩
    rw [he (a 2) (a 0)]
    exact sub_nonneg.mpr (three_point_cov_nonneg E₁ z q (a 0) (a 1) (a 2) hq hq' hz1)
  · refine one_sep_move_3_cov h z q a ha0 ha1 ha2 ha3 hq hz ?_
    rw [baseLaw_cov_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hv]
    have he (x y : V) : CE x y = CE y x :=
      funext fun F => propext ⟨fun g => g.symm, fun g => g.symm⟩
    rw [he (a 0) (a 1), he (a 2) (a 1)]
    exact sub_nonneg.mpr (three_point_cov_nonneg E₁ z q (a 1) (a 0) (a 2) hq hq' hz1)
  · rw [one_sep_zero_cov h z q a ha0 ha1 (hv ▸ h.mem_T) ha3 hq]

theorem one_sep_single_mark_strict {E : Ed V} {v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : OneSep E v S T E₁ E₂) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (i : Fin 4)
    (hi : a i ∈ T.erase v) (hother : ∀ j : Fin 4, j ≠ i → a j ∈ S)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E, 0 ≤ z e)
    (hb : ¬ 0 ≤ (baseLaw E z q a).cov) :
    ∃ a' : Quad V, Function.Injective a' ∧ ¬ 0 ≤ (baseLaw E₁ z q a').cov := by
  have hiT : a i ∈ T := mem_of_mem_erase hi
  have hiv : a i ≠ v := ne_of_mem_erase hi
  have case3 (b : Quad V) (hbi : Function.Injective b)
      (hb0 : b 0 ∈ S) (hb1 : b 1 ∈ S) (hb2 : b 2 ∈ S) (hb3 : b 3 ∈ T) (hb3v : b 3 ≠ v)
      (hbb : ¬ 0 ≤ (baseLaw E z q b).cov) :
      ∃ a' : Quad V, Function.Injective a' ∧ ¬ 0 ≤ (baseLaw E₁ z q a').cov := by
    by_cases hmark : b 0 = v ∨ b 1 = v ∨ b 2 = v
    · exact absurd (one_sep_move_3_marked h z q b hb0 hb1 hb2 hb3 hmark hq hq' hz) hbb
    · push Not at hmark
      refine ⟨![b 0, b 1, b 2, v], ?_, ?_⟩
      · intro x y hxy
        fin_cases x <;> fin_cases y <;> simp only at hxy ⊢
        all_goals first
          | rfl
          | exact absurd hxy (hbi.ne (by decide))
          | exact absurd hxy hmark.1
          | exact absurd hxy hmark.2.1
          | exact absurd hxy hmark.2.2
          | exact absurd hxy.symm hmark.1
          | exact absurd hxy.symm hmark.2.1
          | exact absurd hxy.symm hmark.2.2
      · intro hc
        exact hbb (one_sep_move_3_cov h z q b hb0 hb1 hb2 hb3 hq hz hc)
  fin_cases i
  · let b : Quad V := ![a 2, a 3, a 1, a 0]
    have hbi : Function.Injective b := by
      intro x y hxy; fin_cases x <;> fin_cases y <;>
        simp [b, ha.eq_iff] at hxy ⊢
    exact case3 b hbi (hother 2 (by decide)) (hother 3 (by decide)) (hother 1 (by decide))
      hiT hiv (by rwa [show (baseLaw E z q b).cov = (baseLaw E z q a).cov from
        baseLaw_cov_swapPairs_23 E z q a])
  · let b : Quad V := ![a 2, a 3, a 0, a 1]
    have hbi : Function.Injective b := by
      intro x y hxy; fin_cases x <;> fin_cases y <;>
        simp [b, ha.eq_iff] at hxy ⊢
    exact case3 b hbi (hother 2 (by decide)) (hother 3 (by decide)) (hother 0 (by decide))
      hiT hiv (by rwa [show (baseLaw E z q b).cov = (baseLaw E z q a).cov from
        baseLaw_cov_swapPairs E z q a])
  · let b : Quad V := ![a 0, a 1, a 3, a 2]
    have hbi : Function.Injective b := by
      intro x y hxy; fin_cases x <;> fin_cases y <;>
        simp [b, ha.eq_iff] at hxy ⊢
    exact case3 b hbi (hother 0 (by decide)) (hother 1 (by decide)) (hother 3 (by decide))
      hiT hiv (by rwa [show (baseLaw E z q b).cov = (baseLaw E z q a).cov from
        baseLaw_cov_swap23 E z q a])
  · exact case3 a ha (hother 0 (by decide)) (hother 1 (by decide)) (hother 2 (by decide))
      hiT hiv hb

theorem one_sep_reduce {E : Ed V} {v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : OneSep E v S T E₁ E₂) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (h1ne : E₁.Nonempty) (h2ne : E₂.Nonempty)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E, 0 ≤ z e)
    (hb : ¬ 0 ≤ (baseLaw E z q a).cov) :
    ∃ (K : Ed V) (a' : Quad V),
      K.card < E.card ∧ K ⊆ E ∧ Function.Injective a' ∧ ¬ 0 ≤ (baseLaw K z q a').cov := by
  have hcardE : E₁.card + E₂.card = E.card := by
    rw [← card_union_of_disjoint h.disj_E, h.union_E]
  have hlt1 : E₁.card < E.card := by have := h2ne.card_pos; omega
  have hlt2 : E₂.card < E.card := by have := h1ne.card_pos; omega
  have hsub1 : E₁ ⊆ E := h.union_E ▸ subset_union_left
  have hsub2 : E₂ ⊆ E := h.union_E ▸ subset_union_right
  let sSet : Finset (Fin 4) := univ.filter fun i => a i ∈ S.erase v
  let tSet : Finset (Fin 4) := univ.filter fun i => a i ∈ T.erase v
  have hdisj_st : Disjoint sSet tSet := by
    rw [disjoint_left]
    intro i hs ht
    have hs' := (mem_filter.mp hs).2
    have ht' := (mem_filter.mp ht).2
    exact ne_of_mem_erase hs' (h.inter_eq (mem_of_mem_erase hs') (mem_of_mem_erase ht'))
  have hsum_le : sSet.card + tSet.card ≤ 4 := by
    rw [← card_union_of_disjoint hdisj_st]
    exact (card_le_univ _).trans (by simp)
  have hmemS_of_not_t (i : Fin 4) (hi : i ∉ tSet) : a i ∈ S := by
    have hU : a i ∈ S ∪ T := h.union_V.symm ▸ mem_univ _
    rcases mem_union.mp hU with hs | ht
    · exact hs
    · by_cases heq : a i = v
      · exact heq ▸ h.mem_S
      · exact absurd (show i ∈ tSet from mem_filter.mpr ⟨mem_univ i, mem_erase.mpr ⟨heq, ht⟩⟩) hi
  have hmemT_of_not_s (i : Fin 4) (hi : i ∉ sSet) : a i ∈ T := by
    have hU : a i ∈ S ∪ T := h.union_V.symm ▸ mem_univ _
    rcases mem_union.mp hU with hs | ht
    · by_cases heq : a i = v
      · exact heq ▸ h.mem_T
      · exact absurd (show i ∈ sSet from mem_filter.mpr ⟨mem_univ i, mem_erase.mpr ⟨heq, hs⟩⟩) hi
    · exact ht
  by_cases ht0 : tSet.card = 0
  · have hte : tSet = ∅ := card_eq_zero.mp ht0
    have haS (i : Fin 4) : a i ∈ S := hmemS_of_not_t i (by simp [hte])
    exact ⟨E₁, a, hlt1, hsub1, ha, mt (one_sep_drop_cov h z q a haS hq) hb⟩
  by_cases hs0 : sSet.card = 0
  · have hse : sSet = ∅ := card_eq_zero.mp hs0
    have haT (i : Fin 4) : a i ∈ T := hmemT_of_not_s i (by simp [hse])
    exact ⟨E₂, a, hlt2, hsub2, ha, mt (one_sep_drop_cov h.symm z q a haT hq) hb⟩
  by_cases ht1 : tSet.card = 1
  · obtain ⟨i, hi_eq⟩ := card_eq_one.mp ht1
    have hi_mem : i ∈ tSet := by rw [hi_eq]; exact mem_singleton_self i
    have hi : a i ∈ T.erase v := (mem_filter.mp hi_mem).2
    have hother (j : Fin 4) (hji : j ≠ i) : a j ∈ S :=
      hmemS_of_not_t j (by rw [hi_eq, mem_singleton]; exact hji)
    obtain ⟨a', ha', hnb⟩ := one_sep_single_mark_strict h z q a ha i hi hother hq hq' hz hb
    exact ⟨E₁, a', hlt1, hsub1, ha', hnb⟩
  by_cases hs1 : sSet.card = 1
  · obtain ⟨i, hi_eq⟩ := card_eq_one.mp hs1
    have hi_mem : i ∈ sSet := by rw [hi_eq]; exact mem_singleton_self i
    have hi : a i ∈ S.erase v := (mem_filter.mp hi_mem).2
    have hother (j : Fin 4) (hji : j ≠ i) : a j ∈ T :=
      hmemT_of_not_s j (by rw [hi_eq, mem_singleton]; exact hji)
    obtain ⟨a', ha', hnb⟩ := one_sep_single_mark_strict h.symm z q a ha i hi hother hq hq' hz hb
    exact ⟨E₂, a', hlt2, hsub2, ha', hnb⟩
  have h22 : sSet.card = 2 ∧ tSet.card = 2 := by omega
  have hpart : sSet ∪ tSet = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_union_of_disjoint hdisj_st, card_univ]; simp [h22])
  have mem_st (i : Fin 4) : i ∈ sSet ∨ i ∈ tSet := mem_union.mp (hpart.symm ▸ mem_univ i)
  have toS {i : Fin 4} (hi : i ∈ sSet) : a i ∈ S := mem_of_mem_erase (mem_filter.mp hi).2
  have toT {i : Fin 4} (hi : i ∈ tSet) : a i ∈ T := mem_of_mem_erase (mem_filter.mp hi).2
  exfalso
  rcases mem_st 0 with h0 | h0 <;> rcases mem_st 1 with h1 | h1 <;>
    rcases mem_st 2 with h2 | h2 <;> rcases mem_st 3 with h3 | h3
  · have : ({0, 1, 2, 3} : Finset (Fin 4)) ⊆ sSet := by intro x hx; fin_cases x <;> simp_all
    have := card_le_card this; simp [h22.1] at this
  · have : ({0, 1, 2} : Finset (Fin 4)) ⊆ sSet := by intro x hx; fin_cases x <;> simp_all
    have := card_le_card this; simp [h22.1] at this
  · have : ({0, 1, 3} : Finset (Fin 4)) ⊆ sSet := by intro x hx; fin_cases x <;> simp_all
    have := card_le_card this; simp [h22.1] at this
  · exact hb (by rw [one_sep_zero_cov h z q a (toS h0) (toS h1) (toT h2) (toT h3) hq])
  · have : ({0, 2, 3} : Finset (Fin 4)) ⊆ sSet := by intro x hx; fin_cases x <;> simp_all
    have := card_le_card this; simp [h22.1] at this
  · exact hb (one_sep_cross_cov h z q a (toS h0) (toS h2) (toT h1) (toT h3) hq hq' hz)
  · have hcr := one_sep_cross_cov h z q ![a 0, a 1, a 3, a 2] (toS h0) (toS h3) (toT h1) (toT h2) hq hq' hz
    rw [baseLaw_cov_swap23] at hcr; exact hb hcr
  · have : ({1, 2, 3} : Finset (Fin 4)) ⊆ tSet := by intro x hx; fin_cases x <;> simp_all
    have := card_le_card this; simp [h22.2] at this
  · have : ({1, 2, 3} : Finset (Fin 4)) ⊆ sSet := by intro x hx; fin_cases x <;> simp_all
    have := card_le_card this; simp [h22.1] at this
  · have hcr := one_sep_cross_cov h.symm z q ![a 0, a 1, a 3, a 2] (toT h0) (toT h3) (toS h1) (toS h2) hq hq' hz
    rw [baseLaw_cov_swap23] at hcr; exact hb hcr
  · exact hb (one_sep_cross_cov h.symm z q a (toT h0) (toT h2) (toS h1) (toS h3) hq hq' hz)
  · have : ({0, 2, 3} : Finset (Fin 4)) ⊆ tSet := by intro x hx; fin_cases x <;> simp_all
    have := card_le_card this; simp [h22.2] at this
  · exact hb (by rw [one_sep_zero_cov h.symm z q a (toT h0) (toT h1) (toS h2) (toS h3) hq])
  · have : ({0, 1, 3} : Finset (Fin 4)) ⊆ tSet := by intro x hx; fin_cases x <;> simp_all
    have := card_le_card this; simp [h22.2] at this
  · have : ({0, 1, 2} : Finset (Fin 4)) ⊆ tSet := by intro x hx; fin_cases x <;> simp_all
    have := card_le_card this; simp [h22.2] at this
  · have : ({0, 1, 2, 3} : Finset (Fin 4)) ⊆ tSet := by intro x hx; fin_cases x <;> simp_all
    have := card_le_card this; simp [h22.2] at this

def NoOneSep (E : Ed V) : Prop :=
  ∀ (v : V) (S T : Finset V) (E₁ E₂ : Ed V),
    OneSep E v S T E₁ E₂ → E₁ = ∅ ∨ E₂ = ∅

end OneSep

section TwoSep
variable {V : Type*} [Fintype V]

def intComps (T : Finset V) (u v : V) (A : Ed V) : ℕ :=
  (T.image (spanningGraph A).connectedComponentMk \
    {(spanningGraph A).connectedComponentMk u, (spanningGraph A).connectedComponentMk v}).card

structure TwoSep (E : Ed V) (u v : V) (S T : Finset V) (E₁ E₂ : Ed V) : Prop where
  ne_uv : u ≠ v
  union_V : S ∪ T = univ
  inter_V : S ∩ T = {u, v}
  union_E : E₁ ∪ E₂ = E
  disj_E : Disjoint E₁ E₂
  edges_1 : ∀ x y, s(x, y) ∈ E₁ → x ∈ S ∧ y ∈ S
  edges_2 : ∀ x y, s(x, y) ∈ E₂ → x ∈ T ∧ y ∈ T

lemma TwoSep.u_mem_S {E : Ed V} {u v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : TwoSep E u v S T E₁ E₂) : u ∈ S :=
  (mem_inter.mp (show u ∈ S ∩ T by rw [h.inter_V]; simp)).1

lemma TwoSep.v_mem_S {E : Ed V} {u v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : TwoSep E u v S T E₁ E₂) : v ∈ S :=
  (mem_inter.mp (show v ∈ S ∩ T by rw [h.inter_V]; simp)).1

lemma TwoSep.u_mem_T {E : Ed V} {u v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : TwoSep E u v S T E₁ E₂) : u ∈ T :=
  (mem_inter.mp (show u ∈ S ∩ T by rw [h.inter_V]; simp)).2

lemma TwoSep.v_mem_T {E : Ed V} {u v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : TwoSep E u v S T E₁ E₂) : v ∈ T :=
  (mem_inter.mp (show v ∈ S ∩ T by rw [h.inter_V]; simp)).2

lemma TwoSep.inter_eq {E : Ed V} {u v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : TwoSep E u v S T E₁ E₂) {x : V} (hx : x ∈ S) (hy : x ∈ T) : x = u ∨ x = v := by
  have := h.inter_V ▸ mem_inter.mpr ⟨hx, hy⟩
  simpa using this

omit [Fintype V] in
lemma reach_two_sep_false {u v : V} {S T : Finset V}
    (hI : ∀ x, x ∈ S → x ∈ T → x = u ∨ x = v)
    (_huS : u ∈ S) (_hvS : v ∈ S) {A₁ A₂ : Ed V}
    (ha : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x, y) ∈ A₂ → x ∈ T ∧ y ∈ T)
    (hnuv : ¬ CE u v A₂)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    CE x y (A₁ ∪ A₂) ↔ CE x y A₁ := by
  refine ⟨fun hc => ?_, inc_conn subset_union_left⟩
  let p₁ := (spanningGraph A₁).connectedComponentMk
  let g (t : V) :=
    if t ∈ S then p₁ t
    else if CE t u A₂ then p₁ u
    else p₁ v
  have hg_T (t : V) (ht : t ∈ T) : g t = if CE t u A₂ then p₁ u else p₁ v := by
    unfold g
    by_cases h : t ∈ S
    · rw [if_pos h]
      rcases hI t h ht with htu | htv
      · rw [htu, if_pos (show CE u u A₂ from SimpleGraph.Reachable.rfl)]
      · have hvu : ¬ CE v u A₂ := fun hh => hnuv hh.symm
        rw [htv, if_neg hvu]
    · exact if_neg h
  have he : g x = g y := walk_const g (by
    intro w z hwz
    rcases mem_union.mp hwz with h | h
    · obtain ⟨hw, hz⟩ := ha w z h
      simp only [g, if_pos hw, if_pos hz]
      exact SimpleGraph.ConnectedComponent.sound (mem_conn h)
    · obtain ⟨hw, hz⟩ := hb w z h
      rw [hg_T w hw, hg_T z hz]
      have hiff : CE w u A₂ ↔ CE z u A₂ :=
        ⟨fun g => (mem_conn h).symm.trans g, fun g => (mem_conn h).trans g⟩
      simp only [hiff]) hc
  simp only [g, if_pos hx, if_pos hy] at he
  exact SimpleGraph.ConnectedComponent.exact he

omit [Fintype V] in
lemma reach_two_sep_true {u v : V} {S T : Finset V}
    (hI : ∀ x, x ∈ S → x ∈ T → x = u ∨ x = v)
    {A₁ A₂ : Ed V}
    (ha : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x, y) ∈ A₂ → x ∈ T ∧ y ∈ T)
    (huv : CE u v A₂)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    CE x y (A₁ ∪ A₂) ↔ CE x y (insert s(u, v) A₁) := by
  constructor
  · intro hc
    let p₁ := (spanningGraph (insert s(u, v) A₁)).connectedComponentMk
    have hpuv : p₁ v = p₁ u :=
      SimpleGraph.ConnectedComponent.sound (mem_conn (mem_insert_self _ _)).symm
    let g (t : V) := if t ∈ S then p₁ t else p₁ u
    have hg_T (t : V) (ht : t ∈ T) : g t = p₁ u := by
      unfold g
      by_cases h : t ∈ S
      · rw [if_pos h]
        rcases hI t h ht with rfl | rfl
        · rfl
        · exact hpuv
      · exact if_neg h
    have he : g x = g y := walk_const g (by
      intro w z hwz
      rcases mem_union.mp hwz with h | h
      · obtain ⟨hw, hz⟩ := ha w z h
        simp only [g, if_pos hw, if_pos hz]
        exact SimpleGraph.ConnectedComponent.sound (inc_conn (subset_insert _ _) (mem_conn h))
      · obtain ⟨hw, hz⟩ := hb w z h
        rw [hg_T w hw, hg_T z hz]) hc
    simp only [g, if_pos hx, if_pos hy] at he
    exact SimpleGraph.ConnectedComponent.exact he
  · intro hc
    rw [conn_add_edge] at hc
    have huv' : CE u v (A₁ ∪ A₂) := inc_conn subset_union_right huv
    rcases hc with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact inc_conn subset_union_left h
    · exact (inc_conn subset_union_left h1).trans (huv'.trans (inc_conn subset_union_left h2).symm)
    · exact (inc_conn subset_union_left h1).trans (huv'.symm.trans (inc_conn subset_union_left h2).symm)

omit [Fintype V] in
lemma int_reach_two_sep {u v : V} {S T : Finset V}
    (hI : ∀ x, x ∈ S → x ∈ T → x = u ∨ x = v)
    {A₁ A₂ : Ed V}
    (ha : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x, y) ∈ A₂ → x ∈ T ∧ y ∈ T)
    {x : V} (hxT : x ∈ T) (hnu : ¬ CE x u A₂) (hnv : ¬ CE x v A₂) (y : V) :
    CE x y (A₁ ∪ A₂) ↔ y ∈ T ∧ CE x y A₂ := by
  constructor
  · intro hc
    let g (t : V) : Prop := t ∈ T ∧ CE x t A₂
    have he : g x = g y := walk_const g (by
      intro w z hwz
      rcases mem_union.mp hwz with h | h
      · obtain ⟨hw, hz⟩ := ha w z h
        have hfw : ¬ g w := by
          rintro ⟨hwT, hxw⟩
          rcases hI w hw hwT with rfl | rfl
          · exact hnu hxw
          · exact hnv hxw
        have hfz : ¬ g z := by
          rintro ⟨hzT, hxz⟩
          rcases hI z hz hzT with rfl | rfl
          · exact hnu hxz
          · exact hnv hxz
        exact propext (iff_of_false hfw hfz)
      · obtain ⟨hw, hz⟩ := hb w z h
        exact propext (by
          simp only [g, hw, hz, true_and]
          exact conn_equiv (mem_conn h) x)) hc
    exact he.mp ⟨hxT, SimpleGraph.Reachable.rfl⟩
  · rintro ⟨_, h⟩
    exact inc_conn subset_union_right h

omit [Fintype V] in
lemma inter_two_sep_reach {u v : V} {S T : Finset V}
    (hI : ∀ x, x ∈ S → x ∈ T → x = u ∨ x = v)
    {A₁ A₂ : Ed V}
    (ha : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x, y) ∈ A₂ → x ∈ T ∧ y ∈ T)
    {x y : V} (hx : x ∈ S) (hy : y ∈ T) (hc : CE x y (A₁ ∪ A₂)) :
    CE x u (A₁ ∪ A₂) ∨ CE x v (A₁ ∪ A₂) := by
  by_contra hno
  push Not at hno
  have hnu : ¬ CE y u A₂ := fun g => hno.1 (hc.trans (inc_conn subset_union_right g))
  have hnv : ¬ CE y v A₂ := fun g => hno.2 (hc.trans (inc_conn subset_union_right g))
  have hmem := (int_reach_two_sep hI ha hb hy hnu hnv x).mp hc.symm
  rcases hI x hx hmem.1 with rfl | rfl
  · exact hno.1 SimpleGraph.Reachable.rfl
  · exact hno.2 SimpleGraph.Reachable.rfl

lemma count_two_sep_core {u v : V} {S T : Finset V} (hU : S ∪ T = univ) (hI : S ∩ T = {u, v})
    {A₁ A₂ : Ed V}
    (ha : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x, y) ∈ A₂ → x ∈ T ∧ y ∈ T) :
    CC (A₁ ∪ A₂) =
      (S.image (spanningGraph (A₁ ∪ A₂)).connectedComponentMk).card + intComps T u v A₂ := by
  have huS : u ∈ S := (mem_inter.mp (show u ∈ S ∩ T by rw [hI]; simp)).1
  have hvS : v ∈ S := (mem_inter.mp (show v ∈ S ∩ T by rw [hI]; simp)).1
  have hI' (x : V) (hx : x ∈ S) (hy : x ∈ T) : x = u ∨ x = v := by
    have hm : x ∈ ({u, v} : Finset V) := by rw [← hI]; exact mem_inter.mpr ⟨hx, hy⟩
    simpa using hm
  let p := (spanningGraph (A₁ ∪ A₂)).connectedComponentMk
  let p₂ := (spanningGraph A₂).connectedComponentMk
  let T₀ : Finset V := T.filter fun x => ¬ CE x u A₂ ∧ ¬ CE x v A₂
  have hdisj : Disjoint (S.image p) (T₀.image p) := by
    rw [disjoint_left]
    intro c hcS hcT
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hcS
    obtain ⟨y, hy, hyx⟩ := mem_image.mp hcT
    have hy' := mem_filter.mp hy
    have hxy := SimpleGraph.ConnectedComponent.exact hyx.symm
    rcases inter_two_sep_reach hI' ha hb hx hy'.1 hxy with hcu | hcv
    · have hmem := (int_reach_two_sep hI' ha hb hy'.1 hy'.2.1 hy'.2.2 u).mp (hxy.symm.trans hcu)
      exact hy'.2.1 hmem.2
    · have hmem := (int_reach_two_sep hI' ha hb hy'.1 hy'.2.1 hy'.2.2 v).mp (hxy.symm.trans hcv)
      exact hy'.2.2 hmem.2
  have hU_img : S.image p ∪ T₀.image p = univ.image p := by
    ext c
    simp only [mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) <;> exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      have hxU : x ∈ S ∪ T := hU.symm ▸ mem_univ x
      rcases mem_union.mp hxU with hxS | hxT
      · exact Or.inl ⟨x, hxS, rfl⟩
      · by_cases hxu : CE x u A₂
        · exact Or.inl ⟨u, huS, SimpleGraph.ConnectedComponent.sound
            (inc_conn subset_union_right hxu.symm)⟩
        · by_cases hxv : CE x v A₂
          · exact Or.inl ⟨v, hvS, SimpleGraph.ConnectedComponent.sound
              (inc_conn subset_union_right hxv.symm)⟩
          · exact Or.inr ⟨x, mem_filter.mpr ⟨hxT, hxu, hxv⟩, rfl⟩
  have hT₀_img : T₀.image p₂ = T.image p₂ \ {p₂ u, p₂ v} := by
    ext c
    simp only [T₀, mem_sdiff, mem_image, mem_filter, mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨x, ⟨hxT, hnu, hnv⟩, rfl⟩
      exact ⟨⟨x, hxT, rfl⟩,
        fun h => hnu (SimpleGraph.ConnectedComponent.exact h),
        fun h => hnv (SimpleGraph.ConnectedComponent.exact h)⟩
    · rintro ⟨⟨x, hxT, rfl⟩, hnu, hnv⟩
      exact ⟨x, ⟨hxT,
        fun h => hnu (SimpleGraph.ConnectedComponent.sound h),
        fun h => hnv (SimpleGraph.ConnectedComponent.sound h)⟩, rfl⟩
  have hcard_T₀ : (T₀.image p).card = (T₀.image p₂).card := by
    refine counted_quotient p p₂ T₀ fun x hx y hy => ?_
    have hx' := mem_filter.mp hx
    simp only [p, p₂, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h => ((int_reach_two_sep hI' ha hb hx'.1 hx'.2.1 hx'.2.2 y).mp h).2,
           inc_conn subset_union_right⟩
  rw [← image_univ_card_eq_CC, ← hU_img, card_union_of_disjoint hdisj, hcard_T₀, hT₀_img]
  rfl

lemma count_two_sep_false {u v : V} {S T : Finset V} (hU : S ∪ T = univ) (hI : S ∩ T = {u, v})
    {A₁ A₂ : Ed V}
    (ha : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x, y) ∈ A₂ → x ∈ T ∧ y ∈ T)
    (hnuv : ¬ CE u v A₂) :
    CC (A₁ ∪ A₂) + Sᶜ.card = CC A₁ + intComps T u v A₂ := by
  have huS : u ∈ S := (mem_inter.mp (show u ∈ S ∩ T by rw [hI]; simp)).1
  have hvS : v ∈ S := (mem_inter.mp (show v ∈ S ∩ T by rw [hI]; simp)).1
  have hI' (x : V) (hx : x ∈ S) (hy : x ∈ T) : x = u ∨ x = v := by
    have hm : x ∈ ({u, v} : Finset V) := by rw [← hI]; exact mem_inter.mpr ⟨hx, hy⟩
    simpa using hm
  rw [count_two_sep_core hU hI ha hb]
  have hcS : (S.image (spanningGraph (A₁ ∪ A₂)).connectedComponentMk).card =
      (S.image (spanningGraph A₁).connectedComponentMk).card := by
    refine counted_quotient _ _ S fun x hx y hy => ?_
    simp only [SimpleGraph.ConnectedComponent.eq]
    exact reach_two_sep_false hI' huS hvS ha hb hnuv hx hy
  rw [hcS]
  have h1 := isolated_count ha
  omega

lemma count_two_sep_true {u v : V} {S T : Finset V} (hU : S ∪ T = univ) (hI : S ∩ T = {u, v})
    {A₁ A₂ : Ed V}
    (ha : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x, y) ∈ A₂ → x ∈ T ∧ y ∈ T)
    (huv : CE u v A₂) :
    CC (A₁ ∪ A₂) + Sᶜ.card = CC (insert s(u, v) A₁) + intComps T u v A₂ := by
  have huS : u ∈ S := (mem_inter.mp (show u ∈ S ∩ T by rw [hI]; simp)).1
  have hvS : v ∈ S := (mem_inter.mp (show v ∈ S ∩ T by rw [hI]; simp)).1
  have hI' (x : V) (hx : x ∈ S) (hy : x ∈ T) : x = u ∨ x = v := by
    have hm : x ∈ ({u, v} : Finset V) := by rw [← hI]; exact mem_inter.mpr ⟨hx, hy⟩
    simpa using hm
  rw [count_two_sep_core hU hI ha hb]
  have hcS : (S.image (spanningGraph (A₁ ∪ A₂)).connectedComponentMk).card =
      (S.image (spanningGraph (insert s(u, v) A₁)).connectedComponentMk).card := by
    refine counted_quotient _ _ S fun x hx y hy => ?_
    simp only [SimpleGraph.ConnectedComponent.eq]
    exact reach_two_sep_true hI' ha hb huv hx hy
  have ha' : ∀ x y, s(x, y) ∈ insert s(u, v) A₁ → x ∈ S ∧ y ∈ S := by
    intro x y h
    rcases mem_insert.mp h with h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨huS, hvS⟩
      · exact ⟨hvS, huS⟩
    · exact ha x y h
  rw [hcS]
  have h1 := isolated_count ha'
  omega

def twoSepM0 (T : Finset V) (u v : V) (E₂ : Ed V) (z : Sym2 V → ℝ) (q : ℝ) : ℝ :=
  ∑ A₂ ∈ E₂.powerset, (if ¬ CE u v A₂ then q ^ intComps T u v A₂ else 0) * ∏ e ∈ A₂, z e

def twoSepM1 (T : Finset V) (u v : V) (E₂ : Ed V) (z : Sym2 V → ℝ) (q : ℝ) : ℝ :=
  ∑ A₂ ∈ E₂.powerset, (if CE u v A₂ then q ^ intComps T u v A₂ else 0) * ∏ e ∈ A₂, z e

omit [Fintype V] in
lemma twoSepM0_pos (T : Finset V) {u v : V} (huv : u ≠ v) (E₂ : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hz : ∀ e ∈ E₂, 0 ≤ z e) :
    0 < twoSepM0 T u v E₂ z q := by
  have hmem : (∅ : Ed V) ∈ E₂.powerset := mem_powerset.mpr (empty_subset _)
  have hne : ¬ CE u v (∅ : Ed V) := missing_endpoint (fun _ => by simp) huv
  have hterm : 0 < (if ¬ CE u v (∅ : Ed V) then q ^ intComps T u v ∅ else 0) *
      ∏ e ∈ (∅ : Ed V), z e := by
    simp only [hne, not_false_eq_true, if_true, prod_empty, mul_one]
    exact pow_pos hq _
  refine lt_of_lt_of_le hterm (single_le_sum
    (f := fun A₂ => (if ¬ CE u v A₂ then q ^ intComps T u v A₂ else 0) * ∏ e ∈ A₂, z e)
    (fun A₂ hA₂ => mul_nonneg ?_
      (prod_nonneg fun e he => hz e (mem_powerset.mp hA₂ he))) hmem)
  split_ifs
  · exact le_rfl
  · exact pow_nonneg hq.le _

omit [Fintype V] in
lemma twoSepM1_nonneg (T : Finset V) (u v : V) (E₂ : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hz : ∀ e ∈ E₂, 0 ≤ z e) :
    0 ≤ twoSepM1 T u v E₂ z q := by
  refine sum_nonneg fun A₂ hA₂ => mul_nonneg ?_
    (prod_nonneg fun e he => hz e (mem_powerset.mp hA₂ he))
  by_cases hCE : CE u v A₂
  · rw [if_pos hCE]; exact pow_nonneg hq.le _
  · rw [if_neg hCE]

theorem μ_two_sep_expand {E : Ed V} {u v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : TwoSep E u v S T E₁ E₂) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : ∀ i, a i ∈ S) (X : Event V) (hX : Watches a X) :
    q ^ Sᶜ.card * μ E z q ∅ X =
      twoSepM0 T u v E₂ z q * μ E₁ z q ∅ X +
      twoSepM1 T u v E₂ z q * μ E₁ z q (insert s(u, v) ∅) X := by
  rw [← h.union_E]
  simp only [μ, empty_union, insert_union, twoSepM0, twoSepM1]
  rw [separate_sum h.disj_E, mul_sum,
      mul_comm (∑ A₂ ∈ E₂.powerset, _) (∑ A₁ ∈ E₁.powerset, _),
      mul_comm (∑ A₂ ∈ E₂.powerset, _) (∑ A₁ ∈ E₁.powerset, _),
      sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun A₁ hA₁ => ?_
  have hA₁' := mem_powerset.mp hA₁
  have ha1 : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S := fun x y g => h.edges_1 x y (hA₁' g)
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun A₂ hA₂ => ?_
  have hA₂' := mem_powerset.mp hA₂
  have ha2 : ∀ x y, s(x, y) ∈ A₂ → x ∈ T ∧ y ∈ T := fun x y g => h.edges_2 x y (hA₂' g)
  rw [prod_union (h.disj_E.mono hA₁' hA₂')]
  by_cases huv : CE u v A₂
  · have hcc := count_two_sep_true h.union_V h.inter_V ha1 ha2 huv
    have hpow : q ^ Sᶜ.card * q ^ CC (A₁ ∪ A₂) =
        q ^ intComps T u v A₂ * q ^ CC (insert s(u, v) A₁) := by
      rw [← pow_add, add_comm Sᶜ.card, hcc, pow_add, mul_comm]
    have hiff : X (A₁ ∪ A₂) ↔ X (insert s(u, v) A₁) :=
      hX _ _
        (reach_two_sep_true (fun _ hx hy => h.inter_eq hx hy) ha1 ha2 huv (ha 0) (ha 1))
        (reach_two_sep_true (fun _ hx hy => h.inter_eq hx hy) ha1 ha2 huv (ha 2) (ha 3))
    simp only [huv, not_true_eq_false, if_true, if_false, zero_mul, mul_zero, zero_add, hiff]
    by_cases hX1 : X (insert s(u, v) A₁)
    · simp only [hX1, if_true]; rw [← mul_assoc (q ^ Sᶜ.card), hpow]; ring
    · simp only [hX1, if_false]; ring
  · have hcc := count_two_sep_false h.union_V h.inter_V ha1 ha2 huv
    have hpow : q ^ Sᶜ.card * q ^ CC (A₁ ∪ A₂) =
        q ^ intComps T u v A₂ * q ^ CC A₁ := by
      rw [← pow_add, add_comm Sᶜ.card, hcc, pow_add, mul_comm]
    have hiff : X (A₁ ∪ A₂) ↔ X A₁ :=
      hX _ _
        (reach_two_sep_false (fun _ hx hy => h.inter_eq hx hy) h.u_mem_S h.v_mem_S ha1 ha2 huv (ha 0) (ha 1))
        (reach_two_sep_false (fun _ hx hy => h.inter_eq hx hy) h.u_mem_S h.v_mem_S ha1 ha2 huv (ha 2) (ha 3))
    simp only [huv, not_false_eq_true, if_true, if_false, zero_mul, mul_zero, add_zero, hiff]
    by_cases hX1 : X A₁
    · simp only [hX1, if_true]; rw [← mul_assoc (q ^ Sᶜ.card), hpow]; ring
    · simp only [hX1, if_false]; ring

omit [Fintype V] in
lemma two_sep_single_non_uv (T : Finset V) {u v x y : V} (huv : u ≠ v)
    (hne : s(x, y) ≠ s(u, v)) (z : Sym2 V → ℝ) (q : ℝ) :
    twoSepM1 T u v {s(x, y)} z q = 0 := by
  unfold twoSepM1
  refine sum_eq_zero fun A₂ hA₂ => ?_
  have hsub := mem_powerset.mp hA₂
  have hnc : ¬ CE u v A₂ := by
    intro hc
    have hu : u = x ∨ u = y := by
      by_contra hno; push Not at hno
      have hiso : ∀ t, s(u, t) ∉ A₂ := fun t ht => by
        have ht' := mem_singleton.mp (hsub ht)
        rcases Sym2.eq_iff.mp ht' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hno.1 h1
        · exact hno.2 h1
      exact missing_endpoint hiso huv hc
    have hv : v = x ∨ v = y := by
      by_contra hno; push Not at hno
      have hiso : ∀ t, s(v, t) ∉ A₂ := fun t ht => by
        have ht' := mem_singleton.mp (hsub ht)
        rcases Sym2.eq_iff.mp ht' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hno.1 h1
        · exact hno.2 h1
      exact missing_endpoint hiso huv.symm hc.symm
    apply hne
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl huv
  simp [hnc]

theorem two_sep_reduce_zero {E : Ed V} {u v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : TwoSep E u v S T E₁ E₂) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : ∀ i, a i ∈ S) (hq : 0 < q)
    (hm1 : twoSepM1 T u v E₂ z q = 0)
    (hc : 0 ≤ (baseLaw E₁ z q a).cov) :
    0 ≤ (baseLaw E z q a).cov := by
  refine cov_nonneg_of_scale E E₁ z z q (twoSepM0 T u v E₂ z q / q ^ Sᶜ.card) a ?_ hc
  intro X hX
  apply mul_left_cancel₀ (pow_ne_zero Sᶜ.card hq.ne')
  rw [μ_two_sep_expand h z q a ha X hX, hm1, zero_mul, add_zero]
  rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero Sᶜ.card hq.ne')]

theorem two_sep_reduce_edge {E : Ed V} {u v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : TwoSep E u v S T E₁ E₂) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : ∀ i, a i ∈ S) (hq : 0 < q) :
    let M₀ := twoSepM0 T u v E₂ z q
    let M₁ := twoSepM1 T u v E₂ z q
    let ze := M₁ / M₀
    let z'' := fun e =>
      if e = s(u, v) then (if s(u, v) ∈ E₁ then z e + ze + z e * ze else ze) else z e
    0 < M₀ → 0 < M₁ →
    0 ≤ (baseLaw (insert s(u, v) E₁) z'' q a).cov →
    0 ≤ (baseLaw E z q a).cov := by
  intro M₀ M₁ ze z'' hM0 _hM1 hc
  have hze : M₀ * ze = M₁ := mul_div_cancel₀ _ hM0.ne'
  refine cov_nonneg_of_scale E (insert s(u, v) E₁) z z'' q (M₀ / q ^ Sᶜ.card) a ?_ hc
  intro X hX
  apply mul_left_cancel₀ (pow_ne_zero Sᶜ.card hq.ne')
  rw [μ_two_sep_expand h z q a ha X hX]
  suffices hsuff : M₀ * μ E₁ z q ∅ X + M₁ * μ E₁ z q (insert s(u, v) ∅) X =
      M₀ * μ (insert s(u, v) E₁) z'' q ∅ X by
    rw [hsuff]
    rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero Sᶜ.card hq.ne')]
  by_cases huvE : s(u, v) ∈ E₁
  · let E₀ := E₁.erase s(u, v)
    have hE₀ : s(u, v) ∉ E₀ := notMem_erase _ _
    have hEeq : insert s(u, v) E₀ = E₁ := insert_erase huvE
    have hL : M₀ * μ E₁ z q ∅ X + M₁ * μ E₁ z q (insert s(u, v) ∅) X =
        M₀ * μ E₀ z q ∅ X + (M₀ * z s(u, v) + M₁ + M₁ * z s(u, v)) *
          μ E₀ z q (insert s(u, v) ∅) X := by
      rw [← hEeq, mass_insert E₀ z q ∅ X hE₀, mass_insert E₀ z q (insert s(u, v) ∅) X hE₀]
      have hidem : insert s(u, v) (insert s(u, v) ∅) = insert s(u, v) ∅ := insert_idem _ _
      rw [hidem]
      ring
    have hR : μ (insert s(u, v) E₁) z'' q ∅ X =
        μ E₀ z q ∅ X + (z s(u, v) + ze + z s(u, v) * ze) * μ E₀ z q (insert s(u, v) ∅) X := by
      rw [insert_eq_of_mem huvE, ← hEeq, mass_insert E₀ z'' q ∅ X hE₀]
      have hz_at : z'' s(u, v) = z s(u, v) + ze + z s(u, v) * ze := by simp [z'', huvE]
      have hcongr (I : Ed V) : μ E₀ z'' q I X = μ E₀ z q I X := by
        refine sum_congr rfl fun F hF => ?_
        congr 1
        exact prod_congr rfl fun e he => by
          unfold z''
          exact if_neg (fun heq : e = s(u, v) => hE₀ (heq ▸ mem_powerset.mp hF he))
      rw [hz_at, hcongr ∅, hcongr (insert s(u, v) ∅)]
    rw [hL, hR]
    linear_combination -(μ E₀ z q (insert s(u, v) ∅) X * (1 + z s(u, v))) * hze
  · rw [mass_insert E₁ z'' q ∅ X huvE]
    have hz_at : z'' s(u, v) = ze := by simp [z'', huvE]
    have hcongr (I : Ed V) : μ E₁ z'' q I X = μ E₁ z q I X := by
      refine sum_congr rfl fun F hF => ?_
      congr 1
      exact prod_congr rfl fun e he => by
        unfold z''
        exact if_neg (fun heq : e = s(u, v) => huvE (heq ▸ mem_powerset.mp hF he))
    rw [hz_at, hcongr ∅, hcongr (insert s(u, v) ∅)]
    linear_combination -(μ E₁ z q (insert s(u, v) ∅) X) * hze

theorem two_sep_reduce {E : Ed V} {u v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : TwoSep E u v S T E₁ E₂) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : ∀ i, a i ∈ S)
    (hbig : E₂.Nonempty ∧ E₂ ≠ {s(u, v)})
    (hl : ∀ x, s(x, x) ∉ E) (hq : 0 < q) (hz : ∀ e ∈ E, 0 < z e)
    (hb : ¬ 0 ≤ (baseLaw E z q a).cov) :
    ∃ (K : Ed V) (z' : Sym2 V → ℝ),
      K.card < E.card ∧ (∀ x, s(x, x) ∉ K) ∧ (∀ e ∈ K, 0 < z' e) ∧
      ¬ 0 ≤ (baseLaw K z' q a).cov := by
  have hz1 : ∀ e ∈ E₁, 0 < z e := fun e he => hz e (h.union_E ▸ mem_union_left _ he)
  have hz2 : ∀ e ∈ E₂, 0 ≤ z e := fun e he => (hz e (h.union_E ▸ mem_union_right _ he)).le
  have hl1 : ∀ x, s(x, x) ∉ E₁ := fun x hx => hl x (h.union_E ▸ mem_union_left _ hx)
  have hcardE : E₁.card + E₂.card = E.card := by
    rw [← card_union_of_disjoint h.disj_E, h.union_E]
  have hlt1 : E₁.card < E.card := by have := hbig.1.card_pos; omega
  let M₀ := twoSepM0 T u v E₂ z q
  let M₁ := twoSepM1 T u v E₂ z q
  have hM0 : 0 < M₀ := twoSepM0_pos T h.ne_uv E₂ z q hq hz2
  have hM1_nn : 0 ≤ M₁ := twoSepM1_nonneg T u v E₂ z q hq hz2
  by_cases hM1 : M₁ = 0
  · exact ⟨E₁, z, hlt1, hl1, hz1, mt (two_sep_reduce_zero h z q a ha hq hM1) hb⟩
  · have hM1_pos : 0 < M₁ := lt_of_le_of_ne hM1_nn (Ne.symm hM1)
    have hcard2 : 2 ≤ E₂.card := by
      have hpos := hbig.1.card_pos
      by_contra hlt2
      have h1 : E₂.card = 1 := by omega
      obtain ⟨e, he_eq⟩ := card_eq_one.mp h1
      induction e using Sym2.ind with
      | _ x y =>
        have hne : s(x, y) ≠ s(u, v) := fun heq => hbig.2 (by rw [he_eq, heq])
        exact hM1 (by
          show twoSepM1 T u v E₂ z q = 0
          rw [he_eq]
          exact two_sep_single_non_uv T h.ne_uv hne z q)
    let K := insert s(u, v) E₁
    have hK_lt : K.card < E.card := by
      have hle : K.card ≤ E₁.card + 1 := card_insert_le _ _
      omega
    have hlK : ∀ x, s(x, x) ∉ K := by
      intro x hx
      rcases mem_insert.mp hx with hx | hx
      · rcases Sym2.eq_iff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h.ne_uv (h1.symm.trans h2)
        · exact h.ne_uv (h2.symm.trans h1)
      · exact hl1 x hx
    let ze := M₁ / M₀
    have hze_pos : 0 < ze := div_pos hM1_pos hM0
    let z'' : Sym2 V → ℝ := fun e =>
      if e = s(u, v) then (if s(u, v) ∈ E₁ then z e + ze + z e * ze else ze) else z e
    have hz''_pos : ∀ e ∈ K, 0 < z'' e := by
      intro e he
      unfold z''
      by_cases heq : e = s(u, v)
      · subst heq; rw [if_pos rfl]
        by_cases hm' : s(u, v) ∈ E₁
        · rw [if_pos hm']; have := hz1 _ hm'; nlinarith
        · rw [if_neg hm']; exact hze_pos
      · rw [if_neg heq]
        rcases mem_insert.mp he with rfl | he
        · exact absurd rfl heq
        · exact hz1 _ he
    exact ⟨K, z'', hK_lt, hlK, hz''_pos,
      mt (two_sep_reduce_edge h z q a ha hq hM0 hM1_pos) hb⟩

def NoTwoTermBlob (E : Ed V) (a : Quad V) : Prop :=
  ∀ (u v : V) (S T : Finset V) (E₁ E₂ : Ed V),
    TwoSep E u v S T E₁ E₂ → (∀ i, a i ∈ S) → E₂ = ∅ ∨ E₂ = {s(u, v)}

end TwoSep

section UltraCore
variable {V : Type*} [Fintype V]

def UltraCore (E : Ed V) (a : Quad V) : Prop :=
  NoCenter E a ∧ NoMarkEdges E a ∧ AllConnected E a ∧ NoOneSep E ∧ NoTwoTermBlob E a

lemma ultra_core_unmarked_deg3 {E : Ed V} {a : Quad V}
    (ha : Function.Injective a) (hl : ∀ x, s(x, x) ∉ E)
    (hu : UltraCore E a) :
    UnmarkedDeg3 E a := by
  intro v hv ⟨u, hvu_mem⟩
  have hvu : v ≠ u := not_diag_of_loopless E hl hvu_mem
  by_contra hnot3
  push Not at hnot3
  by_cases hone : ∀ w, s(v, w) ∈ E → w = u
  · have hEeq : E = insert s(v, u) (trim E v) := insert_trim_one E v u hvu_mem hone
    let T : Finset V := {v, u}
    let S : Finset V := ({v} : Finset V)ᶜ
    have hosep : OneSep E u S T (trim E v) {s(v, u)} := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext x; simp only [S, T, mem_union, mem_compl, mem_singleton, mem_insert, mem_univ, iff_true]
        by_cases hx : x = v <;> simp [hx]
      · ext x; simp only [S, T, mem_inter, mem_compl, mem_singleton, mem_insert]
        constructor
        · rintro ⟨hx, rfl | rfl⟩
          · exact absurd rfl hx
          · rfl
        · rintro rfl; exact ⟨hvu.symm, Or.inr rfl⟩
      · ext e; conv_rhs => rw [hEeq]
        simp
      · rw [disjoint_left]; intro e he1 he2
        have := mem_singleton.mp he2; subst this; exact trimmed E v u he1
      · intro x y hxy
        have hn : v ∉ s(x, y) := (mem_filter.mp hxy).2
        simp only [S, mem_compl, mem_singleton]
        exact ⟨fun hx => hn (by simp [hx]), fun hy => hn (by simp [hy])⟩
      · intro x y hxy
        rcases Sym2.eq_iff.mp (mem_singleton.mp hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [T]
    rcases hu.2.2.2.1 u S T (trim E v) {s(v, u)} hosep with h1 | h2
    · rw [h1, insert_empty_eq] at hEeq
      have hreach (i : Fin 4) : a i ∈ ({v, u} : Finset V) := by
        by_contra hni
        simp only [mem_insert, mem_singleton, not_or] at hni
        have hiso : ∀ t, s(a i, t) ∉ E := fun t ht => by
          rw [hEeq] at ht
          rcases Sym2.eq_iff.mp (mem_singleton.mp ht) with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hni.1 h1
          · exact hni.2 h1
        obtain ⟨j, hji⟩ : ∃ j : Fin 4, j ≠ i := ⟨if i = 0 then 1 else 0, by fin_cases i <;> decide⟩
        have hij : CE (a j) (a i) E := (hu.2.2.1.1 j).symm.trans (hu.2.2.1.1 i)
        exact missing_endpoint hiso (ha.ne hji.symm) hij.symm
      have hsub : (univ.image a : Finset V) ⊆ {v, u} := by
        intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hreach i
      have hcard := card_le_card hsub
      rw [card_image_of_injective _ ha, card_univ] at hcard
      have h2le : ({v, u} : Finset V).card ≤ 2 := card_le_two
      simp at hcard
      omega
    · exact absurd h2 (singleton_ne_empty _)
  · push Not at hone
    obtain ⟨w, hvw_mem, hwu⟩ := hone
    have hvw : v ≠ w := not_diag_of_loopless E hl hvw_mem
    have hpair : ∀ x, s(v, x) ∈ E → x = u ∨ x = w := by
      intro x hx
      by_contra hc; push Not at hc
      exact hnot3 u w x hwu.symm hc.1.symm hc.2.symm hvu_mem hvw_mem hx
    have hEeq : E = insert s(v, u) (insert s(v, w) (trim E v)) :=
      insert_trim_pair E v u w hvu_mem hvw_mem hpair
    let E₂ : Ed V := {s(v, u), s(v, w)}
    let T : Finset V := {v, u, w}
    let S : Finset V := ({v} : Finset V)ᶜ
    have htsep : TwoSep E u w S T (trim E v) E₂ := by
      refine ⟨hwu.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext x; simp only [S, T, mem_union, mem_compl, mem_singleton, mem_insert, mem_univ, iff_true]
        by_cases hx : x = v <;> simp [hx]
      · ext x; simp only [S, T, mem_inter, mem_compl, mem_singleton, mem_insert]
        constructor
        · rintro ⟨hx, rfl | rfl | rfl⟩
          · exact absurd rfl hx
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hvu.symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨hvw.symm, Or.inr (Or.inr rfl)⟩
      · ext e; conv_rhs => rw [hEeq]
        simp [E₂]
      · rw [disjoint_left]; intro e he1 he2
        simp only [E₂, mem_insert, mem_singleton] at he2
        rcases he2 with rfl | rfl
        · exact trimmed E v u he1
        · exact trimmed E v w he1
      · intro x y hxy
        have hn : v ∉ s(x, y) := (mem_filter.mp hxy).2
        simp only [S, mem_compl, mem_singleton]
        exact ⟨fun hx => hn (by simp [hx]), fun hy => hn (by simp [hy])⟩
      · intro x y hxy
        simp only [E₂, mem_insert, mem_singleton] at hxy
        rcases hxy with hxy | hxy
        · rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [T]
        · rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [T]
    have haS (i : Fin 4) : a i ∈ S := mem_compl.mpr (notMem_singleton.mpr (hv i))
    rcases hu.2.2.2.2 u w S T (trim E v) E₂ htsep haS with h1 | h2
    · have : s(v, u) ∈ E₂ := by simp [E₂]
      rw [h1] at this; exact absurd this (notMem_empty _)
    · have : s(v, u) ∈ E₂ := by simp [E₂]
      rw [h2, mem_singleton] at this
      rcases Sym2.eq_iff.mp this with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hvu h1
      · exact hvw h1

theorem ultra_core_strong_core {E : Ed V} {a : Quad V}
    (ha : Function.Injective a) (hl : ∀ x, s(x, x) ∉ E)
    (hu : UltraCore E a) :
    StrongCore E a :=
  ⟨hu.1, hu.2.1, ultra_core_unmarked_deg3 ha hl hu⟩

theorem ultra_core_marks_deg2 {E : Ed V} {a : Quad V}
    (ha : Function.Injective a) (hl : ∀ x, s(x, x) ∉ E)
    (hu : UltraCore E a) :
    ∀ i : Fin 4, ∃ u₁ u₂, u₁ ≠ u₂ ∧ s(a i, u₁) ∈ E ∧ s(a i, u₂) ∈ E := by
  intro i
  obtain ⟨j, hij⟩ : ∃ j : Fin 4, j ≠ i := ⟨if i = 0 then 1 else 0, by fin_cases i <;> decide⟩
  have hreach_ij : CE (a i) (a j) E := (hu.2.2.1.1 i).symm.trans (hu.2.2.1.1 j)
  obtain ⟨v, hv⟩ : ∃ v, s(a i, v) ∈ E := by
    by_contra hno; push Not at hno
    exact missing_endpoint hno (ha.ne hij.symm) hreach_ij
  by_contra hnot2; push Not at hnot2
  have hone (w : V) (hw : s(a i, w) ∈ E) : w = v := by
    by_contra hne
    exact hnot2 v w (Ne.symm hne) hv hw
  have hav : a i ≠ v := not_diag_of_loopless E hl hv
  have hEeq : E = insert s(a i, v) (trim E (a i)) := insert_trim_one E (a i) v hv hone
  let T : Finset V := {a i, v}
  let S : Finset V := ({a i} : Finset V)ᶜ
  have hosep : OneSep E v S T (trim E (a i)) {s(a i, v)} := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext x; simp only [S, T, mem_union, mem_compl, mem_singleton, mem_insert, mem_univ, iff_true]
      by_cases hx : x = a i <;> simp [hx]
    · ext x; simp only [S, T, mem_inter, mem_compl, mem_singleton, mem_insert]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · exact absurd rfl hx
        · rfl
      · rintro rfl; exact ⟨hav.symm, Or.inr rfl⟩
    · ext e; conv_rhs => rw [hEeq]
      simp
    · rw [disjoint_left]; intro e he1 he2
      have := mem_singleton.mp he2; subst this; exact trimmed E (a i) v he1
    · intro x y hxy
      have hn : a i ∉ s(x, y) := (mem_filter.mp hxy).2
      simp only [S, mem_compl, mem_singleton]
      exact ⟨fun hx => hn (by simp [hx]), fun hy => hn (by simp [hy])⟩
    · intro x y hxy
      rcases Sym2.eq_iff.mp (mem_singleton.mp hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [T]
  rcases hu.2.2.2.1 v S T (trim E (a i)) {s(a i, v)} hosep with h1 | h2
  · rw [h1, insert_empty_eq] at hEeq
    have hreach (k : Fin 4) : a k ∈ ({a i, v} : Finset V) := by
      by_contra hnk
      simp only [mem_insert, mem_singleton, not_or] at hnk
      have hiso : ∀ t, s(a k, t) ∉ E := fun t ht => by
        rw [hEeq] at ht
        rcases Sym2.eq_iff.mp (mem_singleton.mp ht) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hnk.1 h1
        · exact hnk.2 h1
      exact missing_endpoint hiso (fun heq => hnk.1 heq) ((hu.2.2.1.1 i).symm.trans (hu.2.2.1.1 k)).symm
    have hsub : (univ.image a : Finset V) ⊆ {a i, v} := by
      intro x hx; obtain ⟨k, _, rfl⟩ := mem_image.mp hx; exact hreach k
    have hcard := card_le_card hsub
    rw [card_image_of_injective _ ha, card_univ] at hcard
    have h2le : ({a i, v} : Finset V).card ≤ 2 := card_le_two
    simp at hcard
    omega
  · exact absurd h2 (singleton_ne_empty _)

theorem ultra_descend (q : ℝ) (hq : 0 < q) (hq' : q < 1) (m : ℕ) :
    ∀ (K : Ed V) (z : Sym2 V → ℝ) (a : Quad V),
      K.card = m → Function.Injective a → (∀ x, s(x, x) ∉ K) → (∀ e ∈ K, 0 < z e) →
      ¬ 0 ≤ (baseLaw K z q a).cov →
      ∃ (L : Ed V) (z' : Sym2 V → ℝ) (a' : Quad V),
        L.card ≤ K.card ∧ Function.Injective a' ∧ (∀ x, s(x, x) ∉ L) ∧
        (∀ e ∈ L, 0 < z' e) ∧ UltraCore L a' ∧ ¬ 0 ≤ (baseLaw L z' q a').cov := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro K z a hm ha hl hz hb
    have hznn : ∀ e ∈ K, 0 ≤ z e := fun e he => (hz e he).le
    by_cases hme : NoMarkEdges K a
    swap
    · unfold NoMarkEdges at hme; push Not at hme
      obtain ⟨i, j, hij⟩ := hme
      have hij' : i ≠ j := fun h => hl (a i) (h ▸ hij)
      let K' := K.erase s(a i, a j)
      have hKeq : insert s(a i, a j) K' = K := insert_erase hij
      have hlt : K'.card < m := hm ▸ card_erase_lt_of_mem hij
      have hn : ¬ 0 ≤ (baseLaw K' z q a).cov := by
        intro hc; apply hb; rw [← hKeq]
        exact mark_edge_any K' z q a ha hq hq' i j hij'
          (fun e he => (hz e (hKeq ▸ he)).le) (notMem_erase _ _) hc
      obtain ⟨L, z', a', hle, ha', hl', hz', huc, hnb⟩ :=
        ih K'.card hlt K' z a rfl ha (fun x hx => hl x (erase_subset _ _ hx))
          (fun e he => hz e (erase_subset _ _ he)) hn
      exact ⟨L, z', a', hle.trans (card_erase_le), ha', hl', hz', huc, hnb⟩
    by_cases hnc : NoCenter K a
    swap
    · unfold NoCenter at hnc; push Not at hnc
      obtain ⟨v, hv, u, hu, hh⟩ := hnc
      have hs : Center K a v := ⟨hv, fun x hx => by
        have := hh x hx; unfold Unmarked at this; push Not at this; exact this⟩
      have hk : trim K v ⊂ K := (Finset.ssubset_iff_of_subset (trim_sub K v)).mpr
        ⟨_, hu, trimmed K v u⟩
      have hn : ¬ 0 ≤ (baseLaw (trim K v) z q a).cov :=
        mt (star_between z q v a (trimmed K v) hv ha hk.1 (subset_star hs) hq hq' hznn) hb
      obtain ⟨L, z', a', hle, ha', hl', hz', huc, hnb⟩ :=
        ih (trim K v).card (hm ▸ card_lt_card hk) (trim K v) z a rfl ha
          (fun x hx => hl x (trim_sub K v hx))
          (fun e he => hz e (trim_sub K v he)) hn
      exact ⟨L, z', a', hle.trans (card_le_card hk.1), ha', hl', hz', huc, hnb⟩
    by_cases hac : AllConnected K a
    swap
    · have h01 : CE (a 0) (a 1) K := by
        by_contra hc; exact hb (by rw [cov_zero_of_unreach_01 K z q a hc])
      have h23 : CE (a 2) (a 3) K := by
        by_contra hc; exact hb (by rw [cov_zero_of_unreach_23 K z q a hc])
      have h02 : CE (a 0) (a 2) K := by
        by_contra hc
        have h03 : ¬ CE (a 0) (a 3) K := fun g => hc (g.trans h23.symm)
        have h12 : ¬ CE (a 1) (a 2) K := fun g => hc (h01.trans g)
        have h13 : ¬ CE (a 1) (a 3) K := fun g => hc (h01.trans (g.trans h23.symm))
        exact hb (by rw [cov_zero_of_sep_pairs K z q a hc h03 h12 h13 hq])
      have hmarks : ∀ i : Fin 4, CE (a 0) (a i) K := fun i => by
        fin_cases i
        · exact SimpleGraph.Reachable.rfl
        · exact h01
        · exact h02
        · exact h02.trans h23
      have hbad : ∃ x y, s(x, y) ∈ K ∧ ¬ CE (a 0) x K := by
        by_contra hno; push Not at hno; exact hac ⟨hmarks, hno⟩
      obtain ⟨x₀, y₀, hxy₀, hnx₀⟩ := hbad
      let S : Finset V := univ.filter fun x => CE (a 0) x K
      let K₁ : Ed V := K.filter fun e => ∀ x ∈ e, x ∈ S
      have hsub : K₁ ⊆ K := filter_subset _ _
      have hnotmem : s(x₀, y₀) ∉ K₁ := fun hh =>
        hnx₀ (mem_filter.mp ((mem_filter.mp hh).2 x₀ (by simp))).2
      have hlt : K₁.card < m := hm ▸ card_lt_card
        ((Finset.ssubset_iff_of_subset hsub).mpr ⟨_, hxy₀, hnotmem⟩)
      have haS (i : Fin 4) : a i ∈ S := mem_filter.mpr ⟨mem_univ _, hmarks i⟩
      have hn : ¬ 0 ≤ (baseLaw K₁ z q a).cov :=
        mt (drop_irrelevant_comp K z q a hq haS) hb
      obtain ⟨L, z', a', hle, ha', hl', hz', huc, hnb⟩ :=
        ih K₁.card hlt K₁ z a rfl ha (fun x hx => hl x (hsub hx))
          (fun e he => hz e (hsub he)) hn
      exact ⟨L, z', a', hle.trans (card_le_card hsub), ha', hl', hz', huc, hnb⟩
    by_cases h1s : NoOneSep K
    swap
    · unfold NoOneSep at h1s; push Not at h1s
      obtain ⟨v, S, T, E₁, E₂, hosep, h1ne, h2ne⟩ := h1s
      obtain ⟨K', a', hlt, hsub, ha', hn⟩ :=
        one_sep_reduce hosep z q a ha h1ne h2ne hq hq' hznn hb
      obtain ⟨L, z', a'', hle, ha'', hl', hz', huc, hnb⟩ :=
        ih K'.card (hm ▸ hlt) K' z a' rfl ha' (fun x hx => hl x (hsub hx))
          (fun e he => hz e (hsub he)) hn
      exact ⟨L, z', a'', hle.trans hlt.le, ha'', hl', hz', huc, hnb⟩
    by_cases h2s : NoTwoTermBlob K a
    · exact ⟨K, z, a, le_rfl, ha, hl, hz, ⟨hnc, hme, hac, h1s, h2s⟩, hb⟩
    · unfold NoTwoTermBlob at h2s; push Not at h2s
      obtain ⟨u, v, S, T, E₁, E₂, htsep, haS, hne1, hne2⟩ := h2s
      obtain ⟨K', z'', hlt, hlK', hz'', hn⟩ :=
        two_sep_reduce htsep z q a haS ⟨hne1, hne2⟩ hl hq hz hb
      obtain ⟨L, z', a', hle, ha', hl', hz', huc, hnb⟩ :=
        ih K'.card (hm ▸ hlt) K' z'' a rfl ha hlK' hz'' hn
      exact ⟨L, z', a', hle.trans hlt.le, ha', hl', hz', huc, hnb⟩

theorem ultra_core_witness (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ) (a : Quad V)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (h : ¬ CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)) :
    ∃ (H : SimpleGraph V) (z' : Sym2 V → ℝ) (a' : Quad V),
      H.edgeFinset.card ≤ G.edgeFinset.card ∧ (∀ e ∈ H.edgeSet, 0 < z' e) ∧
      Function.Injective a' ∧ UltraCore H.edgeFinset a' ∧
      StrongCore H.edgeFinset a' ∧
      (∀ i : Fin 4, ∃ u₁ u₂, u₁ ≠ u₂ ∧ s(a' i, u₁) ∈ H.edgeFinset ∧ s(a' i, u₂) ∈ H.edgeFinset) ∧
      ¬ CorrelationInequality H q z' (a' 0) (a' 1) (a' 2) (a' 3) := by
  rw [graph_iff] at h
  have hl : ∀ x, s(x, x) ∉ G.edgeFinset :=
    fun x hx => G.loopless.irrefl x (SimpleGraph.mem_edgeFinset.mp hx)
  obtain ⟨L, z', a', hle, ha', hl', hz', huc, hnb⟩ :=
    ultra_descend q hq hq' G.edgeFinset.card G.edgeFinset z a rfl ha hl
      (fun e he => hz e (SimpleGraph.mem_edgeFinset.mp he)) h
  have hH : ∀ (inst : Fintype (SimpleGraph.fromEdgeSet (L : Set (Sym2 V))).edgeSet),
      @SimpleGraph.edgeFinset V (SimpleGraph.fromEdgeSet (L : Set (Sym2 V))) inst = L :=
    fun inst => @fromEdgeSet_edgeFinset_eq V L hl' inst
  refine ⟨SimpleGraph.fromEdgeSet (L : Set (Sym2 V)), z', a', ?_, ?_, ha', ?_, ?_, ?_, ?_⟩
  · rw [hH _]; exact hle
  · intro e he; exact hz' e (hH _ ▸ SimpleGraph.mem_edgeFinset.mpr he)
  · rw [hH _]; exact huc
  · rw [hH _]; exact ultra_core_strong_core ha' hl' huc
  · rw [hH _]; exact ultra_core_marks_deg2 ha' hl' huc
  · rw [graph_iff, hH _]; exact hnb

def UltraCoreTarget : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
    0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
    ∀ a : Quad V, Function.Injective a → UltraCore G.edgeFinset a →
      CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)

universe u

theorem ultra_core_iff : Target.{u} ↔ UltraCoreTarget.{u} := by
  constructor
  · intro h W _ G q z hq hq' hz a ha _
    exact h W G q z hq hq' hz (a 0) (a 1) (a 2) (a 3)
      (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
      (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
  intro h W _ G q z hq hq' hz a b c d h₁ h₂ h₃ h₄ h₅ h₆
  let u : Quad W := ![a, b, c, d]
  have hu : Function.Injective u := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [u] <;> grind
  by_contra ht
  obtain ⟨H, z', a', _, hz', ha', huc, _, _, hf⟩ := ultra_core_witness G q z u hu hq hq' hz ht
  exact hf (h W H q z' hq hq' hz' a' ha' huc)

theorem strong_core_iff_ultra_core : StrongCoreTarget.{u} ↔ UltraCoreTarget.{u} :=
  strong_core_iff.{u}.symm.trans ultra_core_iff.{u}

end UltraCore
end RC.Hub
