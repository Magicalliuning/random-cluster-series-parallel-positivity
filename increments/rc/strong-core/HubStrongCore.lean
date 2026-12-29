import HubCoreReduction

/-!
Strengthen the four-arm core equivalence at fixed q ∈ (0, 1).
1. Adding any edge between two of the four marks (same pair or cross pair)
   preserves nonnegative covariance, using HubFaces.ag and HubFaces.cg for
   cross pairs and a direct identity for same-pair edges.
2. Suppressing unmarked vertices of degree 1 or 2 (merging parallel edges
   with positive effective weights) preserves the covariance sign.
Consequently, the four-point conjecture is equivalent to its restriction to
graphs where {a,b,c,d} is an independent set and every nonisolated unmarked
vertex has degree at least 3 and at least one unmarked neighbor.
-/

noncomputable section
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

section Algebraic

lemma cov_add_scale (x y : Law) (c : ℝ) :
    (⟨x.D + c * y.D, x.U + c * y.U, x.V + c * y.V, x.W + c * y.W, 0⟩ : Law).cov =
      x.cov + c * phi x y + c ^ 2 * y.cov := by
  unfold Law.cov phi
  ring

lemma phi_w00_w03 (q : ℝ) (z : ℕ → ℝ) :
    phi (w00 q z) (w03 q z) =
      q * (w00 q z).cov + ((w00 q z).D + (w00 q z).V) * (w00 q z).J := by
  unfold phi Law.cov w00 w03
  ring

lemma cov_w03 (q : ℝ) (z : ℕ → ℝ) : (w03 q z).cov = 0 := by
  unfold Law.cov w03
  ring

end Algebraic

section GraphOps
variable {V : Type*} [Finite V]

omit [Finite V] in
lemma watches_of_unmarked (a : Quad V) (v : V) (hv : Unmarked a v) :
    ∀ u, ∀ (U W : Ed V), (∀ x y, CE x y U ↔ CE (redirect v u x) (redirect v u y) W) →
      (CE (a 0) (a 1) U ↔ CE (a 0) (a 1) W) ∧ (CE (a 2) (a 3) U ↔ CE (a 2) (a 3) W) := by
  intro u U W hp
  have r (i : Fin 4) : redirect v u (a i) = a i := by unfold redirect; exact if_neg (hv i)
  constructor
  · simpa only [r] using hp (a 0) (a 1)
  · simpa only [r] using hp (a 2) (a 3)

lemma readLaw_insert_pin (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (i j : Fin 4) (he : s(a i, a j) ∉ E) (hq : 0 < q) :
    let x := w00 q (masses E z q a)
    let y := profile q (masses E z q a) [(i, j)] 0 1 2 3
    let c := z s(a i, a j) / q
    (baseLaw (insert s(a i, a j) E) z q a).cov =
      x.cov + c * phi x y + c ^ 2 * y.cov := by
  intro x y c
  have hx : readLaw E z q ∅ (a 0) (a 1) (a 2) (a 3) = x := by
    change readLaw E z q (pins a []) (a 0) (a 1) (a 2) (a 3) = w00 q (masses E z q a)
    have h := profile_law E z q a [] 0 1 2 3
    simp only [List.length_nil, pow_zero] at h
    rw [row_w00] at h
    rw [← h]
    apply law_ext <;> simp [Law.scale]
  have hy : readLaw E z q (pins a [(i, j)]) (a 0) (a 1) (a 2) (a 3) = y.scale q⁻¹ := by
    have h : (readLaw E z q (pins a [(i, j)]) (a 0) (a 1) (a 2) (a 3)).scale q = y := by
      simpa only [List.length_singleton, pow_one, y] using profile_law E z q a [(i, j)] 0 1 2 3
    rw [← h]
    apply law_ext <;> simp [Law.scale, inv_mul_cancel_left₀ hq.ne']
  have hpins : pins a [(i, j)] = insert s(a i, a j) ∅ := rfl
  have hm (X : Event V) :
      μ (insert s(a i, a j) E) z q ∅ X =
        μ E z q ∅ X + c * (q * μ E z q (pins a [(i, j)]) X) := by
    rw [mass_insert E z q ∅ X he, hpins]
    dsimp only [c]
    rw [← mul_assoc, div_mul_cancel₀ _ hq.ne']
  have heq :
      baseLaw (insert s(a i, a j) E) z q a =
        ⟨x.D + c * y.D, x.U + c * y.U, x.V + c * y.V, x.W + c * y.W,
         (baseLaw (insert s(a i, a j) E) z q a).J⟩ := by
    have hyD : q * (readLaw E z q (pins a [(i, j)]) (a 0) (a 1) (a 2) (a 3)).D = y.D := by
      rw [hy]; simp [Law.scale, mul_inv_cancel_left₀ hq.ne']
    have hyU : q * (readLaw E z q (pins a [(i, j)]) (a 0) (a 1) (a 2) (a 3)).U = y.U := by
      rw [hy]; simp [Law.scale, mul_inv_cancel_left₀ hq.ne']
    have hyV : q * (readLaw E z q (pins a [(i, j)]) (a 0) (a 1) (a 2) (a 3)).V = y.V := by
      rw [hy]; simp [Law.scale, mul_inv_cancel_left₀ hq.ne']
    have hyW : q * (readLaw E z q (pins a [(i, j)]) (a 0) (a 1) (a 2) (a 3)).W = y.W := by
      rw [hy]; simp [Law.scale, mul_inv_cancel_left₀ hq.ne']
    have hD : (baseLaw (insert s(a i, a j) E) z q a).D = x.D + c * y.D := by
      rw [← congrArg Law.D hx, ← hyD]; simpa only [baseLaw, readLaw] using hm _
    have hU : (baseLaw (insert s(a i, a j) E) z q a).U = x.U + c * y.U := by
      rw [← congrArg Law.U hx, ← hyU]; simpa only [baseLaw, readLaw] using hm _
    have hV : (baseLaw (insert s(a i, a j) E) z q a).V = x.V + c * y.V := by
      rw [← congrArg Law.V hx, ← hyV]; simpa only [baseLaw, readLaw] using hm _
    have hW : (baseLaw (insert s(a i, a j) E) z q a).W = x.W + c * y.W := by
      rw [← congrArg Law.W hx, ← hyW]; simpa only [baseLaw, readLaw] using hm _
    exact law_ext hD hU hV hW rfl
  rw [heq]
  have hcov :
      (⟨x.D + c * y.D, x.U + c * y.U, x.V + c * y.V, x.W + c * y.W,
        (baseLaw (insert s(a i, a j) E) z q a).J⟩ : Law).cov =
      (⟨x.D + c * y.D, x.U + c * y.U, x.V + c * y.V, x.W + c * y.W, 0⟩ : Law).cov := rfl
  rw [hcov, cov_add_scale]

theorem mark_edge_same_01 (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (hq : 0 < q) (hz : ∀ e ∈ insert s(a 0, a 1) E, 0 ≤ z e)
    (he : s(a 0, a 1) ∉ E) (h : 0 ≤ (baseLaw E z q a).cov) :
    0 ≤ (baseLaw (insert s(a 0, a 1) E) z q a).cov := by
  rw [readLaw_insert_pin E z q a 0 1 he hq, row_w03, cov_w03, phi_w00_w03]
  have hm := masses_nn E z q hq (fun e hi => hz e (mem_insert_of_mem hi)) a
  have hc : 0 ≤ z s(a 0, a 1) / q := div_nonneg (hz _ (mem_insert_self _ _)) hq.le
  rw [read_base] at h
  have hDV : 0 ≤ (w00 q (masses E z q a)).D + (w00 q (masses E z q a)).V := by
    simp only [w00]
    have := hm 5; have := hm 6; have := hm 7; have := hm 8; have := hm 9
    have := hm 10; have := hm 11; have := hm 12; have := hm 13; have := hm 14
    linarith
  have hJ : 0 ≤ (w00 q (masses E z q a)).J := by
    simp only [w00]; linarith [hm 6, hm 8]
  have hphi : 0 ≤ q * (w00 q (masses E z q a)).cov +
      ((w00 q (masses E z q a)).D + (w00 q (masses E z q a)).V) * (w00 q (masses E z q a)).J :=
    add_nonneg (mul_nonneg hq.le h) (mul_nonneg hDV hJ)
  have hmul : 0 ≤ z s(a 0, a 1) / q *
      (q * (w00 q (masses E z q a)).cov +
        ((w00 q (masses E z q a)).D + (w00 q (masses E z q a)).V) * (w00 q (masses E z q a)).J) :=
    mul_nonneg hc hphi
  linarith

theorem mark_edge_cross_02 (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ insert s(a 0, a 2) E, 0 ≤ z e)
    (he : s(a 0, a 2) ∉ E) (h : 0 ≤ (baseLaw E z q a).cov) :
    0 ≤ (baseLaw (insert s(a 0, a 2) E) z q a).cov := by
  rw [readLaw_insert_pin E z q a 0 2 he hq, row_w05]
  have hel := eligible_graph E z q a ha hq hq' (fun e hi => hz e (mem_insert_of_mem hi)) h
  have hf := faces hel
  have hc : 0 ≤ z s(a 0, a 2) / q := div_nonneg (hz _ (mem_insert_self _ _)) hq.le
  exact add_nonneg (add_nonneg hf.ca (mul_nonneg hc hf.ag)) (mul_nonneg (sq_nonneg _) hf.cg)

lemma baseLaw_cov_swap01 (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) :
    (baseLaw E z q ![a 1, a 0, a 2, a 3]).cov = (baseLaw E z q a).cov := by
  have he (x y : V) : CE x y = CE y x :=
    funext fun F => propext ⟨fun h => h.symm, fun h => h.symm⟩
  simp [baseLaw, readLaw, Law.cov, he]

lemma baseLaw_cov_swap23 (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) :
    (baseLaw E z q ![a 0, a 1, a 3, a 2]).cov = (baseLaw E z q a).cov := by
  have he (x y : V) : CE x y = CE y x :=
    funext fun F => propext ⟨fun h => h.symm, fun h => h.symm⟩
  simp [baseLaw, readLaw, Law.cov, he]

lemma baseLaw_cov_swapPairs (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) :
    (baseLaw E z q ![a 2, a 3, a 0, a 1]).cov = (baseLaw E z q a).cov := by
  have h : (baseLaw E z q ![a 2, a 3, a 0, a 1]) = (baseLaw E z q a).turn := by
    simp only [baseLaw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact (readLaw_turn E z q ∅ (a 0) (a 1) (a 2) (a 3)).symm
  rw [h]
  unfold Law.cov Law.turn
  ring

theorem mark_edge_any (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1)
    (i j : Fin 4) (hij : i ≠ j)
    (hz : ∀ e ∈ insert s(a i, a j) E, 0 ≤ z e)
    (he : s(a i, a j) ∉ E) (h : 0 ≤ (baseLaw E z q a).cov) :
    0 ≤ (baseLaw (insert s(a i, a j) E) z q a).cov := by
  have inj_perm (p : Fin 4 → Fin 4) (hp : Function.Injective p) :
      Function.Injective (fun k => a (p k)) := ha.comp hp
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact mark_edge_same_01 E z q a hq hz he h
  · exact mark_edge_cross_02 E z q a ha hq hq' hz he h
  · let a' : Quad V := ![a 0, a 1, a 3, a 2]
    have ha' : Function.Injective a' := by
      intro x y; fin_cases x <;> fin_cases y <;> simp [a', ha.eq_iff]
    have hz' : ∀ e ∈ insert s(a' 0, a' 2) E, 0 ≤ z e := by simpa [a'] using hz
    have he' : s(a' 0, a' 2) ∉ E := by simpa [a'] using he
    have h' : 0 ≤ (baseLaw E z q a').cov := by simpa [a', baseLaw_cov_swap23] using h
    have res := mark_edge_cross_02 E z q a' ha' hq hq' hz' he' h'
    simpa [a', baseLaw_cov_swap23] using res
  · rw [Sym2.eq_swap] at hz he ⊢
    exact mark_edge_same_01 E z q a hq hz he h
  · exact absurd rfl hij
  · let a' : Quad V := ![a 1, a 0, a 2, a 3]
    have ha' : Function.Injective a' := by
      intro x y; fin_cases x <;> fin_cases y <;> simp [a', ha.eq_iff]
    have hz' : ∀ e ∈ insert s(a' 0, a' 2) E, 0 ≤ z e := by simpa [a'] using hz
    have he' : s(a' 0, a' 2) ∉ E := by simpa [a'] using he
    have h' : 0 ≤ (baseLaw E z q a').cov := by simpa [a', baseLaw_cov_swap01] using h
    have res := mark_edge_cross_02 E z q a' ha' hq hq' hz' he' h'
    simpa [a', baseLaw_cov_swap01] using res
  · let a' : Quad V := ![a 1, a 0, a 3, a 2]
    have ha' : Function.Injective a' := by
      intro x y; fin_cases x <;> fin_cases y <;> simp [a', ha.eq_iff]
    have hsw (K : Ed V) : (baseLaw K z q a').cov = (baseLaw K z q a).cov := by
      have : a' = ![![a 1, a 0, a 2, a 3] 0, ![a 1, a 0, a 2, a 3] 1,
                      ![a 1, a 0, a 2, a 3] 3, ![a 1, a 0, a 2, a 3] 2] := by
        funext k; fin_cases k <;> rfl
      rw [this, baseLaw_cov_swap23, baseLaw_cov_swap01]
    have hz' : ∀ e ∈ insert s(a' 0, a' 2) E, 0 ≤ z e := by simpa [a'] using hz
    have he' : s(a' 0, a' 2) ∉ E := by simpa [a'] using he
    have res := mark_edge_cross_02 E z q a' ha' hq hq' hz' he' (by rwa [hsw])
    rwa [hsw] at res
  · rw [Sym2.eq_swap] at hz he ⊢
    exact mark_edge_cross_02 E z q a ha hq hq' hz he h
  · rw [Sym2.eq_swap] at hz he ⊢
    let a' : Quad V := ![a 1, a 0, a 2, a 3]
    have ha' : Function.Injective a' := by
      intro x y; fin_cases x <;> fin_cases y <;> simp [a', ha.eq_iff]
    have hz' : ∀ e ∈ insert s(a' 0, a' 2) E, 0 ≤ z e := by simpa [a'] using hz
    have he' : s(a' 0, a' 2) ∉ E := by simpa [a'] using he
    have h' : 0 ≤ (baseLaw E z q a').cov := by simpa [a', baseLaw_cov_swap01] using h
    have res := mark_edge_cross_02 E z q a' ha' hq hq' hz' he' h'
    simpa [a', baseLaw_cov_swap01] using res
  · exact absurd rfl hij
  · let a' : Quad V := ![a 2, a 3, a 0, a 1]
    have hz' : ∀ e ∈ insert s(a' 0, a' 1) E, 0 ≤ z e := by simpa [a'] using hz
    have he' : s(a' 0, a' 1) ∉ E := by simpa [a'] using he
    have h' : 0 ≤ (baseLaw E z q a').cov := by simpa [a', baseLaw_cov_swapPairs] using h
    have res := mark_edge_same_01 E z q a' hq hz' he' h'
    simpa [a', baseLaw_cov_swapPairs] using res
  · rw [Sym2.eq_swap] at hz he ⊢
    let a' : Quad V := ![a 0, a 1, a 3, a 2]
    have ha' : Function.Injective a' := by
      intro x y; fin_cases x <;> fin_cases y <;> simp [a', ha.eq_iff]
    have hz' : ∀ e ∈ insert s(a' 0, a' 2) E, 0 ≤ z e := by simpa [a'] using hz
    have he' : s(a' 0, a' 2) ∉ E := by simpa [a'] using he
    have h' : 0 ≤ (baseLaw E z q a').cov := by simpa [a', baseLaw_cov_swap23] using h
    have res := mark_edge_cross_02 E z q a' ha' hq hq' hz' he' h'
    simpa [a', baseLaw_cov_swap23] using res
  · rw [Sym2.eq_swap] at hz he ⊢
    let a' : Quad V := ![a 1, a 0, a 3, a 2]
    have ha' : Function.Injective a' := by
      intro x y; fin_cases x <;> fin_cases y <;> simp [a', ha.eq_iff]
    have hsw (K : Ed V) : (baseLaw K z q a').cov = (baseLaw K z q a).cov := by
      have : a' = ![![a 1, a 0, a 2, a 3] 0, ![a 1, a 0, a 2, a 3] 1,
                      ![a 1, a 0, a 2, a 3] 3, ![a 1, a 0, a 2, a 3] 2] := by
        funext k; fin_cases k <;> rfl
      rw [this, baseLaw_cov_swap23, baseLaw_cov_swap01]
    have hz' : ∀ e ∈ insert s(a' 0, a' 2) E, 0 ≤ z e := by simpa [a'] using hz
    have he' : s(a' 0, a' 2) ∉ E := by simpa [a'] using he
    have res := mark_edge_cross_02 E z q a' ha' hq hq' hz' he' (by rwa [hsw])
    rwa [hsw] at res
  · rw [Sym2.eq_swap] at hz he ⊢
    let a' : Quad V := ![a 2, a 3, a 0, a 1]
    have hz' : ∀ e ∈ insert s(a' 0, a' 1) E, 0 ≤ z e := by simpa [a'] using hz
    have he' : s(a' 0, a' 1) ∉ E := by simpa [a'] using he
    have h' : 0 ≤ (baseLaw E z q a').cov := by simpa [a', baseLaw_cov_swapPairs] using h
    have res := mark_edge_same_01 E z q a' hq hz' he' h'
    simpa [a', baseLaw_cov_swapPairs] using res
  · exact absurd rfl hij

lemma μ_pendant (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v u : V) (a : Quad V)
    (hv : ∀ x, s(v, x) ∉ E) (hvu : v ≠ u) (ha : Unmarked a v)
    (X : Event V) (hx : Watches a X) :
    q * μ (insert s(v, u) E) z q ∅ X = (q + z s(v, u)) * μ E z q ∅ X := by
  rw [mass_insert E z q ∅ X (hv u), mul_add, add_mul]
  congr 1
  rw [show q * (z s(v, u) * μ E z q (insert s(v, u) ∅) X) =
        z s(v, u) * (q * μ E z q (insert s(v, u) ∅) X) by ring]
  congr 1
  simp only [μ, empty_union, insert_union, mul_sum]
  refine sum_congr rfl fun F hF => ?_
  have hs := first_arm (fun x h => hv x (mem_powerset.mp hF h)) hvu
  have hw := watches_of_unmarked a v ha u _ _ hs.paths
  rw [hx _ _ hw.1 hw.2]
  simp only [← hs.count, pow_succ]
  split <;> ring

lemma μ_series_step (F : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v u w : V) (a : Quad V)
    (hv : ∀ x, s(v, x) ∉ F) (hvu : v ≠ u) (hvw : v ≠ w) (_huw : u ≠ w) (ha : Unmarked a v)
    (X : Event V) (hx : Watches a X) :
    let z₁ := z s(v, u)
    let z₂ := z s(v, w)
    let w0 := (if X F then q ^ CC F else 0) * ∏ e ∈ F, z e
    let w1 := (if X (insert s(u, w) F) then q ^ CC (insert s(u, w) F) else 0) * ∏ e ∈ F, z e
    q * (w0 +
      z₁ * ((if X (insert s(v, u) F) then q ^ CC (insert s(v, u) F) else 0) * ∏ e ∈ F, z e) +
      z₂ * ((if X (insert s(v, w) F) then q ^ CC (insert s(v, w) F) else 0) * ∏ e ∈ F, z e) +
      z₁ * z₂ * ((if X (insert s(v, u) (insert s(v, w) F))
                  then q ^ CC (insert s(v, u) (insert s(v, w) F)) else 0) * ∏ e ∈ F, z e)) =
    (q + z₁ + z₂) * w0 + z₁ * z₂ * w1 := by
  intro z₁ z₂ w0 w1
  have hs1 := first_arm hv hvu
  have hw1 := watches_of_unmarked a v ha u _ _ hs1.paths
  have hs2 := first_arm hv hvw
  have hw2 := watches_of_unmarked a v ha w _ _ hs2.paths
  have hs3 := hs2.arm u hvu.symm
  have hw3 := watches_of_unmarked a v ha w _ _ hs3.paths
  have hc1 : CC F = CC (insert s(v, u) F) + 1 := hs1.count.symm
  have hc2 : CC (insert s(v, w) F) = CC (insert s(v, u) F) := by
    have := hs1.count; have := hs2.count; omega
  have hc3 : CC (insert s(u, w) F) = CC (insert s(v, u) (insert s(v, w) F)) + 1 := by
    simpa only [Sym2.eq_swap (a := w) (b := u)] using hs3.count.symm
  rw [hx _ _ hw1.1 hw1.2, hx _ _ hw2.1 hw2.2, hx _ _ hw3.1 hw3.2, Sym2.eq_swap (a := w) (b := u)]
  simp only [w0, w1, hc1, hc2, hc3, pow_succ]
  split_ifs <;> ring

lemma μ_series (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v u w : V) (a : Quad V)
    (hv : ∀ x, s(v, x) ∉ E) (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) (ha : Unmarked a v)
    (X : Event V) (hx : Watches a X) (hq : 0 < q) (hz₁ : 0 ≤ z s(v, u)) (hz₂ : 0 ≤ z s(v, w)) :
    let z₁ := z s(v, u)
    let z₂ := z s(v, w)
    let z' := z₁ * z₂ / (q + z₁ + z₂)
    let z'' := fun e =>
      if e = s(u, w) then (if s(u, w) ∈ E then z e + z' + z e * z' else z') else z e
    q * μ (insert s(v, u) (insert s(v, w) E)) z q ∅ X =
      (q + z₁ + z₂) * μ (insert s(u, w) E) z'' q ∅ X := by
  intro z₁ z₂ z' z''
  have hden : 0 < q + z₁ + z₂ := by linarith
  have hz' : (q + z₁ + z₂) * z' = z₁ * z₂ := by dsimp only [z']; exact mul_div_cancel₀ _ hden.ne'
  have hne : s(v, u) ≠ s(v, w) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
    · exact huw h
    · exact hvw h
  have hv1 : s(v, u) ∉ insert s(v, w) E := by simp [hne, hv]
  have hv2 : s(v, w) ∉ E := hv w
  have expand_lhs :
      μ (insert s(v, u) (insert s(v, w) E)) z q ∅ X =
        ∑ F ∈ E.powerset,
          (((if X F then q ^ CC F else 0) * ∏ e ∈ F, z e) +
           z₁ * ((if X (insert s(v, u) F) then q ^ CC (insert s(v, u) F) else 0) * ∏ e ∈ F, z e) +
           z₂ * ((if X (insert s(v, w) F) then q ^ CC (insert s(v, w) F) else 0) * ∏ e ∈ F, z e) +
           z₁ * z₂ * ((if X (insert s(v, u) (insert s(v, w) F))
                       then q ^ CC (insert s(v, u) (insert s(v, w) F)) else 0) * ∏ e ∈ F, z e)) := by
    rw [mass_insert _ z q ∅ X hv1, mass_insert E z q ∅ X hv2,
        mass_insert E z q (insert s(v, u) ∅) X hv2]
    simp only [μ, empty_union, insert_union, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun F _ => ?_
    rw [insert_comm s(v, w) s(v, u)]
    ring
  rw [expand_lhs, mul_sum]
  by_cases huwE : s(u, w) ∈ E
  · let E₀ := E.erase s(u, w)
    have hE₀ : s(u, w) ∉ E₀ := notMem_erase _ _
    have hEeq : insert s(u, w) E₀ = E := insert_erase huwE
    have hrhs_eq : insert s(u, w) E = insert s(u, w) E₀ := by rw [insert_eq_of_mem huwE, hEeq]
    have hpow : E.powerset = E₀.powerset ∪ E₀.powerset.image (insert s(u, w)) := by
      conv_lhs => rw [← hEeq]
      exact Finset.powerset_insert E₀ s(u, w)
    have hdisj : Disjoint E₀.powerset (E₀.powerset.image (insert s(u, w))) := by
      rw [disjoint_left]
      intro A hA hB
      obtain ⟨B, _, rfl⟩ := mem_image.mp hB
      exact hE₀ (mem_powerset.mp hA (mem_insert_self _ _))
    have hinj : Set.InjOn (insert s(u, w)) (E₀.powerset : Set (Ed V)) := by
      intro A hA B hB hab
      have hA' : s(u, w) ∉ A := fun h => hE₀ (mem_powerset.mp hA h)
      have hB' : s(u, w) ∉ B := fun h => hE₀ (mem_powerset.mp hB h)
      ext e
      have he := congrArg (fun S => e ∈ S) hab
      simp only [mem_insert] at he
      by_cases heq : e = s(u, w)
      · subst heq; exact iff_of_false hA' hB'
      · simpa [heq] using he
    rw [hrhs_eq, hpow, sum_union hdisj, sum_image hinj]
    have hlhs1 : ∑ F ∈ E₀.powerset, q *
          (((if X F then q ^ CC F else 0) * ∏ e ∈ F, z e) +
           z₁ * ((if X (insert s(v, u) F) then q ^ CC (insert s(v, u) F) else 0) * ∏ e ∈ F, z e) +
           z₂ * ((if X (insert s(v, w) F) then q ^ CC (insert s(v, w) F) else 0) * ∏ e ∈ F, z e) +
           z₁ * z₂ * ((if X (insert s(v, u) (insert s(v, w) F))
                       then q ^ CC (insert s(v, u) (insert s(v, w) F)) else 0) * ∏ e ∈ F, z e)) =
        ∑ F ∈ E₀.powerset,
          ((q + z₁ + z₂) * ((if X F then q ^ CC F else 0) * ∏ e ∈ F, z e) +
           z₁ * z₂ * ((if X (insert s(u, w) F) then q ^ CC (insert s(u, w) F) else 0) * ∏ e ∈ F, z e)) :=
      sum_congr rfl fun F hF =>
        μ_series_step F z q v u w a
          (fun x h => hv x (by rw [← hEeq]; exact mem_insert_of_mem (mem_powerset.mp hF h)))
          hvu hvw huw ha X hx
    have hlhs2 : ∑ F ∈ E₀.powerset, q *
          (((if X (insert s(u, w) F) then q ^ CC (insert s(u, w) F) else 0) * ∏ e ∈ insert s(u, w) F, z e) +
           z₁ * ((if X (insert s(v, u) (insert s(u, w) F)) then q ^ CC (insert s(v, u) (insert s(u, w) F)) else 0) * ∏ e ∈ insert s(u, w) F, z e) +
           z₂ * ((if X (insert s(v, w) (insert s(u, w) F)) then q ^ CC (insert s(v, w) (insert s(u, w) F)) else 0) * ∏ e ∈ insert s(u, w) F, z e) +
           z₁ * z₂ * ((if X (insert s(v, u) (insert s(v, w) (insert s(u, w) F)))
                       then q ^ CC (insert s(v, u) (insert s(v, w) (insert s(u, w) F))) else 0) * ∏ e ∈ insert s(u, w) F, z e)) =
        ∑ F ∈ E₀.powerset,
          ((q + z₁ + z₂) * ((if X (insert s(u, w) F) then q ^ CC (insert s(u, w) F) else 0) * ∏ e ∈ insert s(u, w) F, z e) +
           z₁ * z₂ * ((if X (insert s(u, w) F) then q ^ CC (insert s(u, w) F) else 0) * ∏ e ∈ insert s(u, w) F, z e)) :=
      sum_congr rfl fun F hF => by
        have hstep := μ_series_step (insert s(u, w) F) z q v u w a
          (fun x h => by
            rcases mem_insert.mp h with h | h
            · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hvu rfl
              · exact hvw rfl
            · exact hv x (by rw [← hEeq]; exact mem_insert_of_mem (mem_powerset.mp hF h)))
          hvu hvw huw ha X hx
        simpa only [insert_idem] using hstep
    rw [hlhs1, hlhs2]
    have hrhs_expand :
        μ (insert s(u, w) E₀) z'' q ∅ X =
          ∑ F ∈ E₀.powerset,
            (((if X F then q ^ CC F else 0) * ∏ e ∈ F, z e) +
             (z s(u, w) + z' + z s(u, w) * z') *
               ((if X (insert s(u, w) F) then q ^ CC (insert s(u, w) F) else 0) * ∏ e ∈ F, z e)) := by
      rw [mass_insert E₀ z'' q ∅ X hE₀]
      simp only [μ, empty_union, insert_union, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun F hF => ?_
      have hprod : ∏ e ∈ F, z'' e = ∏ e ∈ F, z e :=
        prod_congr rfl fun e he => by
          unfold z''; rw [if_neg (show e ≠ s(u, w) from fun heq => hE₀ (heq ▸ mem_powerset.mp hF he))]
      have hz_at : z'' s(u, w) = z s(u, w) + z' + z s(u, w) * z' := by
        simp [z'', huwE]
      rw [hprod, hz_at]
    rw [hrhs_expand, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun F hF => ?_
    have hnot : s(u, w) ∉ F := fun h => hE₀ (mem_powerset.mp hF h)
    rw [prod_insert hnot]
    linear_combination -((z s(u, w) + 1) *
      ((if X (insert s(u, w) F) then q ^ CC (insert s(u, w) F) else 0) * ∏ e ∈ F, z e)) * hz'
  · rw [show ∑ F ∈ E.powerset, _ = ∑ F ∈ E.powerset,
          ((q + z₁ + z₂) * ((if X F then q ^ CC F else 0) * ∏ e ∈ F, z e) +
           z₁ * z₂ * ((if X (insert s(u, w) F) then q ^ CC (insert s(u, w) F) else 0) * ∏ e ∈ F, z e)) from
        sum_congr rfl fun F hF =>
          μ_series_step F z q v u w a (fun x h => hv x (mem_powerset.mp hF h)) hvu hvw huw ha X hx]
    rw [mass_insert E z'' q ∅ X huwE]
    simp only [μ, empty_union, insert_union, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun F hF => ?_
    have hprod : ∏ e ∈ F, z'' e = ∏ e ∈ F, z e :=
      prod_congr rfl fun e he => by
        unfold z''; rw [if_neg (show e ≠ s(u, w) from fun heq => huwE (heq ▸ mem_powerset.mp hF he))]
    have hz_at : z'' s(u, w) = z' := by simp [z'', huwE]
    rw [hprod, hz_at]
    linear_combination -((if X (insert s(u, w) F) then q ^ CC (insert s(u, w) F) else 0) * ∏ e ∈ F, z e) * hz'

theorem series_between (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v u w : V) (a : Quad V)
    (hv : ∀ x, s(v, x) ∉ E) (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) (ha : Unmarked a v)
    (hq : 0 < q) (hz₁ : 0 ≤ z s(v, u)) (hz₂ : 0 ≤ z s(v, w)) :
    let z₁ := z s(v, u)
    let z₂ := z s(v, w)
    let z' := z₁ * z₂ / (q + z₁ + z₂)
    let z'' := fun e =>
      if e = s(u, w) then (if s(u, w) ∈ E then z e + z' + z e * z' else z') else z e
    0 ≤ (baseLaw (insert s(u, w) E) z'' q a).cov →
    0 ≤ (baseLaw (insert s(v, u) (insert s(v, w) E)) z q a).cov := by
  intro z₁ z₂ z' z'' h
  have hsc : ∀ (X : Event V), Watches a X →
      μ (insert s(v, u) (insert s(v, w) E)) z q ∅ X =
        ((q + z₁ + z₂) / q) * μ (insert s(u, w) E) z'' q ∅ X := by
    intro X hx
    apply mul_left_cancel₀ hq.ne'
    rw [μ_series E z q v u w a hv hvu hvw huw ha X hx hq hz₁ hz₂]
    dsimp only [z₁, z₂, z'']
    rw [← mul_assoc, mul_div_cancel₀ _ hq.ne']
  have hcov : (baseLaw (insert s(v, u) (insert s(v, w) E)) z q a).cov =
      ((q + z₁ + z₂) / q) ^ 2 * (baseLaw (insert s(u, w) E) z'' q a).cov := by
    let f (P : Prop → Prop → Prop) := fun A : Ed V => P (CE (a 0) (a 1) A) (CE (a 2) (a 3) A)
    have hw (P : Prop → Prop → Prop) : Watches a (f P) :=
      fun _ _ he hf => iff_of_eq (congrArg₂ P (propext he) (propext hf))
    unfold Law.cov baseLaw readLaw
    dsimp only
    rw [hsc _ (hw fun x y => ¬x ∧ ¬y), hsc _ (hw fun x y => x ∧ ¬y),
        hsc _ (hw fun x y => ¬x ∧ y), hsc _ (hw And)]
    ring
  rw [hcov]
  exact mul_nonneg (sq_nonneg _) h

lemma deg1_cov (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v u : V) (a : Quad V)
    (hv : ∀ x, s(v, x) ∉ E) (hvu : v ≠ u) (ha : Unmarked a v)
    (hq : 0 < q) (h : 0 ≤ (baseLaw E z q a).cov) :
    0 ≤ (baseLaw (insert s(v, u) E) z q a).cov := by
  have hsc (X : Event V) (hx : Watches a X) :
      μ (insert s(v, u) E) z q ∅ X = ((q + z s(v, u)) / q) * μ E z q ∅ X := by
    apply mul_left_cancel₀ hq.ne'
    rw [μ_pendant E z q v u a hv hvu ha X hx]
    rw [← mul_assoc, mul_div_cancel₀ _ hq.ne']
  have hcov : (baseLaw (insert s(v, u) E) z q a).cov =
      ((q + z s(v, u)) / q) ^ 2 * (baseLaw E z q a).cov := by
    let f (P : Prop → Prop → Prop) := fun A : Ed V => P (CE (a 0) (a 1) A) (CE (a 2) (a 3) A)
    have hw (P : Prop → Prop → Prop) : Watches a (f P) :=
      fun _ _ he hf => iff_of_eq (congrArg₂ P (propext he) (propext hf))
    unfold Law.cov baseLaw readLaw
    dsimp only
    rw [hsc _ (hw fun x y => ¬x ∧ ¬y), hsc _ (hw fun x y => x ∧ ¬y),
        hsc _ (hw fun x y => ¬x ∧ y), hsc _ (hw And)]
    ring
  rw [hcov]
  exact mul_nonneg (sq_nonneg _) h

def NoMarkEdges (E : Ed V) (a : Quad V) : Prop :=
  ∀ i j : Fin 4, s(a i, a j) ∉ E

def UnmarkedDeg3 (E : Ed V) (a : Quad V) : Prop :=
  ∀ v, Unmarked a v → (∃ u, s(v, u) ∈ E) →
    ∃ u₁ u₂ u₃, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      s(v, u₁) ∈ E ∧ s(v, u₂) ∈ E ∧ s(v, u₃) ∈ E

def StrongCore (E : Ed V) (a : Quad V) : Prop :=
  NoCenter E a ∧ NoMarkEdges E a ∧ UnmarkedDeg3 E a

omit [Finite V] in
lemma not_diag_of_loopless (K : Ed V) (hl : ∀ x, s(x, x) ∉ K) {x y : V} (h : s(x, y) ∈ K) :
    x ≠ y := fun he => hl x (he ▸ h)

omit [Finite V] in
lemma insert_trim_pair (K : Ed V) (v u w : V)
    (h1 : s(v, u) ∈ K) (h2 : s(v, w) ∈ K)
    (ht : ∀ x, s(v, x) ∈ K → x = u ∨ x = w) :
    K = insert s(v, u) (insert s(v, w) (trim K v)) := by
  ext e
  constructor
  · intro he
    by_cases hv : v ∈ e
    · induction e using Sym2.ind with
      | _ x y =>
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · rcases ht y he with rfl | rfl
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_insert_self _ _)
        · rw [Sym2.eq_swap] at he
          rcases ht x he with rfl | rfl <;> simp [Sym2.eq_swap]
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨he, hv⟩))
  · intro he
    rcases mem_insert.mp he with rfl | he
    · exact h1
    · rcases mem_insert.mp he with rfl | he
      · exact h2
      · exact (mem_filter.mp he).1

omit [Finite V] in
lemma insert_trim_one (K : Ed V) (v u : V) (h1 : s(v, u) ∈ K)
    (ht : ∀ x, s(v, x) ∈ K → x = u) :
    K = insert s(v, u) (trim K v) := by
  ext e
  constructor
  · intro he
    by_cases hv : v ∈ e
    · induction e using Sym2.ind with
      | _ x y =>
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · rw [ht y he]; exact mem_insert_self _ _
        · rw [Sym2.eq_swap] at he ⊢; rw [ht x he]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨he, hv⟩)
  · intro he
    rcases mem_insert.mp he with rfl | he
    · exact h1
    · exact (mem_filter.mp he).1

theorem strong_descend (a : Quad V) (ha : Function.Injective a)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (m : ℕ) : ∀ (K : Ed V) (z : Sym2 V → ℝ),
    K.card = m → (∀ x, s(x, x) ∉ K) → (∀ e ∈ K, 0 < z e) →
    ¬ 0 ≤ (baseLaw K z q a).cov →
    ∃ (L : Ed V) (z' : Sym2 V → ℝ),
      L.card ≤ K.card ∧ (∀ x, s(x, x) ∉ L) ∧ (∀ e ∈ L, 0 < z' e) ∧
      StrongCore L a ∧ ¬ 0 ≤ (baseLaw L z' q a).cov := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro K z hm hl hz hb
    by_cases hme : NoMarkEdges K a
    swap
    · unfold NoMarkEdges at hme; push Not at hme
      obtain ⟨i, j, hij⟩ := hme
      have hij' : i ≠ j := fun h => hl (a i) (h ▸ hij)
      let K' := K.erase s(a i, a j)
      have hKeq : insert s(a i, a j) K' = K := insert_erase hij
      have hlt : K'.card < m := hm ▸ card_erase_lt_of_mem hij
      have hn : ¬ 0 ≤ (baseLaw K' z q a).cov := by
        intro hc
        apply hb
        rw [← hKeq]
        exact mark_edge_any K' z q a ha hq hq' i j hij'
          (fun e he => (hz e (hKeq ▸ he)).le) (notMem_erase _ _) hc
      obtain ⟨L, z', hle, hl', hz', hsc, hnb⟩ :=
        ih K'.card hlt K' z rfl (fun x hx => hl x (erase_subset _ _ hx))
          (fun e he => hz e (erase_subset _ _ he)) hn
      exact ⟨L, z', hle.trans (card_erase_le), hl', hz', hsc, hnb⟩
    by_cases hnc : NoCenter K a
    swap
    · unfold NoCenter at hnc; push Not at hnc
      obtain ⟨v, hv, u, hu, hh⟩ := hnc
      have hs : Center K a v := by
        refine ⟨hv, fun x hx => ?_⟩
        have := hh x hx
        unfold Unmarked at this; push Not at this; exact this
      have hk : trim K v ⊂ K := (Finset.ssubset_iff_of_subset (trim_sub K v)).mpr
        ⟨_, hu, trimmed K v u⟩
      have hn : ¬ 0 ≤ (baseLaw (trim K v) z q a).cov :=
        mt (star_between z q v a (trimmed K v) hv ha hk.1 (subset_star hs) hq hq'
          (fun e he => (hz e he).le)) hb
      obtain ⟨L, z', hle, hl', hz', hsc, hnb⟩ :=
        ih (trim K v).card (hm ▸ card_lt_card hk) (trim K v) z rfl
          (fun x hx => hl x (trim_sub K v hx))
          (fun e he => hz e (trim_sub K v he)) hn
      exact ⟨L, z', hle.trans (card_le_card hk.1), hl', hz', hsc, hnb⟩
    by_cases hd3 : UnmarkedDeg3 K a
    · exact ⟨K, z, le_rfl, hl, hz, ⟨hnc, hme, hd3⟩, hb⟩
    · unfold UnmarkedDeg3 at hd3; push Not at hd3
      obtain ⟨v, hv, ⟨u, hu⟩, hnot3⟩ := hd3
      have hvu : v ≠ u := not_diag_of_loopless K hl hu
      by_cases hone : ∀ w, s(v, w) ∈ K → w = u
      · have hKeq : K = insert s(v, u) (trim K v) := insert_trim_one K v u hu hone
        have hlt : (trim K v).card < m := hm ▸ card_lt_card
          ((Finset.ssubset_iff_of_subset (trim_sub K v)).mpr ⟨_, hu, trimmed K v u⟩)
        have hn : ¬ 0 ≤ (baseLaw (trim K v) z q a).cov := by
          intro hc
          apply hb
          rw [hKeq]
          exact deg1_cov (trim K v) z q v u a (trimmed K v) hvu hv hq hc
        obtain ⟨L, z', hle, hl', hz', hsc, hnb⟩ :=
          ih (trim K v).card hlt (trim K v) z rfl
            (fun x hx => hl x (trim_sub K v hx))
            (fun e he => hz e (trim_sub K v he)) hn
        exact ⟨L, z', hle.trans (card_le_card (trim_sub K v)), hl', hz', hsc, hnb⟩
      · push Not at hone
        obtain ⟨w, hw, hwu⟩ := hone
        have hvw : v ≠ w := not_diag_of_loopless K hl hw
        have hpair : ∀ x, s(v, x) ∈ K → x = u ∨ x = w := by
          intro x hx
          by_contra hc; push Not at hc
          exact hnot3 u w x hwu.symm hc.1.symm hc.2.symm hu hw hx
        have hKeq : K = insert s(v, u) (insert s(v, w) (trim K v)) :=
          insert_trim_pair K v u w hu hw hpair
        have hne : s(v, u) ≠ s(v, w) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
          · exact hwu h.symm
          · exact hvw h
        have hcard_trim : (trim K v).card + 2 = K.card := by
          have hv1 : s(v, u) ∉ insert s(v, w) (trim K v) := by simp [hne, trimmed K v]
          have hv2 : s(v, w) ∉ trim K v := trimmed K v w
          conv_rhs => rw [hKeq]
          rw [card_insert_of_notMem hv1, card_insert_of_notMem hv2]
        let K' := insert s(u, w) (trim K v)
        have hcard_lt : K'.card < K.card := by
          have hle1 : K'.card ≤ (trim K v).card + 1 := card_insert_le s(u, w) (trim K v)
          omega
        let z₁ := z s(v, u)
        let z₂ := z s(v, w)
        have hz₁ : 0 < z₁ := hz _ hu
        have hz₂ : 0 < z₂ := hz _ hw
        have hden : 0 < q + z₁ + z₂ := by linarith
        let z' := z₁ * z₂ / (q + z₁ + z₂)
        have hz'_pos : 0 < z' := div_pos (mul_pos hz₁ hz₂) hden
        let z'' : Sym2 V → ℝ := fun e =>
          if e = s(u, w) then (if s(u, w) ∈ trim K v then z e + z' + z e * z' else z') else z e
        have hz''_pos : ∀ e ∈ K', 0 < z'' e := by
          intro e he
          unfold z''
          by_cases heq : e = s(u, w)
          · subst heq; rw [if_pos rfl]
            by_cases hm' : s(u, w) ∈ trim K v
            · rw [if_pos hm']
              have h0 := hz _ (trim_sub K v hm')
              nlinarith
            · rw [if_neg hm']; exact hz'_pos
          · rw [if_neg heq]
            rcases mem_insert.mp he with rfl | he
            · exact absurd rfl heq
            · exact hz _ (trim_sub K v he)
        have hl_K' : ∀ x, s(x, x) ∉ K' := by
          intro x hx
          rcases mem_insert.mp hx with hx | hx
          · rcases Sym2.eq_iff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hwu (h2.symm.trans h1)
            · exact hwu (h1.symm.trans h2)
          · exact hl x (trim_sub K v hx)
        have hn : ¬ 0 ≤ (baseLaw K' z'' q a).cov := by
          intro hc
          apply hb
          rw [hKeq]
          exact series_between (trim K v) z q v u w a (trimmed K v) hvu hvw hwu.symm hv
            hq hz₁.le hz₂.le hc
        obtain ⟨L, z_out, hle, hl', hz_out, hsc, hnb⟩ :=
          ih K'.card (hm ▸ hcard_lt) K' z'' rfl hl_K' hz''_pos hn
        exact ⟨L, z_out, hle.trans hcard_lt.le, hl', hz_out, hsc, hnb⟩

end GraphOps

section Main
variable {V : Type*} [Fintype V]

omit [Fintype V] in
lemma fromEdgeSet_edgeFinset_eq (K : Ed V) (hl : ∀ x, s(x, x) ∉ K)
    [Fintype (SimpleGraph.fromEdgeSet (K : Set (Sym2 V))).edgeSet] :
    (SimpleGraph.fromEdgeSet (K : Set (Sym2 V))).edgeFinset = K := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj,
      Finset.mem_coe]
    constructor
    · exact fun h => h.1
    · intro he
      exact ⟨he, fun hxy => hl x (hxy ▸ he)⟩

theorem strong_core_witness (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ) (a : Quad V)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (h : ¬ CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)) :
    ∃ (H : SimpleGraph V) (z' : Sym2 V → ℝ),
      H.edgeFinset.card ≤ G.edgeFinset.card ∧ (∀ e ∈ H.edgeSet, 0 < z' e) ∧
      StrongCore H.edgeFinset a ∧ ¬ CorrelationInequality H q z' (a 0) (a 1) (a 2) (a 3) := by
  rw [graph_iff] at h
  have hl : ∀ x, s(x, x) ∉ G.edgeFinset := fun x hx => G.loopless.irrefl x (SimpleGraph.mem_edgeFinset.mp hx)
  obtain ⟨L, z', hle, hl', hz', hsc, hnb⟩ :=
    strong_descend a ha q hq hq' G.edgeFinset.card G.edgeFinset z rfl hl
      (fun e he => hz e (SimpleGraph.mem_edgeFinset.mp he)) h
  have hH : ∀ (inst : Fintype (SimpleGraph.fromEdgeSet (L : Set (Sym2 V))).edgeSet),
      @SimpleGraph.edgeFinset V (SimpleGraph.fromEdgeSet (L : Set (Sym2 V))) inst = L :=
    fun inst => @fromEdgeSet_edgeFinset_eq V L hl' inst
  refine ⟨SimpleGraph.fromEdgeSet (L : Set (Sym2 V)), z', ?_, ?_, ?_, ?_⟩
  · rw [hH _]; exact hle
  · intro e he
    exact hz' e (hH _ ▸ SimpleGraph.mem_edgeFinset.mpr he)
  · rw [hH _]; exact hsc
  · rw [graph_iff, hH _]; exact hnb

def StrongCoreTarget : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
    0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
    ∀ a : Quad V, Function.Injective a → StrongCore G.edgeFinset a →
      CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)

universe u

theorem strong_core_iff : Target.{u} ↔ StrongCoreTarget.{u} := by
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
  obtain ⟨H, z', _, hz', hsc, hf⟩ := strong_core_witness G q z u hu hq hq' hz ht
  exact hf (h W H q z' hq hq' hz' u hu hsc)

end Main
end RC.Hub
