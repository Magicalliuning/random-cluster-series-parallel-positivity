import Two

noncomputable section
open Finset Real
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {M : Type*}

def fiber (m : ι → M) (j : M) := univ.filter fun i => m i = j

lemma in_fiber {m : ι → M} {j : M} {i : ι} : i ∈ fiber m j ↔ m i = j := by
  simp [fiber]

lemma bad_fiber (s : ι → M) (t : κ → M) (f : ι → ℝ) (g : κ → ℝ)
    (h : (∑ y, g y) < ∑ x, f x) :
    ∃ j, (∑ y ∈ fiber t j, g y) < ∑ x ∈ fiber s j, f x := by
  let W : Finset M := univ.image s ∪ univ.image t
  have hs : ∀ x ∈ univ, s x ∈ W := fun x hx => mem_union_left _ (mem_image_of_mem s hx)
  have ht : ∀ y ∈ univ, t y ∈ W := fun y hy => mem_union_right _ (mem_image_of_mem t hy)
  rw [← sum_fiberwise_of_maps_to hs f, ← sum_fiberwise_of_maps_to ht g] at h
  by_contra! hn
  exact h.not_ge (sum_le_sum (fun j _ => hn j))

omit [Fintype ι] in
lemma entropy_barrier (U : Finset ι) (f : ι → ℝ) (hU : U.Nonempty)
    (hf : ∀ x ∈ U, 0 < f x)
    (h : ∀ x ∈ U, 2 * f x < ∑ i ∈ U, f i) :
    2 < U.card ∧
    log 2 < ∑ i ∈ U, negMulLog (f i / ∑ j ∈ U, f j) := by
  let Z := ∑ i ∈ U, f i
  have hz : 0 < Z := sum_pos hf hU
  have hsum : ∑ i ∈ U, f i / Z = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ hz.ne'
  constructor
  · have ha := sum_lt_sum_of_nonempty hU h
    rw [← mul_sum, sum_const, nsmul_eq_mul] at ha
    have : (2 : ℝ) < U.card := lt_of_mul_lt_mul_right ha hz.le
    exact_mod_cast this
  · calc
      log 2 = ∑ i ∈ U, f i / Z * log 2 := by rw [← sum_mul,hsum,one_mul]
      _ < _ := by
        refine sum_lt_sum_of_nonempty hU (fun i hi => ?_)
        have hp : 0 < f i / Z := div_pos (hf i hi) hz
        have hl : f i / Z < (2 : ℝ)⁻¹ := by
          rw [div_lt_iff₀ hz, inv_mul_eq_div, lt_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
          exact h i hi
        have ht := log_lt_log hp hl
        rw [log_inv] at ht
        simp only [negMulLog_eq_neg]
        linarith only [mul_lt_mul_of_pos_left ht hp]

lemma peak_obstruction (s : ι → M) (t : κ → M) (f : ι → ℝ) (g : κ → ℝ)
    (hf : ∀ x, 0 < f x) (hg : ∀ y, 0 < g y)
    (one : ∀ x, ∃ y, s x = t y ∧ f x ≤ g y)
    (two : ∀ x x', x ≠ x' → s x = s x' →
      ∃ y z, s x = t y ∧ s x = t z ∧ f x ≤ g y ∧ f x ≤ g z ∧ y ≠ z)
    (j : M) (h : (∑ y ∈ fiber t j, g y) < ∑ x ∈ fiber s j, f x) :
    (∀ x ∈ fiber s j, 2 * f x < ∑ i ∈ fiber s j, f i) ∧
    2 < (fiber s j).card ∧
    log 2 < ∑ i ∈ fiber s j, negMulLog (f i / ∑ k ∈ fiber s j, f k) := by
  have hne : (fiber s j).Nonempty := by
    by_contra! he
    rw [he,sum_empty] at h
    exact h.not_ge (sum_nonneg fun y _ => (hg y).le)
  suffices ht : ∀ x ∈ fiber s j, 2 * f x < ∑ i ∈ fiber s j, f i from
    ⟨ht,entropy_barrier _ _ hne (fun i _ => hf i) ht⟩
  intro x hx
  have hj := in_fiber.mp hx
  by_cases hu : ∀ i ∈ fiber s j, i = x
  · obtain ⟨y,hy,hxy⟩ := one x
    have hle := single_le_sum (s := fiber t j) (f := g) (fun i _ => (hg i).le)
      (in_fiber.mpr (hy.symm.trans hj))
    have he : fiber s j = {x} := by
      ext i
      rw [mem_singleton]
      exact ⟨hu i,fun e => e.symm ▸ hx⟩
    rw [he,sum_singleton] at h
    exact False.elim (h.not_ge (hxy.trans hle))
  push Not at hu
  obtain ⟨i,hi,hne'⟩ := hu
  obtain ⟨y,z,hy,hz,hy',hz',hyz⟩ := two x i hne'.symm (hj.trans (in_fiber.mp hi).symm)
  have hsub : ({y,z} : Finset κ) ⊆ fiber t j :=
    insert_subset (in_fiber.mpr (hy.symm.trans hj)) (singleton_subset_iff.mpr (in_fiber.mpr (hz.symm.trans hj)))
  have hle := sum_le_sum_of_subset_of_nonneg (f := g) hsub fun k _ _ => (hg k).le
  rw [sum_pair hyz] at hle
  rw [two_mul]
  exact lt_of_le_of_lt ((add_le_add hy' hz').trans hle) h

end

section
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {a b c d : V}

theorem negative_witness {q : ℝ} {z : Sym2 V → ℝ} (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ G.edgeSet, 0 < z e) (h : ¬ CorrelationInequality G q z a b c d) :
    let A := src G a b c d
    let B := dst G a b c d
    let w := fun x => exp ((-log q) * A.gain x)
    let v := fun y => exp ((-log q) * B.gain y)
    ∃ m, let U := fiber A.useEdge m
         (∑ y ∈ fiber B.useEdge m, v y) < (∑ i ∈ U, w i) ∧
         (∀ x ∈ U, 2 * w x < ∑ i ∈ U, w i) ∧
         2 < U.card ∧ log 2 < ∑ i ∈ U, negMulLog (w i / ∑ k ∈ U, w k) := by
  let A := src G a b c d
  let B := dst G a b c d
  let β := -log q
  let f := edgePrice z
  let w := fun x => exp (β * A.gain x)
  let v := fun y => exp (β * B.gain y)
  have hb : 0 < β := neg_pos.mpr (log_neg hq hq')
  have he : ∀ e ∈ G.edgeSet, exp (f (Pi.single e 1)) = z e := by
    intro e he; unfold f; rw [price_basis, exp_log (hz e he)]
  have hneg : mass (B.energy f β) < mass (A.energy f β) := by
    apply lt_of_not_ge
    intro hle
    unfold A B src dst β at hle
    rw [pair_mass _ _ _ _ _ _ he, pair_mass _ _ _ _ _ _ he, neg_neg, exp_log hq] at hle
    exact h ((four_cells _ _ _ _ _).mpr hle)
  obtain ⟨m,hm⟩ := bad_fiber A.useEdge B.useEdge
    (fun x => exp (A.energy f β x)) (fun y => exp (B.energy f β y)) hneg
  have factor {ι : Type u} [Fintype ι] (D : Family ι (Sym2 V)) :
      (∑ x ∈ fiber D.useEdge m, exp (D.energy f β x)) =
        exp (f m) * ∑ x ∈ fiber D.useEdge m, exp (β * D.gain x) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [Family.energy, in_fiber.mp hi, exp_add]
  rw [factor B, factor A] at hm
  have hbad : (∑ y ∈ fiber B.useEdge m, v y) < ∑ i ∈ fiber A.useEdge m, w i :=
    lt_of_mul_lt_mul_left hm (exp_pos _).le
  refine ⟨m, hbad, peak_obstruction A.useEdge B.useEdge w v (fun _ => exp_pos _)
    (fun _ => exp_pos _) ?_ ?_ m hbad⟩
  · intro x
    obtain ⟨y,hy,_⟩ := (first_choices x).1
    exact ⟨y,hy.1,exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 hb.le)⟩
  · intro x x' hne hi
    obtain ⟨y,y',hy,hy',hh⟩ := two_choices hne hi
    exact ⟨y,y',hy.1,hy'.1,exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 hb.le),
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy'.2 hb.le),hh⟩

end
end RC
