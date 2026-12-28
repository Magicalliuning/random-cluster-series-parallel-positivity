import Envelope

noncomputable section
open Finset Real Set
namespace RC.Family

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
variable (A : Family ι E) (B : Family κ E)

lemma closed_test [Fintype E] (x : Point E) (f : (E → ℝ) →ₗ[ℝ] ℝ) (b c : ℝ) :
    IsClosed {t : ℝ | ∃ r ∈ stdSimplex ℝ κ,
      val x f (b+t) (c+t) ≤ val (B.point r) f (b+t) (c+t)} := by
  apply closed_exists (fun t : ℝ => fun r =>
    val x f (b+t) (c+t) ≤ val (B.point r) f (b+t) (c+t))
  simp only [val,point]
  apply isClosed_le
  · fun_prop
  · have h : Continuous (fun z : ℝ × stdSimplex ℝ κ => f (B.useMean z.2)) :=
      (LinearMap.continuous_of_finiteDimensional f).comp
        (B.continuous_use.comp continuous_snd.subtype_val)
    exact (h.add ((continuous_const.add continuous_fst).mul
      (B.continuous_gain.comp continuous_snd.subtype_val))).add
       ((continuous_const.add continuous_fst).mul (entropy_cont.comp continuous_snd.subtype_val))

lemma scaled_val (x : Point E) (f : (E → ℝ) →ₗ[ℝ] ℝ) (b c : ℝ) (hc : 0 < c) :
    c * val x (c⁻¹ • f) (b/c) 1 = val x f b c := by
  simp only [val, LinearMap.smul_apply, smul_eq_mul, mul_add, ← mul_assoc, one_mul,
    mul_inv_cancel₀ hc.ne', mul_div_cancel₀ _ hc.ne']

lemma test_nonneg [Fintype E] (x : Point E)
    (h : ∀ (f : (E → ℝ) →ₗ[ℝ] ℝ) (b : ℝ), 0 < b →
      ∃ r ∈ stdSimplex ℝ κ, val x f b 1 ≤ val (B.point r) f b 1)
    (f : (E → ℝ) →ₗ[ℝ] ℝ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ r ∈ stdSimplex ℝ κ, val x f b c ≤ val (B.point r) f b c := by
  have hsub : Ioi (0 : ℝ) ⊆ {t : ℝ | ∃ r ∈ stdSimplex ℝ κ,
      val x f (b+t) (c+t) ≤ val (B.point r) f (b+t) (c+t)} := by
    intro t ht
    have hct := add_pos_of_nonneg_of_pos hc (show 0 < t from ht)
    obtain ⟨r,hr,hv⟩ := h ((c+t)⁻¹ • f) ((b+t)/(c+t))
      (div_pos (add_pos_of_nonneg_of_pos hb ht) hct)
    have hmul := mul_le_mul_of_nonneg_left hv hct.le
    rw [scaled_val _ _ _ _ hct, scaled_val _ _ _ _ hct] at hmul
    exact ⟨r,hr,hmul⟩
  have hz := closure_minimal hsub (B.closed_test x f b c)
    (show (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) by simp)
  simpa using hz

theorem in_region [Fintype E] (x : Point E) :
    x ∈ B.region ↔ ∀ (f : (E → ℝ) →ₗ[ℝ] ℝ) (b : ℝ), 0 < b →
      ∃ r ∈ stdSimplex ℝ κ, val x f b 1 ≤ val (B.point r) f b 1 := by
  constructor
  · rintro ⟨r,hr,he,hk,hh⟩ f b hb
    refine ⟨r,hr,?_⟩
    simp only [val, point, he, one_mul]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hk hb.le)) hh
  · intro h
    by_contra hx
    obtain ⟨L,u,hL,hu⟩ := geometric_hahn_banach_closed_point B.region_convex B.region_closed hx
    obtain ⟨p,hp,_⟩ := h 0 1 one_pos
    obtain ⟨hb,hc⟩ := B.coeff_pos L ⟨B.point p,B.point_mem hp⟩ u hL
    obtain ⟨r,hr,hle⟩ := B.test_nonneg x h (part L) hb hc
    rw [← split_val, ← split_val] at hle
    exact (hL _ (B.point_mem hr)).not_ge (hu.le.trans hle)

def Transfer : Prop :=
  ∀ p ∈ stdSimplex ℝ ι, ∃ r ∈ stdSimplex ℝ κ,
    A.useMean p = B.useMean r ∧ A.gainMean p ≤ B.gainMean r ∧ entropy p ≤ entropy r

theorem dual [Fintype E] :
    A.Transfer B ↔ ∀ (f : (E → ℝ) →ₗ[ℝ] ℝ) (b : ℝ), 0 < b →
      mass (A.energy f b) ≤ mass (B.energy f b) := by
  change (∀ p ∈ stdSimplex ℝ ι, A.point p ∈ B.region) ↔ _
  simp only [in_region, gibbs, score_eq]
  exact ⟨fun h f b hb p hp => h p hp f b hb, fun h p hp f b hb => h f b hb p hp⟩

end RC.Family
