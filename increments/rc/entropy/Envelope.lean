import Gibbs
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
open Finset Real
namespace RC

structure Family (ι E : Type*) where
  useEdge : ι → E → ℝ
  gain : ι → ℝ

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]

abbrev Point (E : Type*) := (E → ℝ) × ℝ × ℝ

namespace Family

variable (A : Family ι E)

def useMean (p : ι → ℝ) : E → ℝ := ∑ i, p i • A.useEdge i

def gainMean (p : ι → ℝ) : ℝ := ∑ i, p i * A.gain i

def point (p : ι → ℝ) : Point E := (A.useMean p, A.gainMean p, entropy p)

def region : Set (Point E) :=
  {x | ∃ p ∈ stdSimplex ℝ ι, x.1 = A.useMean p ∧ x.2.1 ≤ A.gainMean p ∧ x.2.2 ≤ entropy p}

lemma point_mem {p : ι → ℝ} (hp : p ∈ stdSimplex ℝ ι) : A.point p ∈ A.region :=
  ⟨p,hp,rfl,le_rfl,le_rfl⟩

lemma region_convex : Convex ℝ A.region := by
  rintro x ⟨p,hp,h1,h2,h3⟩ y ⟨r,hr,k1,k2,k3⟩ a b ha hb hab
  refine ⟨a • p + b • r, convex_stdSimplex ℝ ι hp hr ha hb hab, ?_, ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, h1, k1, useMean, Pi.add_apply, Pi.smul_apply,
      add_smul, sum_add_distrib, smul_sum, smul_eq_mul, mul_smul]
  · change a*x.2.1 + b*y.2.1 ≤ A.gainMean _
    apply (add_le_add (mul_le_mul_of_nonneg_left h2 ha) (mul_le_mul_of_nonneg_left k2 hb)).trans
    simp only [gainMean, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
      mul_sum, mul_assoc, le_refl]
  · exact (add_le_add (mul_le_mul_of_nonneg_left h3 ha)
        (mul_le_mul_of_nonneg_left k3 hb)).trans (entropy_concave.2 hp hr ha hb hab)

lemma continuous_use : Continuous A.useMean := by unfold useMean; fun_prop
lemma continuous_gain : Continuous A.gainMean := by unfold gainMean; fun_prop

lemma closed_exists {X : Type*} [TopologicalSpace X]
    (R : X → (ι → ℝ) → Prop)
    (h : IsClosed {z : X × (stdSimplex ℝ ι) | R z.1 z.2}) :
    IsClosed {x | ∃ p ∈ stdSimplex ℝ ι, R x p} := by
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext x
  constructor
  · rintro ⟨p,hp,hR⟩
    exact ⟨(x,⟨p,hp⟩),hR,rfl⟩
  · rintro ⟨⟨y,⟨p,hp⟩⟩,hR,rfl⟩
    exact ⟨p,hp,hR⟩

lemma region_closed : IsClosed A.region := by
  apply closed_exists (fun x : Point E => fun p =>
    x.1 = A.useMean p ∧ x.2.1 ≤ A.gainMean p ∧ x.2.2 ≤ entropy p)
  exact (isClosed_eq continuous_fst.fst
    (A.continuous_use.comp continuous_snd.subtype_val)).inter
    ((isClosed_le continuous_fst.snd.fst
      (A.continuous_gain.comp continuous_snd.subtype_val)).inter
      (isClosed_le continuous_fst.snd.snd
        (entropy_cont.comp continuous_snd.subtype_val)))

variable (L : StrongDual ℝ (Point E))

def part : (E → ℝ) →ₗ[ℝ] ℝ :=
  L.toLinearMap.comp (LinearMap.inl ℝ (E → ℝ) (ℝ × ℝ))

def val (x : Point E) (f : (E → ℝ) →ₗ[ℝ] ℝ) (b c : ℝ) :=
  f x.1 + b * x.2.1 + c * x.2.2

lemma split_val (x : Point E) :
    L x = val x (part L) (L (0,1,0)) (L (0,0,1)) := by
  have h : x = (x.1,0,0) + x.2.1 • ((0,1,0) : Point E) + x.2.2 • ((0,0,1) : Point E) := by
    ext <;> simp
  conv => lhs; rw [h, map_add, map_add, map_smul, map_smul]
  change L (x.1,0,0) + x.2.1 * L (0,1,0) + x.2.2 * L (0,0,1) =
    L (x.1,0,0) + L (0,1,0) * x.2.1 + L (0,0,1) * x.2.2
  ring

lemma pos_of_bound {a b u : ℝ} (h : ∀ t : ℝ, 0 ≤ t → a - t*b < u) : 0 ≤ b := by
  by_contra! hb
  have ha := h 0 le_rfl
  rw [zero_mul, sub_zero] at ha
  have h' := h ((a-u)/b) (div_nonneg_of_nonpos (sub_nonpos.mpr ha.le) hb.le)
  rw [div_mul_cancel₀ _ hb.ne] at h'
  linarith

lemma coeff_pos (hne : A.region.Nonempty) (u : ℝ) (hl : ∀ y ∈ A.region, L y < u) :
    0 ≤ L (0,1,0) ∧ 0 ≤ L (0,0,1) := by
  obtain ⟨x,p,hp,h1,h2,h3⟩ := hne
  constructor
  · apply pos_of_bound (a := L x) (u := u)
    intro t ht
    rw [← smul_eq_mul, ← map_smul, ← map_sub]
    apply hl
    refine ⟨p,hp,?_,?_,?_⟩
    · simpa using h1
    · simpa using (sub_le_self _ ht).trans h2
    · simpa using h3
  · apply pos_of_bound (a := L x) (u := u)
    intro t ht
    rw [← smul_eq_mul, ← map_smul, ← map_sub]
    apply hl
    refine ⟨p,hp,?_,?_,?_⟩
    · simpa using h1
    · simpa using h2
    · simpa using (sub_le_self _ ht).trans h3

def energy (f : (E → ℝ) →ₗ[ℝ] ℝ) (b : ℝ) (i : ι) : ℝ :=
  f (A.useEdge i) + b * A.gain i

lemma score_eq (p : ι → ℝ) (f : (E → ℝ) →ₗ[ℝ] ℝ) (b : ℝ) :
    score p (A.energy f b) = val (A.point p) f b 1 := by
  simp only [score, energy, val, point, useMean, gainMean, map_sum, map_smul,
    smul_eq_mul, mul_add, sum_add_distrib, mul_sum, one_mul, mul_left_comm b]
  ring

end Family
end RC
