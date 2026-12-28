import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open Finset Real
open scoped Classical

namespace RC

/-- Each input gets its own subset on which some other input has the opposite trace. -/
theorem trace_labels {ι E : Type*} [DecidableEq E] [Fintype ι] (A : ι → Finset E)
    (hi : Function.Injective A) :
    ∃ L : ι → Finset E, Function.Injective L ∧
      ∀ x, ∃ y, L x ⊆ A x \ A y := by
  let t := fun i => univ.biUnion fun j => (A i \ A j).powerset
  suffices h : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card by
    obtain ⟨L,hL,h⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp h
    refine ⟨L,hL,fun x => ?_⟩
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp (h x)
    exact ⟨y,mem_powerset.mp hy⟩
  intro s
  have h := card_le_card_shatterer (s.image A)
  rw [card_image_of_injective _ hi] at h
  apply h.trans
  apply card_le_card
  intro U hu
  have hh := mem_shatterer.mp hu
  obtain ⟨B,hB,hU⟩ := hh.exists_superset
  obtain ⟨C,hC,hC'⟩ := hh (empty_subset _)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hB
  obtain ⟨j,_,rfl⟩ := mem_image.mp hC
  refine mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨j,mem_univ _,mem_powerset.mpr ?_⟩⟩
  intro e he
  exact mem_sdiff.mpr ⟨hU he,fun h' => notMem_empty e (hC' ▸ mem_inter.mpr ⟨he,h'⟩)⟩

lemma cost_power {q r a b : ℝ} (hq : 0 < q) (hr : 1 ≤ r)
    (hqr : 2 ≤ (1+q)^r) (hb : 0 ≤ b) (hba : b ≤ a) :
    a^r + b^r ≤ (a + q*b)^r := by
  have hrp := zero_lt_one.trans_le hr
  rcases hb.eq_or_lt with h|h
  · simp [← h,zero_rpow hrp.ne']
  have hbq := mul_pos hq h
  let u := a - b + q*b
  have hu : 0 < u := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hba) hbq
  have h₁ : 0 ≤ q*b/u := (div_pos hbq hu).le
  have h₂ : 0 ≤ (a-b)/u := div_nonneg (sub_nonneg.mpr hba) hu.le
  have hn : q*b/u + (a-b)/u = 1 := by
    rw [← add_div, add_comm,div_self hu.ne']
  have h₃ : b ∈ Set.Ici (0:ℝ) := hb
  have h₄ : a+q*b ∈ Set.Ici (0:ℝ) := add_nonneg (hb.trans hba) hbq.le
  have ha := (convexOn_rpow hr).2 h₃ h₄ h₁ h₂ hn
  have hc := (convexOn_rpow hr).2 h₃ h₄ h₂ h₁ (by rw [add_comm]; exact hn)
  simp only [smul_eq_mul] at ha hc
  rw [show q*b/u*b+(a-b)/u*(a+q*b) = a by field_simp; unfold u; ring] at ha
  rw [show (a-b)/u*b+q*b/u*(a+q*b) = (1+q)*b by field_simp; unfold u; ring,
    mul_rpow (by linarith : 0 ≤ 1+q) hb] at hc
  have hd := mul_le_mul_of_nonneg_right hqr (rpow_nonneg hb r)
  linarith only [ha,hc,hd,congrArg (· * b^r) hn,congrArg (· * (a+q*b)^r) hn]

variable {E : Type*} [DecidableEq E]

def Regular (q : ℝ) (H : Finset E) (f : Finset E → ℝ) : Prop :=
  (∀ S ⊆ H, 0 ≤ f S) ∧ ∀ S ⊆ H, ∀ e ∈ S, q * f S ≤ f (S.erase e)

def Covered (H : Finset E) (f g : Finset E → ℝ) : Prop :=
  ∀ U ⊆ H, ∃ T ⊆ H, U ⊆ T ∧ g U ≤ f T

/-- The envelope over supersets is bounded from L1 to Lr, in counting measure. -/
theorem packing {q r : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hr : 1 ≤ r)
    (hqr : 2 ≤ (1+q)^r) (H : Finset E) (f g : Finset E → ℝ)
    (hf : Regular q H f) (hg : ∀ U ⊆ H, 0 ≤ g U) (hc : Covered H f g) :
    (∑ U ∈ H.powerset, g U ^ r) ≤ (∑ T ∈ H.powerset, f T) ^ r := by
  have hr0 := (zero_lt_one.trans_le hr).le
  induction H using Finset.induction_on generalizing f g with
  | empty =>
    obtain ⟨T,ht,_,h⟩ := hc ∅ (Subset.refl _)
    rw [subset_empty.mp ht] at h
    simpa only [powerset_empty, sum_singleton] using
      rpow_le_rpow (hg ∅ (Subset.refl _)) h hr0
  | @insert e H he ih =>
    let F := fun T => f (insert e T)
    let M := fun T => max (f T) (F T)
    have sub {T : Finset E} (ht : T ⊆ H) : T ⊆ insert e H := ht.trans (subset_insert _ _)
    have cut {T : Finset E} (ht : T ⊆ insert e H) : T.erase e ⊆ H := by
      intro i hi
      exact (mem_insert.mp (ht (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
    have hF : Regular q H F := by
      refine ⟨fun T ht => hf.1 _ (insert_subset_insert _ ht),?_⟩
      intro T ht i hi
      have hni : i ≠ e := fun h => he (h ▸ ht hi)
      have hl := hf.2 _ (insert_subset_insert e ht) i (mem_insert_of_mem hi)
      rw [erase_insert_of_ne hni.symm] at hl
      exact hl
    have hM : Regular q H M := by
      refine ⟨fun T ht => le_max_of_le_left (hf.1 _ (sub ht)),?_⟩
      intro T ht i hi
      unfold M
      rw [mul_max_of_nonneg _ _ hq.le]
      exact max_le_max (hf.2 _ (sub ht) i hi) (hF.2 _ ht i hi)
    have hc₀ : Covered H M g := by
      intro U hu
      obtain ⟨T,ht,hut,hle⟩ := hc U (sub hu)
      have ht' := cut ht
      refine ⟨T.erase e,ht',subset_erase.mpr ⟨hut,fun h => he (hu h)⟩,?_⟩
      by_cases h : e ∈ T
      · apply le_max_of_le_right
        unfold F
        rwa [insert_erase h]
      · apply le_max_of_le_left
        rwa [erase_eq_of_notMem h]
    have hc₁ : Covered H F (fun T => g (insert e T)) := by
      intro U hu
      obtain ⟨T,ht,hut,hle⟩ := hc _ (insert_subset_insert e hu)
      have h : e ∈ T := hut (mem_insert_self _ _)
      have hu' : U ⊆ T := (subset_insert _ _).trans hut
      refine ⟨T.erase e,cut ht,subset_erase.mpr ⟨hu',fun h => he (hu h)⟩,?_⟩
      unfold F
      rwa [insert_erase h]
    have ha := ih M g hM (fun U hu => hg U (sub hu)) hc₀
    have hb := ih F _ hF (fun U hu => hg _ (insert_subset_insert e hu)) hc₁
    have hpos : 0 ≤ ∑ T ∈ H.powerset, F T :=
      sum_nonneg fun _ ht => hF.1 _ (mem_powerset.mp ht)
    have hm : (∑ T ∈ H.powerset, F T) ≤ ∑ T ∈ H.powerset, M T :=
      sum_le_sum fun _ _ => le_max_right _ _
    rw [sum_powerset_insert he, sum_powerset_insert he]
    apply le_trans (add_le_add ha hb)
    apply le_trans (cost_power hq hr hqr hpos hm)
    apply rpow_le_rpow (add_nonneg (hpos.trans hm) (mul_nonneg hq.le hpos)) _ hr0
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun T ht => ?_
    have hs := mem_powerset.mp ht
    have hdom := hf.2 _ (insert_subset_insert e hs) e (mem_insert_self _ _)
    rw [erase_insert (show e ∉ T from fun h => he (hs h))] at hdom
    have hsmall := mul_le_of_le_one_left (hF.1 _ hs) hq1
    dsimp only [M,F] at hsmall ⊢
    rcases le_total (f T) (f (insert e T)) with h|h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
end RC
