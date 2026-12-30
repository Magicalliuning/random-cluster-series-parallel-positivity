import HubMarginGraph
import HubTripleSelect

/-!
Uniform crossing allowances survive every deletion in the four-contact
reduction, in the same direction as the sign. Thus a bad ratio can be
localized without changing the palette, marks, vertex type or cluster
weight.
-/
noncomputable section
open Finset
open scoped Classical
namespace RC.Hub.Triple

def AllowedLoss (L : Law) (s : ℝ) := 0 ≤ L.cov + s*(L.J * L.Z)

lemma losses_scale (L : Law) (s v : ℝ) :
    (L.scale v).cov + s*((L.scale v).J*(L.scale v).Z) =
      v^2*(L.cov + s*(L.J*L.Z)) := by
  rw [Law.scale_cov,scale_total]
  simp only [Law.scale]
  ring

lemma jump_lower {q : ℝ} (hq : 0 < q) (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i)
    {n x y k t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    n*(w00 q z).J ≤
      (combine n x y k t (w00 q z) (w05 q z) (w09 q z) (w12 q z) (w13 q z)).J := by
  have hb := mul_nonneg hx (add_nonneg (hz 12) (mul_nonneg hq.le (hz 6)))
  have hc := mul_nonneg hy (add_nonneg (hz 10) (mul_nonneg hq.le (hz 8)))
  simp only [combine,w05,w09,w12,w13]
  linarith only [hb,hc]

variable {V : Type*} [Fintype V]

lemma jump_nonneg (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (hq : 0 < q) (hz : ∀ e ∈ E, 0 ≤ z e) :
    0 ≤ (baseLaw E z q a).J := by
  rw [actual]
  exact add_nonneg (masses_nn _ _ _ hq hz a 6) (masses_nn _ _ _ hq hz a 8)

lemma total_nonneg' (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (hq : 0 < q) (hz : ∀ e ∈ E, 0 ≤ z e) :
    0 ≤ (baseLaw E z q a).Z := by
  rw [baseLaw,readLaw_Z]
  unfold RC.Hub.Z μ
  simp only [if_true]
  exact sum_nonneg fun _ hA => mul_nonneg (pow_nonneg hq.le _)
    (prod_nonneg fun i hi => hz _ (mem_powerset.mp hA hi))

lemma jump_graph (E F : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hd : Disjoint E F) (hm : MeetsAtMarks E F a)
    (h1 : ∀ x, s(a 1,x) ∉ F) (hq : 0 < q)
    (hz : ∀ e ∈ E ∪ F, 0 ≤ z e) :
    masses F z q a 14 * (baseLaw E z q a).J ≤ q ^ Nat.card V * (baseLaw (E ∪ F) z q a).J := by
  have hs := sparse_network F z q a ha h1
  have hh := graph_law E F z q a ha hd hm
  rw [sparse_law q _ hs] at hh
  have he := masses_nn E z q hq (fun e hi => hz e (mem_union_left _ hi)) a
  have hf := masses_nn F z q hq (fun e hi => hz e (mem_union_right _ hi)) a
  rw [actual,actual]
  exact (jump_lower hq _ he (hf 7) (hf 11) (n := masses F z q a 14)
    (k := masses F z q a 13) (t := masses F z q a 5)).trans_eq (congrArg Law.J hh.symm)

theorem allowance₁ (E F : Ed V) (z : Sym2 V → ℝ) (q s : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hd : Disjoint E F) (hm : MeetsAtMarks E F a)
    (h1 : ∀ x, s(a 1,x) ∉ F) (hq : 0 < q) (hq' : q < 1) (hs : 0 ≤ s)
    (hz : ∀ e ∈ E ∪ F, 0 ≤ z e)
    (h : AllowedLoss (baseLaw E z q a) s) : AllowedLoss (baseLaw (E ∪ F) z q a) s := by
  have hj := jump_nonneg E z q a hq (fun _ he => hz _ (mem_union_left _ he))
  have hz' := total_nonneg' (E ∪ F) z q a hq hz
  have hr : (-s*(baseLaw E z q a).J)*(baseLaw E z q a).Z ≤ (baseLaw E z q a).cov := by
    unfold AllowedLoss at h
    linarith only [h]
  have ht := margin_graph E F z q _ a ha hd hm h1 hq hq' hz hr
    ((mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq'.le)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hj)).trans hj)
  have hu := mul_le_mul_of_nonneg_right (jump_graph E F z q a ha hd hm h1 hq hz)
    (mul_nonneg hs hz')
  unfold AllowedLoss
  apply nonneg_of_mul_nonneg_right _ (pow_pos hq (Nat.card V))
  linarith only [ht,hu]

lemma allowed_swap (E : Ed V) (z : Sym2 V → ℝ) (q s : ℝ) (a : Quad V) :
    AllowedLoss (baseLaw E z q ![a 1,a 0,a 2,a 3]) s ↔ AllowedLoss (baseLaw E z q a) s := by
  rw [AllowedLoss,AllowedLoss,baseLaw_cov_swap01,baseLaw,baseLaw,readLaw_Z,readLaw_Z]
  change (0 ≤ _ + s*(μ E z q ∅ (Jump (a 1) (a 0) (a 2) (a 3)) * RC.Hub.Z E z q ∅)) ↔ _
  have hh : Jump (a 1) (a 0) (a 2) (a 3) = Jump (a 0) (a 1) (a 2) (a 3) := by
    funext A
    unfold Jump
    rw [Sym2.eq_swap]
  rw [hh]
  rfl

lemma allowed_pair (E : Ed V) (z : Sym2 V → ℝ) (q s : ℝ) (a : Quad V) :
    AllowedLoss (baseLaw E z q ![a 2,a 3,a 0,a 1]) s ↔ AllowedLoss (baseLaw E z q a) s := by
  have ht : baseLaw E z q ![a 2,a 3,a 0,a 1] = (baseLaw E z q a).turn :=
    (readLaw_turn E z q ∅ (a 0) (a 1) (a 2) (a 3)).symm
  rw [AllowedLoss,AllowedLoss,baseLaw_cov_swapPairs,ht]
  have he (L : Law) : L.turn.Z = L.Z := by simp only [Law.Z,Law.turn];ring
  rw [he]
  rfl

theorem allowance (E F : Ed V) (z : Sym2 V → ℝ) (q s : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hd : Disjoint E F) (hm : MeetsAtMarks E F a)
    (ho : ∃ i, ∀ x, s(a i,x) ∉ F) (hq : 0 < q) (hq' : q < 1) (hs : 0 ≤ s)
    (hz : ∀ e ∈ E ∪ F, 0 ≤ z e)
    (h : AllowedLoss (baseLaw E z q a) s) : AllowedLoss (baseLaw (E ∪ F) z q a) s := by
  have tr (p : Quad (Fin 4)) (hp : Function.Injective p)
      (hi : ∀ x, s(a (p 1),x) ∉ F)
      (he : ∀ K, AllowedLoss (baseLaw K z q (a ∘ p)) s ↔ AllowedLoss (baseLaw K z q a) s) :
      AllowedLoss (baseLaw (E ∪ F) z q a) s := by
    apply (he _).mp
    refine allowance₁ E F z q s (a ∘ p) (ha.comp hp) hd ?_ hi hq hq' hs hz ((he E).mpr h)
    intro u v w hx hy
    obtain ⟨j,rfl⟩ := hm u v w hx hy
    obtain ⟨k,hk⟩ := Finite.injective_iff_surjective.mp hp j
    exact ⟨k,congrArg a hk⟩
  obtain ⟨i,hi⟩ := ho
  fin_cases i
  · exact tr ![1,0,2,3] (by intro x y;fin_cases x <;> fin_cases y <;> decide)
      hi (fun K => allowed_swap K z q s a)
  · exact allowance₁ E F z q s a ha hd hm hi hq hq' hs hz h
  · exact tr ![3,2,0,1] (by intro x y;fin_cases x <;> fin_cases y <;> decide)
      hi (fun K => (allowed_swap K z q s ![a 2,a 3,a 0,a 1]).trans (allowed_pair K z q s a))
  · exact tr ![2,3,0,1] (by intro x y;fin_cases x <;> fin_cases y <;> decide)
      hi (fun K => allowed_pair K z q s a)

end RC.Hub.Triple
