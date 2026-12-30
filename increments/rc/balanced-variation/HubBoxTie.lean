import HubBox

/-!
Variation on a closed set of equal-coordinate constraints. One
coordinate remains fixed. Perturbations preserve every equality.
-/

noncomputable section
open Finset
open scoped Classical
namespace RC.Box
variable {ι β : Type*}

def Tied (R : ι → ι → Prop) (p : ι → ℝ) := ∀ i j, R i j → p i = p j

lemma tied_closed (R : ι → ι → Prop) : IsClosed {p | Tied R p} := by
  have h : {p | Tied R p} = ⋂ i, ⋂ j, ⋂ _ : R i j, {p : ι → ℝ | p i = p j} := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Tied]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply i) (continuous_apply j)

def Slice (R : ι → ι → Prop) (o : ι) (q : ℝ) : Set (ι → ℝ) :=
  {p | ∀ i, p i ∈ Set.Icc (0 : ℝ) 1} ∩ ({p | p o = q} ∩ {p | Tied R p})

lemma slice_compact (R : ι → ι → Prop) (o : ι) (q : ℝ) : IsCompact (Slice R o q) := by
  exact (isCompact_pi_infinite fun _ => isCompact_Icc).inter_right
    ((isClosed_eq (continuous_apply o) continuous_const).inter (tied_closed R))

lemma slice_flow {R : ι → ι → Prop} {o : ι} {q : ℝ} {p v : ι → ℝ}
    (hi : Inside p) (hf : p o = q) (hp : Tied R p) (hv : Tied R v) (ho : v o = 0) (s : ℝ) :
    path p v s ∈ Slice R o q := by
  refine ⟨fun i => ⟨(flow_bounds (hi i) (v i) s).1.le,(flow_bounds (hi i) (v i) s).2.le⟩,?_,?_⟩
  · change flow (p o) (v o) s = q
    simp [flow,ho,hf]
  · intro i j he
    simp only [path,hp i j he,hv i j he]

variable [Fintype ι]

def SliceCritical (R : ι → ι → Prop) (o : ι) (q : ℝ)
    (S : Finset β) (a b : β → ι → ℕ) (c : β → ℝ) (p : ι → ℝ) :=
  Inside p ∧ p o = q ∧ Tied R p ∧
    ∀ v : ι → ℝ, v o = 0 → Tied R v →
      gradient S a b c p v = 0 ∧ 0 ≤ curvature S a b c p v

theorem select_slice (R : ι → ι → Prop) (o : ι) (q : ℝ)
    (S : Finset β) (a b : β → ι → ℕ) (c : β → ℝ)
    (hpos : ∀ j ∈ S, ∀ i, 0 < a j i ∧ 0 < b j i)
    {x : ι → ℝ} (hx : Inside x) (ho : x o = q) (hr : Tied R x)
    (hn : total S a b c x < 0) :
    ∃ p, SliceCritical R o q S a b c p ∧ total S a b c p ≤ total S a b c x := by
  have hcont : Continuous (total S a b c) := by
    unfold total term
    fun_prop
  have hxD : x ∈ Slice R o q := ⟨fun i => ⟨(hx i).1.le,(hx i).2.le⟩,ho,hr⟩
  obtain ⟨p,hp,hm⟩ := (slice_compact R o q).exists_isMinOn ⟨x,hxD⟩ hcont.continuousOn
  have hneg := (hm hxD).trans_lt hn
  have hi : Inside p := by
    intro i
    have hz : p i ≠ 0 ∧ p i ≠ 1 := by
      by_contra h
      have he : total S a b c p = 0 := by
        refine sum_eq_zero fun j hj => ?_
        rw [term,prod_eq_zero (mem_univ i) ?_,mul_zero]
        obtain ⟨ha,hb⟩ := hpos j hj i
        by_cases hi : p i = 0
        · simp [hi,zero_pow ha.ne']
        have hi' : p i = 1 := by by_contra h1;exact h ⟨hi,h1⟩
        simp [hi',zero_pow hb.ne']
      exact hneg.ne he
    exact ⟨lt_of_le_of_ne (hp.1 i).1 hz.1.symm,lt_of_le_of_ne (hp.1 i).2 hz.2⟩
  refine ⟨p,⟨hi,hp.2.1,hp.2.2,?_⟩,hm hxD⟩
  intro v hv ht
  have hbase : ∀ s, total S a b c (path p v 0) ≤ total S a b c (path p v s) := by
    rw [path_zero]
    exact fun s => hm (slice_flow hi hp.2.1 hp.2.2 ht hv s)
  have hh := min_second hbase (path_deriv S a b c hi v) (path_second S a b c hi v 0)
  simpa only [path_zero] using hh

end RC.Box
