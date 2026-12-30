import HubRatioReserve
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.FunProp

/-!
Optimization of the relative joint probability without a damping
factor. All coordinates have exact first-moment balance at the same
strictly positive finite activity vector. The cluster weight is fixed.
-/
noncomputable section
open Finset
open scoped Classical
namespace RC.Relative
open RC.Hub RC.Hub.Base

variable {V : Type*} [Fintype V] {E I : Ed V} {q : ℝ} {z : Sym2 V → ℝ}
  {X Y : Event V} {e : Sym2 V} {δ : ℝ}

def Proper (E I : Ed V) (X Y : Event V) (q : ℝ) :=
  ∀ w : Sym2 V → ℝ, (∀ j ∈ E, 0 < w j) → ∀ j ∈ E,
    good (E.erase j) I X Y q w ∧ good (E.erase j) (insert j I) X Y q w

def Balanced (E I : Ed V) (X Y : Event V) (q : ℝ) (z : Sym2 V → ℝ) :=
  ∀ j ∈ E, rate E I q z (both X Y) j + rate E I q z allEvent j =
    rate E I q z X j + rate E I q z Y j

theorem mass_continuous (E I : Ed V) (q : ℝ) (P : Event V) :
    Continuous (fun z : Sym2 V → ℝ => μ E z q I P) := by
  unfold μ
  fun_prop

theorem relative_continuous (hq : 0 < q) (ht : both X Y (I ∪ E))
    {D : Set (Sym2 V → ℝ)} (hd : ∀ w ∈ D, ∀ e ∈ E, 0 < w e) :
    ContinuousOn (relative E I X Y q) D := by
  have h x := (mass_continuous E I q x).continuousOn (s := D)
  exact ((h _).mul (h _)).div ((h _).mul (h _))
    (fun w hw => (mul_pos (mass_pos hq (hd w hw) ht.1) (mass_pos hq (hd w hw) ht.2)).ne')

/-- An interior stationary point with value no larger than the input.
The explicit bounds depend only on the edge count, q and the prescribed
deficit. No assumption of compactness at vanishing event masses is used. -/
theorem bounded_balance (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E, 0 < z e)
    (hx : Up X) (hy : Up Y) (ht : both X Y (I ∪ E))
    (hfull : ∀ e ∈ E, both X Y (I ∪ E.erase e))
    (hproper : Proper E I X Y q)
    (hδ : 0 < δ) (hr : δ ≤ 1-relative E I X Y q z) :
    ∃ w : Sym2 V → ℝ, (∀ e ∈ E, 0 < w e) ∧
      relative E I X Y q w ≤ relative E I X Y q z ∧
      (∀ e ∈ E, floorWeight E q δ ≤ w e ∧ w e ≤ 2/δ) ∧
      Balanced E I X Y q w := by
  let lo := fun e => min (floorWeight E q δ / 2) (z e)
  let hi := fun e => max (2/δ+1) (z e)
  let D := {w : Sym2 V → ℝ | ∀ e, w e ∈ Set.Icc (lo e) (hi e)}
  have hD : IsCompact D := isCompact_pi_infinite fun _ => isCompact_Icc
  have hzD : z ∈ D := fun e => ⟨min_le_right _ _,le_max_right _ _⟩
  have hf := floor_pos E hq hδ
  have hpos (u : Sym2 V → ℝ) (hu : u ∈ D) : ∀ e ∈ E, 0 < u e :=
    fun e he => (lt_min (by positivity : 0 < floorWeight E q δ / 2) (hz e he)).trans_le (hu e).1
  obtain ⟨w,hw,hmin⟩ := hD.exists_isMinOn ⟨z,hzD⟩ (relative_continuous hq ht hpos)
  have hw' := hpos w hw
  have hle := hmin hzD
  have hr' : δ ≤ 1-relative E I X Y q w := hr.trans (sub_le_sub_left hle _)
  have ht' (e : Sym2 V) (he : e ∈ E) : w e ≤ 2/δ :=
    activity_ceiling hq hq' hw' hx hy ht he (hproper _ hw' e he).2 hδ hr'
  have hu (e : Sym2 V) (he : e ∈ E) : w e < hi e :=
    lt_of_lt_of_le (by linarith only [ht' e he] : w e < 2/δ+1) (le_max_left _ _)
  have hcmp (e : Sym2 V) (he : e ∈ E) (t : ℝ) (hlo : lo e ≤ (1+t)*w e)
      (hhi : (1+t)*w e ≤ hi e) :
      0 ≤ comparison (rate E I q w (both X Y) e) (rate E I q w allEvent e)
        (rate E I q w X e) (rate E I q w Y e) t := by
    have hd : changed w e t ∈ D := by
      intro i
      by_cases h : i = e
      · subst i;rw [changed,if_pos rfl];exact ⟨hlo,hhi⟩
      rw [changed,if_neg h]
      exact hw i
    exact compare_at_min hq hw' ht he (hpos _ hd) (hmin hd)
  have hs (e : Sym2 V) (he : e ∈ E) : Slope E I X Y q w e := by
    have he' := hw' e he
    have hp : 0 < (hi e-w e)/w e := div_pos (sub_pos.mpr (hu e he)) he'
    refine forward_slope hp fun t ht0 ht1 => hcmp e he t ?_ ?_
    · linarith only [(hw e).1,mul_pos ht0 he']
    · linarith only [(lt_div_iff₀ he').mp ht1]
  have hl (e : Sym2 V) (he : e ∈ E) : floorWeight E q δ ≤ w e :=
    activity_floor hq hq' hw' ht (fun i h => (hproper _ hw' i h).1) hs hδ hr' he (hfull e he)
  refine ⟨w,hw',hle,fun i h => ⟨hl i h,ht' i h⟩,?_⟩
  intro j hj
  have hp := hw' j hj
  have h₁ : lo j < w j :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith only [hf,hl j hj])
  have h₂ := hu j hj
  refine two_sided_balance (div_pos (sub_pos.mpr h₁) hp)
    (div_pos (sub_pos.mpr h₂) hp) fun t ht0 ht1 => hcmp j hj t ?_ ?_
  · have hneg : -t < (w j - lo j)/w j := by linarith only [ht0]
    linarith only [(lt_div_iff₀ hp).mp hneg]
  · linarith only [(lt_div_iff₀ hp).mp ht1]

end RC.Relative
