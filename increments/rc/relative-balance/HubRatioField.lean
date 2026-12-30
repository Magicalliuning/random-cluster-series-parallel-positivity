import HubRatioMass

/-!
Exact one-edge variation of the relative joint probability. The division
by the current event masses is only used with nonempty upper events.
-/
noncomputable section
open Finset
open scoped Classical
namespace RC.Relative
open RC.Hub RC.Hub.Base
variable {V : Type*} [Fintype V]

def both (X Y : Event V) : Event V := fun A => X A ∧ Y A

def good (E I : Ed V) (X Y : Event V) (q : ℝ) (z : Sym2 V → ℝ) :=
  μ E z q I X * μ E z q I Y ≤ μ E z q I (both X Y) * μ E z q I allEvent

def relative (E I : Ed V) (X Y : Event V) (q : ℝ) (z : Sym2 V → ℝ) :=
  μ E z q I (both X Y) * μ E z q I allEvent / (μ E z q I X * μ E z q I Y)

def changed (z : Sym2 V → ℝ) (e : Sym2 V) (t : ℝ) (f : Sym2 V) :=
  if f = e then (1+t)*z e else z f

variable {E I : Ed V} {X Y : Event V} {q : ℝ} {z : Sym2 V → ℝ} {e : Sym2 V}

lemma relative_mul (hq : 0 < q) (hz : ∀ i ∈ E, 0 < z i) (h : both X Y (I ∪ E)) :
    relative E I X Y q z * (μ E z q I X * μ E z q I Y) =
      μ E z q I (both X Y) * μ E z q I allEvent :=
  div_mul_cancel₀ _ (mul_pos (mass_pos hq hz h.1) (mass_pos hq hz h.2)).ne'

lemma relative_pos (hq : 0 < q) (hz : ∀ i ∈ E, 0 < z i) (h : both X Y (I ∪ E)) :
    0 < relative E I X Y q z :=
  div_pos (mul_pos (mass_pos hq hz h) (mass_pos hq hz (P := allEvent) trivial))
    (mul_pos (mass_pos hq hz h.1) (mass_pos hq hz h.2))

lemma bad_iff (hq : 0 < q) (hz : ∀ i ∈ E, 0 < z i) (h : both X Y (I ∪ E)) :
    ¬ good E I X Y q z ↔ relative E I X Y q z < 1 := by
  rw [relative,div_lt_one (mul_pos (mass_pos hq hz h.1) (mass_pos hq hz h.2)),good,not_le]

lemma deletion_bound (hq : 0 < q) (hz : ∀ i ∈ E, 0 < z i) (h : both X Y (I ∪ E))
    (he : e ∈ E) (hd : good (E.erase e) I X Y q z) :
    (1-rate E I q z X e)*(1-rate E I q z Y e) ≤
      relative E I X Y q z * (1-rate E I q z (both X Y) e) *
        (1-rate E I q z allEvent e) := by
  have hx := mass_pos hq hz h.1
  have hy := mass_pos hq hz h.2
  have hj := mass_pos hq hz h
  have ht := mass_pos hq hz (I := I) (P := allEvent) trivial
  unfold good at hd
  rw [shut_eq hx he,shut_eq hy he,shut_eq hj he,shut_eq ht he] at hd
  apply le_of_mul_le_mul_right _ (mul_pos hx hy)
  calc
    _ = (1-rate E I q z X e)*μ E z q I X *
        ((1-rate E I q z Y e)*μ E z q I Y) := by ring
    _ ≤ _ := hd
    _ = (1-rate E I q z (both X Y) e)*(1-rate E I q z allEvent e) *
        (μ E z q I (both X Y)*μ E z q I allEvent) := by ring
    _ = _ := by rw [← relative_mul hq hz h];ring

lemma forcing_bound (hq : 0 < q) (hz : ∀ i ∈ E, 0 < z i) (h : both X Y (I ∪ E))
    (he : e ∈ E) (hf : good (E.erase e) (insert e I) X Y q z) :
    rate E I q z X e * rate E I q z Y e ≤
      relative E I X Y q z * rate E I q z (both X Y) e * rate E I q z allEvent e := by
  have hx := mass_pos hq hz h.1
  have hy := mass_pos hq hz h.2
  have hj := mass_pos hq hz h
  have ht := mass_pos hq hz (I := I) (P := allEvent) trivial
  have hh : opened E I q z X e * opened E I q z Y e ≤
      opened E I q z (both X Y) e * opened E I q z allEvent e := by
    unfold opened
    rw [mul_mul_mul_comm (z e),mul_mul_mul_comm (z e) (μ _ _ _ _ (both X Y))]
    exact mul_le_mul_of_nonneg_left hf (mul_nonneg (hz e he).le (hz e he).le)
  rw [opened_eq hx,opened_eq hy,opened_eq hj,opened_eq ht] at hh
  apply le_of_mul_le_mul_right _ (mul_pos hx hy)
  calc
    _ = rate E I q z X e * μ E z q I X * (rate E I q z Y e * μ E z q I Y) := by ring
    _ ≤ _ := hh
    _ = rate E I q z (both X Y) e * rate E I q z allEvent e *
        (μ E z q I (both X Y)*μ E z q I allEvent) := by ring
    _ = _ := by rw [← relative_mul hq hz h];ring

lemma variation {P : Event V} (hm : 0 < μ E z q I P) (he : e ∈ E) (t : ℝ) :
    μ E (changed z e t) q I P =
      (1 + t * rate E I q z P e) * μ E z q I P := by
  have hs : ∀ i ∈ E.erase e, changed z e t i = z i :=
    fun i hi => if_neg (ne_of_mem_erase hi)
  rw [mass_parts _ _ (changed z e t) _ he,opened,mass_same I _ P hs,
    mass_same (insert e I) _ P hs,show changed z e t e = (1+t)*z e from if_pos rfl]
  rw [add_mul (1 : ℝ) (t * rate E I q z P e),one_mul,mul_assoc t,← opened_eq hm,opened]
  have h₁ := mass_parts I q z P he
  unfold opened at h₁
  linarith only [h₁]

lemma compare_at_min (hq : 0 < q) (hz : ∀ i ∈ E, 0 < z i) (h : both X Y (I ∪ E))
    (he : e ∈ E) {t : ℝ} (ht : ∀ i ∈ E, 0 < changed z e t i)
    (hm : relative E I X Y q z ≤ relative E I X Y q (changed z e t)) :
    0 ≤ comparison (rate E I q z (both X Y) e) (rate E I q z allEvent e)
      (rate E I q z X e) (rate E I q z Y e) t := by
  have hx := mass_pos hq hz h.1
  have hy := mass_pos hq hz h.2
  have hj := mass_pos hq hz h
  have h₀ := mass_pos hq hz (I := I) (P := allEvent) trivial
  have hh := (le_div_iff₀ (mul_pos (mass_pos hq ht h.1) (mass_pos hq ht h.2))).mp hm
  rw [variation hx he,variation hy he,variation hj he,variation h₀ he] at hh
  rw [comparison,sub_nonneg]
  apply le_of_mul_le_mul_right _ (mul_pos hj h₀)
  calc
    _ = relative E I X Y q z * ((1+t*rate E I q z X e)*μ E z q I X *
      ((1+t*rate E I q z Y e)*μ E z q I Y)) := by rw [← relative_mul hq hz h];ring
    _ ≤ _ := hh
    _ = _ := by ring

end RC.Relative
