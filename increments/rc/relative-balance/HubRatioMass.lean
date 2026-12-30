import HubRatioLocal
import HubIncident

/-!
Finite pinned random-cluster sums and changes of a single activity.
A free set and a set present by conditioning are kept separate. All
probabilities below refer to the finite law on subsets of the free set.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
namespace RC.Relative
open RC.Hub RC.Hub.Base

variable {V : Type*} [Fintype V]

def Up (P : Event V) : Prop := ∀ ⦃A B : Ed V⦄, A ⊆ B → P A → P B

def allEvent : Event V := fun _ => True

def atom (I : Ed V) (q : ℝ) (z : Sym2 V → ℝ) (P : Event V) (A : Ed V) : ℝ :=
  (if P (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ e ∈ A, z e

def opened (E I : Ed V) (q : ℝ) (z : Sym2 V → ℝ) (P : Event V) (e : Sym2 V) :=
  z e * μ (E.erase e) z q (insert e I) P

def rate (E I : Ed V) (q : ℝ) (z : Sym2 V → ℝ) (P : Event V) (e : Sym2 V) :=
  opened E I q z P e / μ E z q I P

variable {E I : Ed V} {q : ℝ} {z : Sym2 V → ℝ} {P : Event V} {e : Sym2 V}

lemma cell_nn (I : Ed V) (P : Event V) (A : Ed V)
    (hq : 0 < q) (hz : ∀ e ∈ A, 0 < z e) : 0 ≤ atom I q z P A := by
  apply mul_nonneg
  · split
    · exact pow_nonneg hq.le _
    · exact le_rfl
  exact prod_nonneg fun e he => (hz e he).le

lemma mass_nn (I : Ed V) (P : Event V)
    (hq : 0 < q) (hz : ∀ e ∈ E, 0 < z e) : 0 ≤ μ E z q I P :=
  sum_nonneg fun A hA => cell_nn I P A hq (fun e he => hz e (mem_powerset.mp hA he))

lemma cell_le (I : Ed V) (P : Event V) {A : Ed V} (h : A ⊆ E)
    (hq : 0 < q) (hz : ∀ e ∈ E, 0 < z e) : atom I q z P A ≤ μ E z q I P :=
  single_le_sum (f := atom I q z P) (fun B hB =>
    cell_nn I P B hq (fun e he => hz e (mem_powerset.mp hB he))) (mem_powerset.mpr h)

lemma mass_pos (hq : 0 < q) (hz : ∀ e ∈ E, 0 < z e) (hp : P (I ∪ E)) :
    0 < μ E z q I P := by
  apply lt_of_lt_of_le _ (cell_le I P (Subset.refl E) hq hz)
  rw [atom,if_pos hp]
  exact mul_pos (pow_pos hq _) (prod_pos hz)

lemma mass_zero (hup : Up P) (hp : ¬ P (I ∪ E)) (q : ℝ) (z : Sym2 V → ℝ) :
    μ E z q I P = 0 := by
  unfold μ
  refine sum_eq_zero fun A hA => ?_
  have hn : ¬ P (I ∪ A) := fun h => hp (hup (union_subset_union (Subset.refl _) (mem_powerset.mp hA)) h)
  rw [if_neg hn,zero_mul]

lemma mass_same (I : Ed V) (q : ℝ) (P : Event V) {w : Sym2 V → ℝ}
    (h : ∀ i ∈ E, z i = w i) : μ E z q I P = μ E w q I P := by
  unfold μ
  refine sum_congr rfl fun A hA => ?_
  rw [prod_congr (s₂ := A) (g := w) rfl (fun e he => h e (mem_powerset.mp hA he))]

lemma mass_parts (I : Ed V) (q : ℝ) (z : Sym2 V → ℝ) (P : Event V) (he : e ∈ E) :
    μ E z q I P = μ (E.erase e) z q I P + opened E I q z P e := by
  simpa only [insert_erase he,opened] using mass_insert (E.erase e) z q I P (notMem_erase e E)

lemma opened_eq (h : 0 < μ E z q I P) (e : Sym2 V) :
    opened E I q z P e = rate E I q z P e * μ E z q I P :=
  (div_mul_cancel₀ _ h.ne').symm

lemma shut_eq (h : 0 < μ E z q I P) (he : e ∈ E) :
    μ (E.erase e) z q I P = (1-rate E I q z P e) * μ E z q I P := by
  have hh := mass_parts I q z P he
  rw [opened_eq h] at hh
  linarith only [hh]

lemma rate_bounds (hq : 0 < q) (hz : ∀ e ∈ E, 0 < z e) (hp : P (I ∪ E)) (he : e ∈ E) :
    0 ≤ rate E I q z P e ∧ rate E I q z P e ≤ 1 := by
  have hdel : ∀ i ∈ E.erase e, 0 < z i := fun i hi => hz i (mem_of_mem_erase hi)
  have hm := mass_pos hq hz hp
  refine ⟨div_nonneg (mul_nonneg (hz e he).le (mass_nn _ _ hq hdel)) hm.le,?_⟩
  apply (div_le_one hm).mpr
  exact (le_add_of_nonneg_left (mass_nn I P hq hdel)).trans_eq (mass_parts I q z P he).symm

lemma wire_mono (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E, 0 < z e)
    (hu : Up P) (I : Ed V) (e : Sym2 V) : μ E z q I P ≤ μ E z q (insert e I) P := by
  unfold μ
  refine sum_le_sum fun A hA => ?_
  have hnn : 0 ≤ ∏ i ∈ A, z i :=
    prod_nonneg fun i hi => (hz i (mem_powerset.mp hA hi)).le
  apply mul_le_mul_of_nonneg_right _ hnn
  have hsub : I ∪ A ⊆ insert e I ∪ A := union_subset_union (subset_insert _ _) (Subset.refl _)
  by_cases h : P (I ∪ A)
  · rw [if_pos h,if_pos (hu hsub h)]
    exact pow_le_pow_of_le_one hq.le hq'.le (count_anti hsub)
  rw [if_neg h]
  split
  · exact pow_nonneg hq.le _
  exact le_rfl

lemma rate_floor (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E, 0 < z e)
    (hu : Up P) (hp : P (I ∪ E)) (he : e ∈ E) :
    z e/(1+z e) ≤ rate E I q z P e := by
  have hm := mass_pos hq hz hp
  have h₀ := wire_mono (E := E.erase e) hq hq' (fun i hi => hz i (mem_of_mem_erase hi)) hu I e
  have hepos := hz e he
  rw [rate,div_le_div_iff₀ (by positivity) hm]
  rw [mass_parts I q z P he,opened]
  linarith only [mul_le_mul_of_nonneg_left h₀ hepos.le]

lemma ordinary_rate (I : Ed V) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ E, 0 < z e) (he : e ∈ E) :
    let b := rate E I q z allEvent e
    b < 1 ∧ q * b ≤ z e * (1-b) := by
  have hd : ∀ i ∈ E.erase e, 0 < z i := fun i hi => hz i (mem_of_mem_erase hi)
  have ht := mass_pos (I := I) (P := allEvent) hq hz trivial
  have hc := mass_pos (I := I) (P := allEvent) hq hd trivial
  have hs := shut_eq ht he
  have ho := opened_eq ht e
  have hh : q * μ (E.erase e) z q (insert e I) allEvent ≤ μ (E.erase e) z q I allEvent := by
    induction e using Sym2.ind with
    | _ x y =>
      change q * Z _ z q _ ≤ Z _ z q _
      rw [tilt]
      exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hq'.le) (mass_nn _ _ hq hd))
  constructor
  · apply sub_pos.mp
    exact pos_of_mul_pos_left (hs ▸ hc) ht.le
  apply le_of_mul_le_mul_right _ ht
  rw [mul_assoc,← ho,mul_assoc,← hs,opened,mul_left_comm q]
  exact mul_le_mul_of_nonneg_left hh (hz e he).le

end RC.Relative
