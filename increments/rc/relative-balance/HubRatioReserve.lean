import HubRatioTop

/-!
Uniform interior bounds, using just one most probable configuration
of the joint event. If an edge is missing from that configuration its
activity is bounded away from zero by the one-sided slope condition.
Opening every remaining edge now gives an explicit lower bound for
the all-open probability, which in turn treats the other edges.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC
namespace RC.Relative
open RC.Hub RC.Hub.Base

variable {V : Type*} [Fintype V] {E I : Ed V} {q : ℝ} {z : Sym2 V → ℝ}
  {X Y : Event V} {e : Sym2 V} {δ : ℝ}

def cap (E : Ed V) : ℝ := E.powerset.card
def threshold (E : Ed V) (q δ : ℝ) := q * δ / cap E
def floorWeight (E : Ed V) (q δ : ℝ) := q * (threshold E q δ)^E.card / cap E

omit [Fintype V] in
lemma cap_ge (E : Ed V) : 1 ≤ cap E := by
  have h : 1 ≤ E.powerset.card := card_pos.mpr ⟨E,mem_powerset.mpr (Subset.refl _)⟩
  unfold cap
  exact_mod_cast h

omit [Fintype V] in
lemma cap_pos (E : Ed V) : 0 < cap E := zero_lt_one.trans_le (cap_ge _)

omit [Fintype V] in
lemma threshold_pos (E : Ed V) (hq : 0 < q) (hd : 0 < δ) :
    0 < threshold E q δ := div_pos (mul_pos hq hd) (cap_pos _)

omit [Fintype V] in
lemma floor_pos (E : Ed V) (hq : 0 < q) (hd : 0 < δ) :
    0 < floorWeight E q δ := div_pos (mul_pos hq (pow_pos (threshold_pos _ hq hd) _)) (cap_pos _)

def Slope (E I : Ed V) (X Y : Event V) (q : ℝ) (z : Sym2 V → ℝ) (e : Sym2 V) :=
  rate E I q z X e + rate E I q z Y e ≤
    rate E I q z (both X Y) e + rate E I q z allEvent e

theorem absence_bound (hq : 0 < q) (hq' : q < 1) (hz : ∀ j ∈ E, 0 < z j)
    (h : both X Y (I ∪ E)) (he : e ∈ E)
    (hd : good (E.erase e) I X Y q z) (hs : Slope E I X Y q z e)
    (hr : δ ≤ 1-relative E I X Y q z) :
    q * δ * (1-rate E I q z (both X Y) e) ≤ z e := by
  have ha := rate_bounds hq hz h he
  have hb := rate_bounds hq hz (I := I) (P := allEvent) trivial he
  have hc := rate_bounds hq hz h.1 he
  have hd' := rate_bounds hq hz h.2 he
  obtain ⟨hb1,hb2⟩ := ordinary_rate I hq hq' hz he
  have hu := rare_bound ha.2 hb.1 hb1 hc.1 hd'.1 (deletion_bound hq hz h he hd) hs
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr ha.2)).trans hu) hq.le).trans ?_
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (sub_pos.mpr hb1)).mpr hb2

theorem activity_ceiling (hq : 0 < q) (hq' : q < 1) (hz : ∀ j ∈ E, 0 < z j)
    (hx : Up X) (hy : Up Y) (h : both X Y (I ∪ E)) (he : e ∈ E)
    (hf : good (E.erase e) (insert e I) X Y q z)
    (hδ : 0 < δ) (hr : δ ≤ 1-relative E I X Y q z) : z e ≤ 2/δ := by
  have ha := rate_bounds hq hz h he
  have hb := rate_bounds hq hz (I := I) (P := allEvent) trivial he
  have hu := upper_bound (relative_pos hq hz h).le ha.1 ha.2 hb.2 (hz e he).le
    (rate_floor hq hq' hz hx h.1 he) (rate_floor hq hq' hz hy h.2 he)
    (forcing_bound hq hz h he hf)
  rw [le_div_iff₀ hδ,mul_comm]
  exact (mul_le_mul_of_nonneg_right hr (hz e he).le).trans hu

lemma heavy_cell {P : Event V} (hq : 0 < q) (hz : ∀ j ∈ E, 0 < z j) (h : P (I ∪ E)) :
    ∃ A ⊆ E, P (I ∪ A) ∧ μ E z q I P ≤ cap E * atom I q z P A := by
  obtain ⟨A,hA,hm⟩ := E.powerset.exists_max_image (atom I q z P)
    ⟨E,mem_powerset.mpr (Subset.refl _)⟩
  have hu : μ E z q I P ≤ cap E * atom I q z P A := by
    have hsum := sum_le_sum hm
    rwa [sum_const,nsmul_eq_mul] at hsum
  refine ⟨A,mem_powerset.mp hA,?_,hu⟩
  by_contra hn
  rw [atom,if_neg hn,zero_mul,mul_zero] at hu
  exact (mass_pos hq hz h).not_ge hu

lemma outside_heavy (hq : 0 < q) (hq' : q < 1) (hz : ∀ j ∈ E, 0 < z j)
    (h : both X Y (I ∪ E)) (he : e ∈ E)
    (hd : good (E.erase e) I X Y q z) (hs : Slope E I X Y q z e)
    (hδ : 0 < δ) (hr : δ ≤ 1-relative E I X Y q z)
    {A : Ed V} (hA : A ⊆ E) (hne : e ∉ A)
    (hu : μ E z q I (both X Y) ≤ cap E * atom I q z (both X Y) A) :
    threshold E q δ ≤ z e := by
  have hc := cell_le I (both X Y) (subset_erase.mpr ⟨hA,hne⟩)
    hq (fun _ h => hz _ (mem_of_mem_erase h))
  have ht := mass_pos hq hz h
  rw [shut_eq ht he] at hc
  have hl : 1 ≤ cap E * (1-rate E I q z (both X Y) e) := by
    apply le_of_mul_le_mul_right _ ht
    rw [one_mul,mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left hc (cap_pos E).le)
  have hh := absence_bound hq hq' hz h he hd hs hr
  unfold threshold
  apply (div_le_iff₀ (cap_pos E)).mpr
  have h₁ := mul_le_mul_of_nonneg_left hl (mul_pos hq hδ).le
  have h₂ := mul_le_mul_of_nonneg_left hh (cap_pos E).le
  linarith only [h₁,h₂]

lemma top_lower {P : Event V} {A : Ed V} (hA : A ⊆ E) (ha : P (I ∪ A)) (h : P (I ∪ E))
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ j ∈ E, 0 < z j)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hf : ∀ e ∈ E \ A, b ≤ z e) :
    b^E.card * atom I q z P A ≤ atom I q z P E := by
  have hp := pow_le_pow_of_le_one hb.le hb' (card_le_card (sdiff_subset (s := E) (t := A)))
  have hzA := prod_pos (s := A) (f := z) fun e he => hz e (hA he)
  have hp' : b^(E \ A).card ≤ ∏ e ∈ E \ A, z e := by
    simpa only [prod_const] using prod_le_prod (fun _ _ => hb.le) hf
  have hqA := pow_le_pow_of_le_one hq.le hq'.le
    (count_anti (union_subset_union (Subset.refl I) hA))
  rw [atom,atom,if_pos ha,if_pos h]
  calc
    _ = (q ^ CC (I ∪ A)) * ((b^E.card) * ∏ e ∈ A, z e) := by ring
    _ ≤ q ^ CC (I ∪ E) * ((∏ e ∈ E \ A, z e) * ∏ e ∈ A, z e) :=
      mul_le_mul hqA (mul_le_mul_of_nonneg_right (hp.trans hp') hzA.le)
        (mul_pos (pow_pos hb _) hzA).le (pow_nonneg hq.le _)
    _ = _ := by rw [prod_sdiff hA]

lemma top_erase {P : Event V} (hq : 0 < q) (hq' : q < 1) (hz : ∀ j ∈ E, 0 < z j)
    (h : P (I ∪ E)) (he : e ∈ E) (hf : P (I ∪ E.erase e)) :
    q * atom I q z P E ≤ z e * μ E z q I P := by
  have hl := cell_le I P (erase_subset e E) hq hz
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (hz e he).le)
  rw [atom,atom,if_pos h,if_pos hf]
  have hc : CC (I ∪ E.erase e) ≤ CC (I ∪ E) + 1 := by
    induction e using Sym2.ind with
    | _ u v =>
      have hh := count_insert (I ∪ E.erase s(u,v)) u v
      rw [← union_insert,insert_erase he] at hh
      split at hh <;> omega
  have hpow := pow_le_pow_of_le_one hq.le hq'.le hc
  rw [pow_succ] at hpow
  have hp := prod_pos (s := E.erase e) (f := z) (fun i hi => hz i (mem_of_mem_erase hi))
  conv_lhs => rw [← mul_prod_erase E z he]
  linarith only [mul_le_mul_of_nonneg_right hpow (mul_pos (hz e he) hp).le]

theorem activity_floor (hq : 0 < q) (hq' : q < 1) (hz : ∀ j ∈ E, 0 < z j)
    (h : both X Y (I ∪ E)) (hdel : ∀ e ∈ E, good (E.erase e) I X Y q z)
    (hs : ∀ e ∈ E, Slope E I X Y q z e) (hδ : 0 < δ) (hr : δ ≤ 1-relative E I X Y q z)
    (he : e ∈ E) (hf : both X Y (I ∪ E.erase e)) :
    floorWeight E q δ ≤ z e := by
  obtain ⟨A,hA,ha,hu⟩ := heavy_cell hq hz h
  have hth := threshold_pos E hq hδ
  have hone : threshold E q δ ≤ 1 := by
    have hl := relative_pos hq hz h
    rw [threshold,div_le_one (cap_pos E)]
    exact (mul_le_of_le_one_left hδ.le hq'.le).trans
      ((show δ ≤ 1 by linarith only [hl,hr]).trans (cap_ge E))
  have hp := top_lower hA ha h hq hq' hz hth hone
    (fun i hi => outside_heavy hq hq' hz h (mem_sdiff.mp hi).1
      (hdel i (mem_sdiff.mp hi).1) (hs i (mem_sdiff.mp hi).1) hδ hr hA (mem_sdiff.mp hi).2 hu)
  have hte := top_erase hq hq' hz h he hf
  rw [floorWeight,div_le_iff₀ (cap_pos E)]
  apply le_of_mul_le_mul_right _ (mass_pos hq hz h)
  have h₁ := mul_le_mul_of_nonneg_left hu (mul_pos hq (pow_pos hth E.card)).le
  have h₂ := mul_le_mul_of_nonneg_left hp (mul_pos (cap_pos E) hq).le
  have h₃ := mul_le_mul_of_nonneg_left hte (cap_pos E).le
  linarith only [h₁,h₂,h₃]

end RC.Relative
