import HubRatioField

/-!
The only upper event that needs to be checked after losing an edge
is the conjunction. For connection events, if that conjunction becomes
impossible, the edge was a bridge. Conditioning it open then suffices.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
namespace RC.Relative
open RC.Hub RC.Hub.Base
variable {V : Type*} [Fintype V] {E I : Ed V} {q : ℝ} {z : Sym2 V → ℝ} {X Y : Event V}

omit [Fintype V] in
lemma conn_up (a b : V) : Up (CE a b) :=
  fun _ _ h hh => inc_conn h hh

omit [Fintype V] in
lemma Up.both_up (h : Up X) (k : Up Y) : Up (both X Y) :=
  fun _ _ i a => ⟨h i a.1,k i a.2⟩

lemma top_event (hq : 0 < q) (hz : ∀ e ∈ E, 0 < z e)
    (hx : Up X) (hy : Up Y) (h : ¬ good E I X Y q z) : both X Y (I ∪ E) := by
  have ht := mul_nonneg (mass_nn I (both X Y) hq hz) (mass_nn I allEvent hq hz)
  unfold good at h
  constructor
  · by_contra hn
    rw [mass_zero hx hn,zero_mul] at h
    exact h ht
  · by_contra hn
    rw [mass_zero hy hn,mul_zero] at h
    exact h ht

lemma bridge_cell {u v : V} (hu : ¬ CE u v (I ∪ E))
    {A : Ed V} (hA : A ⊆ E) (q : ℝ) :
    q ^ CC (I ∪ A) = q * q ^ CC (insert s(u,v) I ∪ A) := by
  have hn : ¬ CE u v (I ∪ A) := mt (inc_conn (union_subset_union (Subset.refl I) hA)) hu
  have hc := count_insert (I ∪ A) u v
  rw [if_neg hn] at hc
  rw [insert_union,← hc,pow_succ,mul_comm]

lemma bridge_all {u v : V} (hu : ¬ CE u v (I ∪ E)) (q : ℝ) (z : Sym2 V → ℝ) :
    μ E z q I allEvent = q * μ E z q (insert s(u,v) I) allEvent := by
  unfold μ
  rw [mul_sum]
  refine sum_congr rfl fun A hA => ?_
  rw [if_pos (show allEvent (I ∪ A) from trivial),
    if_pos (show allEvent (insert s(u,v) I ∪ A) from trivial),
    bridge_cell hu (mem_powerset.mp hA),mul_assoc]

lemma bridge_event {u v : V} (hu : ¬ CE u v (I ∪ E)) (hq : 0 < q)
    (hz : ∀ e ∈ E, 0 < z e) (hx : Up X) :
    μ E z q I X ≤ q * μ E z q (insert s(u,v) I) X := by
  unfold μ
  rw [mul_sum]
  refine sum_le_sum fun A hA => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i hi => (hz _ (mem_powerset.mp hA hi)).le)
  by_cases h : X (I ∪ A)
  · rw [if_pos h,if_pos (hx (union_subset_union (subset_insert _ _) (Subset.refl _)) h)]
    exact (bridge_cell hu (mem_powerset.mp hA) q).le
  rw [if_neg h]
  exact mul_nonneg hq.le (by split <;> positivity)

lemma bridge_one {u v : V} (hu : ¬ CE u v (I ∪ E)) (he : s(u,v) ∉ E)
    (hq : 0 < q) (hz : ∀ e ∈ insert s(u,v) E, 0 < z e) (hx : Up X) (hy : Up Y)
    (hn : ¬ X (I ∪ E)) (hf : good E (insert s(u,v) I) X Y q z) :
    good (insert s(u,v) E) I X Y q z := by
  have hzE : ∀ e ∈ E, 0 < z e := fun e h => hz e (mem_insert_of_mem h)
  have hz0 := hz _ (mem_insert_self _ _)
  have hyy := bridge_event hu hq hzE hy
  have hxx := mass_nn (insert s(u,v) I) X hq hzE
  have hn' : ¬ both X Y (I ∪ E) := fun h => hn h.1
  unfold good at hf ⊢
  rw [mass_insert E z q I X he,mass_insert E z q I Y he,
    mass_insert E z q I (both X Y) he,mass_insert E z q I allEvent he,
    mass_zero hx hn,mass_zero (hx.both_up hy) hn',bridge_all hu,zero_add,zero_add]
  have hh := mul_le_mul_of_nonneg_left hyy (mul_nonneg hz0.le hxx)
  have hl := mul_le_mul_of_nonneg_left hf (mul_nonneg hz0.le (add_pos hq hz0).le)
  linarith only [hh,hl]

lemma exchange_good (E I : Ed V) (X Y : Event V) (q : ℝ) (z : Sym2 V → ℝ) :
    good E I X Y q z ↔ good E I Y X q z := by
  have he : both X Y = both Y X := funext (fun A => propext and_comm)
  rw [good,good,he,mul_comm (μ E z q I X)]

omit [Fintype V] in
lemma redundant_conn {K : Ed V} {u v : V} (he : CE u v K)
    {a b : V} (h : CE a b (insert s(u,v) K)) : CE a b K := by
  rw [conn_add_edge] at h
  rcases h with h|⟨h1,h2⟩|⟨h1,h2⟩
  · exact h
  · exact h1.trans (he.trans h2.symm)
  · exact h1.trans (he.symm.trans h2.symm)

lemma nonessential {a b c d : V} (hq : 0 < q) (hz : ∀ e ∈ E, 0 < z e)
    (hb : ¬ good E I (CE a b) (CE c d) q z)
    {e : Sym2 V} (he : e ∈ E)
    (hf : good (E.erase e) (insert e I) (CE a b) (CE c d) q z) :
    both (CE a b) (CE c d) (I ∪ E.erase e) := by
  have ht := top_event hq hz (conn_up a b) (conn_up c d) hb
  induction e using Sym2.ind with
  | _ u v =>
    let L := E.erase s(u,v)
    have hEq : insert s(u,v) L = E := insert_erase he
    have hne : s(u,v) ∉ L := notMem_erase _ _
    have hz' : ∀ f ∈ insert s(u,v) L, 0 < z f := by rwa [hEq]
    by_cases hc : CE u v (I ∪ L)
    · rw [← hEq,union_insert] at ht
      exact ⟨redundant_conn hc ht.1,redundant_conn hc ht.2⟩
    constructor
    · by_contra hn
      apply hb
      have hr := bridge_one hc hne hq hz' (conn_up a b) (conn_up c d) hn hf
      rwa [hEq] at hr
    · by_contra hn
      apply hb
      rw [exchange_good]
      have hr := bridge_one hc hne hq hz' (conn_up c d) (conn_up a b) hn
        ((exchange_good _ _ _ _ _ _).mp hf)
      rwa [hEq] at hr

end RC.Relative
