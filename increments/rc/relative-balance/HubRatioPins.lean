import HubRatioBox

/-!
Taking and un-taking a forced edge using finite activities. The ability
to return from a negative conditioned comparison to a genuine graph
does not require a theorem about coincident query endpoints.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming connectivityEvent → CE
namespace RC.Relative
open RC.Hub RC.Hub.Base

lemma leading {a b c : ℝ} (h : ∀ t : ℝ, 0 < t → 0 ≤ a + t*b + t^2*c) :
    0 ≤ c := by
  by_contra! hn
  let t := (|a| + |b|)/(-c) + 1
  have hp : 0 < -c := neg_pos.mpr hn
  have ht : 1 ≤ t := le_add_of_nonneg_left (by positivity)
  have ht' := zero_lt_one.trans_le ht
  have he : t*(-c) = |a|+|b|-c := by
    unfold t
    rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul,sub_eq_add_neg]
  have h1 := mul_le_mul_of_nonneg_right ht (abs_nonneg a)
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self b) ht'.le
  have h3 := congrArg (fun s => t*s) he
  linarith only [h1,h2,h3,h t ht',le_abs_self a,mul_neg_of_pos_of_neg ht' hn]

variable {V : Type*} [Fintype V] {E I : Ed V} {q : ℝ} {z : Sym2 V → ℝ}
  {X Y : Event V} {e : Sym2 V}

def Legal (E I : Ed V) (X Y : Event V) (q : ℝ) : Prop :=
  ∀ z : Sym2 V → ℝ, (∀ e ∈ E, 0 < z e) → good E I X Y q z

theorem force_edge (he : e ∉ E) (h : Legal (insert e E) I X Y q) :
    Legal E (insert e I) X Y q := by
  intro z hz
  let F := fun P => μ E z q I P
  let H := fun P => μ E z q (insert e I) P
  let A := both X Y
  let B : Event V := allEvent
  let a := F A*F B-F X*F Y
  let b := F A*H B+H A*F B-F X*H Y-H X*F Y
  let c := H A*H B-H X*H Y
  change H X * H Y ≤ H A * H B
  apply sub_nonneg.mp
  refine leading (a := a) (b := b) (c := c) ?_
  intro t ht
  let w := fun f => if f = e then t else z f
  have hw : ∀ i ∈ insert e E, 0 < w i := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simpa [w] using ht
    have hne : i ≠ e := fun h' => he (h' ▸ hi)
    simpa only [w,if_neg hne] using hz _ hi
  have heq (P : Event V) : μ (insert e E) w q I P = F P + t*H P := by
    have hsame : ∀ i ∈ E, w i = z i := fun i hi => if_neg (fun ha : i = e => he (ha ▸ hi))
    rw [mass_insert E w q I P he,mass_same I q P hsame,mass_same (insert e I) q P hsame,
      show w e = t from if_pos rfl]
  have hh : μ (insert e E) w q I X * μ (insert e E) w q I Y ≤
      μ (insert e E) w q I A * μ (insert e E) w q I B := h w hw
  rw [heq,heq,heq,heq] at hh
  unfold a b c
  linarith only [hh]

theorem force_pins (hd : Disjoint E I) (h : Legal (E ∪ I) ∅ X Y q) :
    Legal E I X Y q := by
  induction I using Finset.induction_on generalizing E with
  | empty => simpa using h
  | @insert e I he ih =>
    obtain ⟨hne,hdi⟩ := disjoint_insert_right.mp hd
    apply force_edge hne
    apply ih (disjoint_insert_left.mpr ⟨he,hdi⟩)
    rwa [insert_union,← union_insert]

theorem sign_bridge (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ) (a b c d : V) :
    CorrelationInequality G q z a b c d ↔
      good G.edgeFinset ∅ (CE a b) (CE c d) q z := by
  have hm (P : Event V) : μ G.edgeFinset z q ∅ P = partitionSum G q z P := by
    simp only [μ,empty_union,partitionSum,sum_filter,ite_mul,zero_mul,
      OMA.S_random_cluster_connectivity_positive_correlation.weight]
  rw [good,hm,hm,hm,hm]
  exact Iff.rfl

/-- A negative pinned instance always gives an ordinary negative instance
at the same q on the real edge set E ∪ I. -/
theorem return_pins (G : SimpleGraph V) (a b c d : V) (hd : Disjoint E I)
    (hs : E ∪ I ⊆ G.edgeFinset)
    (hz : ∀ j ∈ E, 0 < z j) (h : ¬ good E I (CE a b) (CE c d) q z) :
    ∃ (H : SimpleGraph V) (w : Sym2 V → ℝ),
      H.edgeFinset = E ∪ I ∧ H ≤ G ∧ (∀ j ∈ H.edgeSet, 0 < w j) ∧
      ¬ CorrelationInequality H q w a b c d := by
  have hn : ¬ Legal (E ∪ I) ∅ (CE a b) (CE c d) q :=
    fun hh => h (force_pins hd hh z hz)
  unfold Legal at hn
  push Not at hn
  obtain ⟨w,hw,hbad⟩ := hn
  let H := G.deleteEdges ↑(G.edgeFinset \ (E ∪ I))
  have heq (J : SimpleGraph V) (hj : J = H) : J.edgeFinset = E ∪ I := by
    ext f
    rw [SimpleGraph.mem_edgeFinset,hj]
    change f ∈ (G.deleteEdges ↑(G.edgeFinset \ (E ∪ I))).edgeSet ↔ _
    simp only [SimpleGraph.edgeSet_deleteEdges,Set.mem_sdiff,mem_coe,
      mem_sdiff,SimpleGraph.mem_edgeFinset]
    have hsub : f ∈ E ∪ I → f ∈ G.edgeSet := fun hh => SimpleGraph.mem_edgeFinset.mp (hs hh)
    tauto
  have hw' (J : SimpleGraph V) (hj : J = H) : ∀ e ∈ J.edgeSet, 0 < w e := by
    intro e he
    exact hw e (heq J hj ▸ SimpleGraph.mem_edgeFinset.mpr he)
  refine ⟨H,w,heq H rfl,SimpleGraph.deleteEdges_le _,hw' H rfl,?_⟩
  rw [sign_bridge,heq H rfl]
  exact hbad

end RC.Relative
