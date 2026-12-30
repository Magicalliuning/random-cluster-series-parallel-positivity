import HubMargin
import HubTripleGraph

/-!
Quantitative propagation for one omitted mark. The old law can have
negative covariance. No hypothesis on the sign of a disjoint wiring
response is made.
-/
noncomputable section
open Finset
open scoped Classical
namespace RC.Hub.Triple
open Law

def Raw (q : ℝ) (z : ℕ → ℝ) : Prop :=
  0 ≤ (x03 q z).upper q ∧ 0 ≤ (x03 q z).fstLower ∧ 0 ≤ (x0 q z).upper q

variable {V : Type*} [Fintype V]

lemma raw_graph (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E, 0 ≤ z e) :
    Raw q (masses E z q a) := by
  have h := adjacent_profile E z q hq hq' hz a
  have h₁ := h [(0,3)] 0 1 2
  have h₂ := h [] 0 1 2
  rw [row_x03] at h₁
  rw [row_x0] at h₂
  exact ⟨h₁.1,h₁.2.1,h₂.1⟩

structure IncidentData (q : ℝ) (z : ℕ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ z i
  sep : 0 < z 14
  da : 0 ≤ dx (w00 q z) (w05 q z)
  ea : 0 ≤ dx (w00 q z) (w09 q z)
  db : 0 ≤ dy (w00 q z) (w05 q z)
  eb : 0 ≤ dy (w00 q z) (w09 q z)
  dt : 0 ≤ dx (w05 q z) (w13 q z)
  et : 0 ≤ dx (w09 q z) (w13 q z)
  df : 0 ≤ (w05 q z).fstLower
  ef : 0 ≤ (w09 q z).fstLower

set_option maxHeartbeats 1600000 in
lemma raw_to_data (q : ℝ) (z : ℕ → ℝ) (hn : ∀ i, 0 ≤ z i) (hs : 0 < z 14)
    (h : Raw q z) (h' : Raw q (permute sw23 z)) (k : Raw q (permute swPairs z))
    (k' : Raw q (permute swPairs (permute sw23 z))) :
    IncidentData q z := by
  refine ⟨hn,hs,h.2.2.trans_eq ?_,h'.2.2.trans_eq ?_,k.2.2.trans_eq ?_,
    k'.2.2.trans_eq ?_,h'.1.trans_eq ?_,h.1.trans_eq ?_,h'.2.1.trans_eq ?_,h.2.1.trans_eq ?_⟩
  all_goals
    simp [dx,dy,Law.X,Law.Y,Law.Z,Law.fstLower,Law.cov,Law.upper,x03,x0,
      w00,w05,w09,w13,permute,sw23,swPairs,turn] <;> ring

theorem data_graph (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E, 0 ≤ z e) :
    IncidentData q (masses E z q a) := by
  obtain ⟨g,_,hg⟩ := masses_rotate E z q a sw23 (by decide +kernel)
  obtain ⟨v,_,hv⟩ := masses_rotate E z q a swPairs (by decide +kernel)
  obtain ⟨w,_,hw⟩ := masses_rotate E z q (a ∘ g) swPairs (by decide +kernel)
  refine raw_to_data _ _ (masses_nn E z q hq hz a) (sep_positive E z q hq hz a ha)
    (raw_graph _ _ _ _ hq hq' hz) ?_ ?_ ?_
  · rw [hg];exact raw_graph _ _ _ _ hq hq' hz
  · rw [hv];exact raw_graph _ _ _ _ hq hq' hz
  · rw [hg,hw];exact raw_graph _ _ _ _ hq hq' hz

set_option maxHeartbeats 1300000 in
theorem margin_form {q r n x y k t : ℝ} {z : ℕ → ℝ}
    (hq : 0 < q) (hq' : q < 1) (H : IncidentData q z)
    (h : Boundary n x y k t) (ha : r*(w00 q z).Z ≤ (w00 q z).cov)
    (hj : (1-q)*r ≤ (w00 q z).J) :
    let L := combine n x y k t (w00 q z) (w05 q z) (w09 q z) (w12 q z) (w13 q z)
    n*r*L.Z ≤ L.cov := by
  have h0 := H.nn 0
  have h1 := H.nn 1
  have h2 := H.nn 2
  have h3 := H.nn 3
  have h4 := H.nn 4
  have h5 := H.nn 5
  have h6 := H.nn 6
  have h7 := H.nn 7
  have h8 := H.nn 8
  have h9 := H.nn 9
  have h10 := H.nn 10
  have h11 := H.nn 11
  have h12 := H.nn 12
  have h13 := H.nn 13
  have h14 := H.sep
  obtain ⟨hK,hT,hT'⟩ := wiring q z
  have cb : 0 ≤ (w05 q z).cov := lower_to_cov _ (by simp only [w05];positivity)
    (by simp only [w05];positivity) H.df
  have cc : 0 ≤ (w09 q z).cov := lower_to_cov _ (by simp only [w09];positivity)
    (by simp only [w09];positivity) H.ef
  refine margin_abstract h hq hq' hK hT hT' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hj cb cc
    H.da H.ea H.db H.eb H.dt H.et _ ?_ ?_ (y_difference q z)
  · simp only [Law.Z,w00];positivity
  · simp only [Law.Z,w05];positivity
  · simp only [Law.Z,w09];positivity
  · simp only [Law.Z,w13];positivity
  · simp only [miss,w00];positivity
  · simp only [miss,w05];positivity
  · simp only [miss,w09];positivity
  all_goals simp only [miss,w00];linarith

lemma actual (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) :
    baseLaw E z q a = w00 q (masses E z q a) := by
  rw [← row_w00,← profile_law]
  simp only [List.length_nil,pow_zero,pins,Law.scale,baseLaw,one_mul]

lemma scale_total (s : ℝ) (L : Law) : (L.scale s).Z = s*L.Z := by
  simp only [Law.scale,Law.Z]
  ring

/-- Transfer a lower bound r for C/Z, capped only by (1-q)r ≤ J.
In particular every nonpositive lower bound is eligible for transfer. -/
theorem margin_graph (E F : Ed V) (z : Sym2 V → ℝ) (q r : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hd : Disjoint E F) (hm : MeetsAtMarks E F a)
    (h1 : ∀ x, s(a 1,x) ∉ F) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ E ∪ F, 0 ≤ z e)
    (hc : r*(baseLaw E z q a).Z ≤ (baseLaw E z q a).cov)
    (hj : (1-q)*r ≤ (baseLaw E z q a).J) :
    masses F z q a 14 * r * (baseLaw (E ∪ F) z q a).Z ≤
      q ^ Nat.card V * (baseLaw (E ∪ F) z q a).cov := by
  have he := data_graph E z q a ha hq hq' (fun e hi => hz e (mem_union_left _ hi))
  have hs := sparse_network F z q a ha h1
  have hb := boundary_network F z q a ha h1 hq hq' (fun e hi => hz e (mem_union_right _ hi))
  rw [actual] at hc hj ⊢
  have hh := margin_form hq hq' he hb hc hj
  have ht := graph_law E F z q a ha hd hm
  rw [sparse_law q _ hs] at ht
  dsimp only at hh
  rw [← ht,Law.scale_cov,scale_total] at hh
  apply le_of_mul_le_mul_left _ (pow_pos hq (Nat.card V))
  linarith only [hh]

end RC.Hub.Triple
