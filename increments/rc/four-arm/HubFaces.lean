import HubMix

/-!
Consequences for lower arm supports and repeated variables. The
preconditions are the same comparisons as in the central coefficient.
-/
noncomputable section
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

structure Eligible (q : ℝ) (z : ℕ → ℝ) : Prop where
  low : 0 < q
  high : q < 1
  nn : ∀ i, 0 ≤ z i
  sep : 0 < z 14
  test : ∀ p ∈ perms, Admissible q (permute p z)

def id4 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
def sw23 : List ℕ := [0,2,1,3,4,5,8,11,6,9,12,7,10,13,14]
def swPairs : List ℕ := [0,5,9,3,13,1,6,7,8,2,11,10,12,4,14]

lemma perm_comp (p r : List ℕ) (h : p ∈ perms) (k : r ∈ perms) :
    ∃ s ∈ perms, ∀ i, turn p (turn r i) = turn s i := by
  have h₀ : ∀ p ∈ perms, ∀ r ∈ perms, ∃ s ∈ perms, r.length = 15 ∧ s.length = 15 ∧
      ∀ i ∈ List.range 16, turn p (turn r i) = turn s i := by decide +kernel
  obtain ⟨s,hs,hr,hs',hh⟩ := h₀ p h r k
  refine ⟨s,hs,fun i => ?_⟩
  by_cases hi : i < 16
  · exact hh i (List.mem_range.mpr hi)
  specialize hh 15 (List.mem_range.mpr (by omega))
  have ev (x : List ℕ) (hx : x.length = 15) : turn x i = turn x 15 := by
    unfold turn
    rw [List.getElem?_eq_none (by omega : x.length ≤ i),List.getElem?_eq_none hx.le]
  rwa [ev r hr,ev s hs']

variable {q : ℝ} {z : ℕ → ℝ}

theorem Eligible.rename (H : Eligible q z) (p : List ℕ) (hp : p ∈ perms) :
    Eligible q (permute p z) := by
  refine ⟨H.low,H.high,fun _ => H.nn _,?_,?_⟩
  · have he : ∀ r ∈ perms, turn r 14 = 14 := by decide +kernel
    rw [permute,he p hp]
    exact H.sep
  intro r hr
  obtain ⟨s,hs,h⟩ := perm_comp _ _ hp hr
  have he : permute r (permute p z) = permute s z :=
    funext fun i => congrArg z (h i)
  rw [he]
  exact H.test s hs

lemma Eligible.base (H : Eligible q z) : Admissible q z := by
  have h := H.test id4 (by decide +kernel)
  simpa [Admissible,permute,id4,turn,w00,x03,x13,x23,x0,y0] using h

lemma old_legal (H : Eligible q z) : 0 ≤ (w00 q z).cov := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := H.base
  exact h

open Law

lemma cross_facts (H : Eligible q z) :
    0 ≤ dx (w00 q z) (w05 q z) ∧ 0 ≤ dy (w00 q z) (w05 q z) ∧
    0 ≤ dx (w00 q z) (w09 q z) ∧
    0 ≤ dx (w05 q z) (w13 q z) ∧ 0 ≤ dx (w09 q z) (w13 q z) ∧
    0 ≤ (w05 q z).fstLower ∧ 0 ≤ (w09 q z).fstLower := by
  obtain ⟨ht,hb,_,_,_,hg,_⟩ := H.base
  obtain ⟨ht',hb',_,_,_,hg',_⟩ := H.test sw23 (by decide +kernel)
  obtain ⟨_,_,_,_,_,hy,_⟩ := H.test swPairs (by decide +kernel)
  refine ⟨hg.trans_eq ?_,hy.trans_eq ?_,hg'.trans_eq ?_,ht'.trans_eq ?_,ht.trans_eq ?_,
    hb'.trans_eq ?_,hb.trans_eq ?_⟩
  all_goals
    simp [dx,dy,Law.X,Law.Y,Law.Z,Law.fstLower,Law.cov,Law.upper,x03,x0,
      w00,w05,w09,w13,permute,sw23,swPairs,turn] <;> ring

lemma y_difference (q : ℝ) (z : ℕ → ℝ) :
    dy (w05 q z) (w09 q z) =
      (z 1 + z 6 + z 7 - (z 2 + z 8 + z 11)) * (w13 q z).Z := by
  simp only [dy,Law.Y,Law.Z,w05,w09,w13]
  ring

lemma lower_to_cov (w : Law) (hn : 0 ≤ w.W + w.U) (hj : 0 ≤ w.J)
    (h : 0 ≤ w.fstLower) : 0 ≤ w.cov := by
  exact le_trans (mul_nonneg hn hj) (sub_nonneg.mp h)

structure Faces (q : ℝ) (z : ℕ → ℝ) : Prop where
  ca : 0 ≤ (w00 q z).cov
  cg : 0 ≤ (w05 q z).cov
  ag : 0 ≤ phi (w00 q z) (w05 q z)
  atp : 0 ≤ phi (w00 q z) (w13 q z)
  gt : 0 ≤ phi (w05 q z) (w13 q z)
  mixed : 0 ≤ phi (w05 q z) (w09 q z) + phi (w00 q z) (w13 q z)

set_option maxHeartbeats 1400000 in
theorem faces (H : Eligible q z) : Faces q z := by
  obtain ⟨hag,hay,hah,hgt,hht,fg,fh⟩ := cross_facts H
  have hz := H.nn
  have hq := H.low
  have hd := H.sep
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  have h4 := hz 4
  have h5 := hz 5
  have h6 := hz 6
  have h7 := hz 7
  have h8 := hz 8
  have h9 := hz 9
  have h10 := hz 10
  have h11 := hz 11
  have h12 := hz 12
  have h13 := hz 13
  have ca := old_legal H
  have cg : 0 ≤ (w05 q z).cov := lower_to_cov _ (by simp only [w05]; positivity)
    (by simp only [w05]; positivity) fg
  have ch : 0 ≤ (w09 q z).cov := lower_to_cov _ (by simp only [w09]; positivity)
    (by simp only [w09]; positivity) fh
  have ct : (w13 q z).cov = 0 := by simp [Law.cov,w13]
  have pa : 0 < (w00 q z).Z := by simp only [Law.Z,w00]; positivity
  have pg : 0 < (w05 q z).Z := by simp only [Law.Z,w05]; positivity
  have ph : 0 < (w09 q z).Z := by simp only [Law.Z,w09]; positivity
  have pt : 0 < (w13 q z).Z := by simp only [Law.Z,w13]; positivity
  have yt : (w13 q z).Y = (w13 q z).Z := by simp [Law.Z,Law.Y,w13]
  have heat (w : Law) (h : 0 ≤ w.D + w.U) : 0 ≤ dy w (w13 q z) := by
    rw [dy,yt]
    exact le_trans (mul_nonneg h pt.le) (le_of_eq (by unfold Law.Z Law.Y; ring))
  refine ⟨ca,cg,aligned pa pg ca cg hag hay,
    aligned pa pt ca ct.symm.le (trans_dx pa pg pt hag hgt)
      (heat _ (by simp only [w00];positivity)),
    aligned pg pt cg ct.symm.le hgt (heat _ (by simp only [w05];positivity)),
    mixed pa pg ph pt ca cg ch ct hag hah hgt hht yt _ ?_ ?_ (y_difference q z)⟩
  all_goals simp only [Law.Z,Law.Y,w00];linarith

end RC.Hub
