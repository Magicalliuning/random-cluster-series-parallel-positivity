import HubOrderedBound

/-!
The number of ordered-witness obstructions grows only additively
relative to the pivotal mass under a concatenation. A fixed genuine
negative panel therefore gives a violation even after paying any
fixed multiple of the exceptional masses.
-/
noncomputable section
open Finset
open scoped Classical
namespace RC.Ordered
open RC.Mirror (Panel)
open RC.Adverse (pair pair_flow pair_pivot pair_uses flank flank_equal flank_flow flank_uses
  pivot flow Equal from_bad balance_negative)
universe u
variable {q : ℝ} (hq : 0 < q) (hq' : q < 1)

include hq hq' in
theorem initial (p : Panel.{u}) (hn : ¬p.Good q) :
    ∃ K : Finset ℝ, q ∈ K ∧ ∃ w : Panel.{u}, w.Uses K ∧ 2*pivot w q < flow w q := by
  obtain ⟨K,hk,r,hr,ha⟩ := p.witnesses hq' hn hq (one_pos : (0:ℝ)<1)
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt 2 hr
  obtain ⟨z,hz,hs,hb⟩ := ha N
  let w := z.copy hq (one_pos : (0:ℝ)<1)
  have hn' : N ≤ w.n := by
    rw [show w.n = z.n+z.n from z.copy_size hq one_pos]
    omega
  refine ⟨K,by simpa using hk,w,z.copy_uses hq one_pos hk hz,?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (hN.le.trans (pow_le_pow_right₀ hr.le hn')) (w.nn hq)) hb

include hq hq' in
theorem large_squared (p : Panel.{u}) (hn : ¬p.Good q) :
    ∃ K : Finset ℝ, q ∈ K ∧ ∀ C : ℝ, ∃ (w : Panel.{u}) (s : Order w.V),
      w.Uses K ∧ C*(pivot w q * bill w s q) < (flow w q)^2 := by
  obtain ⟨K,hk,z,hz,hb⟩ := initial hq hq' p hn
  let s₀ := anyOrder z.V
  have hp : 0 ≤ pivot z q := z.nn hq
  have hH := mul_nonneg hp (bill_nn z s₀ hq)
  have hA : 0 < flow z q := lt_of_le_of_lt (by positivity : 0 ≤ 2*pivot z q) hb
  let k := (flow z q)^2 / (1 + pivot z q * bill z s₀ q)
  have hk0 : 0 < k := div_pos (pow_pos hA _) (add_pos_of_pos_of_nonneg one_pos hH)
  have hk1 : k*(pivot z q * bill z s₀ q) < (flow z q)^2 := by
    have h₁ : k*(1+pivot z q * bill z s₀ q) = (flow z q)^2 :=
      div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg one_pos hH).ne'
    linarith only [h₁,hk0]
  have aux (n : ℕ) : ∃ (w : Panel.{u}) (s : Order w.V), w.Uses K ∧
      2*pivot w q < flow w q ∧ 2^n*k*(pivot w q * bill w s q) < (flow w q)^2 := by
    induction n with
    | zero => exact ⟨z,s₀,hz,hb,by simpa only [pow_zero,one_mul] using hk1⟩
    | succ n ih =>
      obtain ⟨w,s,hw,hd,hx⟩ := ih
      have hm : 0 ≤ pivot w q := w.nn hq
      have ha := lt_of_le_of_lt (by positivity : 0 ≤ 2*pivot w q) hd
      refine ⟨pair w w hq,lay s s,pair_uses w w hq hk hw hw,?_⟩
      rw [pow_succ',mul_assoc (2:ℝ) (2^n) k]
      exact square_growth ((pair w w hq).nn hq) (bill_nn (pair w w hq) (lay s s) hq) ha (by positivity)
        hd hm (bill_nn w s hq) hx (pair_flow w w hq)
        (pair_pivot w w hq hq') (mirror_bill w s hq hq')
  refine ⟨K,hk,fun C => ?_⟩
  obtain ⟨n,hc⟩ := pow_unbounded_of_one_lt (C/k) (show (1:ℝ)<2 by norm_num)
  obtain ⟨w,s,hw,_,hs⟩ := aux n
  refine ⟨w,s,hw,lt_of_le_of_lt ?_ hs⟩
  exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ hk0).mp hc).le
    (mul_nonneg (w.nn hq) (bill_nn w s hq))

include hq hq' in
theorem ordered_excess (p : Panel.{u}) (hn : ¬p.Good q) :
    ∃ K : Finset ℝ, ∀ C : ℝ, 0 < C → ∃ (w : Panel.{u}) (s : Order w.V),
      w.Uses K ∧ Equal w q ∧ C*bill w s q < (w.read q).cov := by
  obtain ⟨u,_,hu⟩ := from_bad p hq hq' hn
  obtain ⟨v,he,hv⟩ := balance_negative u hq hq' hu
  obtain ⟨L,hl,ha⟩ := large_squared hq hq' p hn
  let t := anyOrder v.V
  let K := L ∪ v.G.edgeFinset.image v.z
  have ht : q ∈ K := mem_union_left _ hl
  have hvK : v.Uses K := fun i hi =>
    mem_union_right _ (mem_image_of_mem v.z (SimpleGraph.mem_edgeFinset.mpr hi))
  have hnv : 0 < -flow v q := neg_pos.mpr hv
  refine ⟨K,fun C hc => ?_⟩
  obtain ⟨w,s,hw,hs⟩ := ha (3*C*bill v t q/(-flow v q))
  have hwK : w.Uses K := fun i hi => mem_union_left _ (hw i hi)
  refine ⟨flank w v hq,lay (lay s t) s,flank_uses w v hq ht hwK hvK,
    flank_equal w v hq he,?_⟩
  have hh := mul_lt_mul_of_pos_right hs hnv
  rw [mul_right_comm (_ / _) _ (-flow v q),div_mul_cancel₀ _ hnv.ne'] at hh
  have hl' := mul_le_mul_of_nonneg_left (flank_bill w v s t hq hq') hc.le
  have hj : C*bill (flank w v hq) (lay (lay s t) s) q < -flow (flank w v hq) q := by
    rw [flank_flow]
    linarith only [hh,hl']
  have hx : 0 ≤ pivot (flank w v hq) q := (flank w v hq).nn hq
  have hb := mul_nonneg hc.le (bill_nn (flank w v hq) (lay (lay s t) s) hq)
  unfold flow RC.Mirror.Law.transfer at hj
  unfold pivot at hx
  have hi : C*bill (flank w v hq) (lay (lay s t) s) q <
      (1-q)*((flank w v hq).read q).cov := by linarith only [hj,hx]
  have hpos := pos_of_mul_pos_right (hb.trans_lt hi) (sub_nonneg.mpr hq'.le)
  exact hi.trans_le (mul_le_of_le_one_left hpos.le (by linarith only [hq]))

end RC.Ordered
