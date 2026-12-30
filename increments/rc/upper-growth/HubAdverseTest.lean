import HubAdverseGraph
import HubAdversePair

/-!
An upper bound alone suffices for the original lower bound. The
constant may depend on q and a finite palette. The upper bound can
instead grow subexponentially, and only equal-marginal panels need
be tested. Every statement uses the same q on both sides.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Adverse
open RC.Mirror (Panel Law)
universe u

def Exact (q : ℝ) : Prop := ∀ p : Panel.{u}, p.Good q

def UpperCap (q : ℝ) : Prop :=
  ∀ K : Finset ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ p : Panel.{u}, p.Uses K → Equal p q → (p.read q).cov ≤ C * pivot p q

def UpperGrowth (q : ℝ) : Prop :=
  ∀ K : Finset ℝ, ∀ r : ℝ, 1 < r → ∃ N : ℕ,
    ∀ p : Panel.{u}, p.Uses K → Equal p q → N ≤ p.n →
      -flow p q ≤ r^p.n * pivot p q

variable {q : ℝ} (hq : 0 < q) (hq' : q < 1)

include hq hq' in
theorem mirror_failure (p : Panel.{u})
    (hn : 2*pivot p q < (1-q)*(p.read q).cov) :
    ¬ (pair p p hq).Good q := by
  have hm : 0 ≤ pivot p q := p.nn hq
  have ht : pivot p q < -flow p q := by
    unfold flow Law.transfer
    unfold pivot at hn ⊢
    linarith only [hn]
  have hh := pow_lt_pow_left₀ ht hm (by decide : 2 ≠ 0)
  have hf : pivot (pair p p hq) q < flow (pair p p hq) q := by
    rw [pair_flow]
    linarith only [pair_pivot p p hq hq',hh]
  rw [Panel.good_iff]
  intro hg
  exact hf.not_ge (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hq'.le) hg))

include hq hq' in
theorem necessary (he : Exact.{u} q) (p : Panel.{u}) :
    (1-q)*(p.read q).cov ≤ 2*pivot p q :=
  le_of_not_gt fun hn => mirror_failure hq hq' p hn (he _)

include hq hq' in
theorem cap_of_exact (he : Exact.{u} q) : UpperCap.{u} q := by
  have hh := sub_pos.mpr hq'
  refine fun _ => ⟨2/(1-q),by positivity,fun p _ _ => ?_⟩
  apply le_of_mul_le_mul_left _ hh
  rw [← mul_assoc,mul_div_cancel₀ _ hh.ne']
  exact necessary hq hq' he p

include hq' in
theorem growth_of_cap (hc : UpperCap.{u} q) (hpos : 0 < q) : UpperGrowth.{u} q := by
  intro K r hr
  obtain ⟨C,_,hu⟩ := hc K
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ((1-q)*C) hr
  refine ⟨N,fun p hp he hn => ?_⟩
  have h := mul_le_mul_of_nonneg_left (hu p hp he) (sub_nonneg.mpr hq'.le)
  have hm : 0 ≤ pivot p q := p.nn hpos
  have hk := mul_le_mul_of_nonneg_right (hN.le.trans (pow_le_pow_right₀ hr.le hn)) hm
  unfold flow Law.transfer
  unfold pivot at *
  linarith only [h,hm,hk]

include hq hq' in
/-- A negative instance forces exponentially large upper-bound
violations, with both marginal masses exactly equal. The finite
palette and the exponent are chosen before the order threshold. -/
theorem exponential_upper (p : Panel.{u}) (hb : ¬ p.Good q) :
    ∃ K : Finset ℝ, ∃ s : ℝ, 1 < s ∧ ∀ N : ℕ, ∃ w : Panel.{u},
      w.Uses K ∧ Equal w q ∧ N ≤ w.n ∧ s^w.n * pivot w q < -flow w q := by
  obtain ⟨u,_,hu⟩ := from_bad p hq hq' hb
  obtain ⟨v,he,hv⟩ := balance_negative u hq hq' hu
  obtain ⟨L,hl,r,hr,hh⟩ := p.witnesses hq' hb hq (one_pos : (0:ℝ)<1)
  rw [mul_one] at hl
  obtain ⟨s,hs,hsr⟩ := exists_between hr
  have hneg : flow v q < 0 := hv
  obtain ⟨M,hm⟩ := absorb hs hsr (neg_pos.mpr hneg) v.n (pivot v q)
  let K := L ∪ v.G.edgeFinset.image v.z
  have ht : q ∈ K := mem_union_left _ hl
  have hvK : v.Uses K := fun i hi =>
    mem_union_right _ (mem_image_of_mem v.z (SimpleGraph.mem_edgeFinset.mpr hi))
  refine ⟨K,s,hs,fun N => ?_⟩
  obtain ⟨w,hw,hn,hw'⟩ := hh (max N M)
  let a := w.copy hq (one_pos : (0:ℝ)<1)
  have ha : a.Uses K := fun i hi => mem_union_left _
    (w.copy_uses hq one_pos (by simpa using hl) hw i hi)
  have hn' : max N M ≤ a.n := by
    rw [show a.n = w.n+w.n from w.copy_size hq one_pos]
    omega
  refine ⟨flank a v hq,flank_uses a v hq ht ha hvK,flank_equal a v hq he,?_,?_⟩
  · rw [flank_size]
    omega
  exact propagate a v hq hq' (zero_lt_one.trans hs) (zero_lt_one.trans hr)
    hneg hw' (hm a.n (le_trans (le_max_right _ _) hn'))

include hq hq' in
theorem growth_iff : Exact.{u} q ↔ UpperGrowth.{u} q := by
  refine ⟨fun h => growth_of_cap hq' (cap_of_exact hq hq' h) hq,fun h p => ?_⟩
  by_contra hn
  obtain ⟨K,s,hs,hh⟩ := exponential_upper hq hq' p hn
  obtain ⟨N,hN⟩ := h K s hs
  obtain ⟨w,hw,he,hle,ht⟩ := hh N
  exact ht.not_ge (hN w hw he hle)

include hq hq' in
theorem fixed_iff : Exact.{u} q ↔ UpperCap.{u} q :=
  ⟨cap_of_exact hq hq',fun hc => (growth_iff hq hq').mpr (growth_of_cap hq' hc hq)⟩

theorem original_iff :
    Target.{u} ↔ ∀ q : ℝ, 0 < q → q < 1 → UpperCap.{u} q := by
  constructor
  · intro hall q hq hq'
    exact (fixed_iff hq hq').mp (fun p => hall p.V p.G q p.z hq hq' p.pos p.a p.b p.c p.d
      p.ab p.ac p.ad p.bc p.bd p.cd)
  intro h W _ G q z hq hq' hz a b c d ab ac ad bc bd cd
  exact (fixed_iff hq hq').mpr (h q hq hq') ⟨W,G,z,a,b,c,d,hz,ab,ac,ad,bc,bd,cd⟩

end RC.Adverse
