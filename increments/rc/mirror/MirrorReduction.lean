import MirrorLaw
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Algebra.Ring.Real

/-!
Mirror amplification with two finite links. The two-interface transfer
method builds on the two-port observation in LTS #2245902 and the
earlier two-vertex composition notes of @Magicalliuning.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Mirror
universe u

/-- A marked finite graph, with no restriction on the vertex type or edge weights off the graph. -/
structure Panel where
  V : Type u
  [finite : Fintype V]
  G : SimpleGraph V
  z : Sym2 V → ℝ
  a : V
  b : V
  c : V
  d : V
  pos : ∀ e ∈ G.edgeSet, 0 < z e
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

attribute [instance] Panel.finite
namespace Panel
variable (p : Panel.{u})
def n := Fintype.card p.V
def read (q : ℝ) := law p.G p.z q p.a p.b p.c p.d
def Good (q : ℝ) := CorrelationInequality p.G q p.z p.a p.b p.c p.d
def Uses (K : Finset ℝ) := ∀ e ∈ p.G.edgeSet, p.z e ∈ K

lemma good_iff (q : ℝ) : p.Good q ↔ 0 ≤ (p.read q).cov :=
  cov_iff _ _ _ _ _ _ _

lemma nn {q : ℝ} (hq : 0 < q) : 0 ≤ (p.read q).J * (p.read q).Z := by
  have h := law_nonneg p.G p.z q p.a p.b p.c p.d p.pos hq
  exact mul_nonneg h.2 h.1

def copy {q t : ℝ} (hq : 0 < q) (ht : 0 < t) : Panel.{u} where
  V := p.V ⊕ p.V
  G := twin p.G p.c p.d
  z := activities p.G p.z q t
  a := .inl p.a
  b := .inl p.b
  c := .inr p.a
  d := .inr p.b
  pos := z_pos _ _ _ _ _ _ p.pos hq ht
  ab := by simp [p.ab]
  ac := by simp
  ad := by simp
  bc := by simp
  bd := by simp
  cd := by simp [p.ab]

variable {q t : ℝ} (hq : 0 < q) (ht : 0 < t)
lemma copy_size : (p.copy hq ht).n = p.n+p.n := Fintype.card_sum

lemma copy_read : (p.copy hq ht).read q = (p.read q).double q t :=
  mirror_law p.G p.z q p.a p.b p.c p.d t p.cd

lemma copy_uses {K : Finset ℝ} (hk : q*t ∈ K) (h : p.Uses K) : (p.copy hq ht).Uses K := by
  change ∀ e ∈ (twin p.G p.c p.d).edgeSet, activities p.G p.z q t e ∈ K
  intro e _
  by_cases he : e ∈ halves p.G.edgeFinset p.G.edgeFinset
  · rcases mem_union.mp he with hl|hr
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp hl
      rw [z_left _ _ _ _ _ hi]; exact h i (SimpleGraph.mem_edgeFinset.mp hi)
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp hr
      rw [z_right _ _ _ _ _ hi]; exact h i (SimpleGraph.mem_edgeFinset.mp hi)
  · rwa [activities,if_neg he]

def Beats (q r : ℝ) : Prop :=
  r^p.n * ((p.read q).J * (p.read q).Z) < (p.read q).transfer q

lemma beats_iff (hq1 : q < 1) : p.Beats q 1 ↔ ¬p.Good q := by
  rw [Beats, good_iff, Law.transfer,one_pow,one_mul, not_le]
  constructor
  · intro h
    by_contra! hc
    exact h.not_ge (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hq1.le) hc))
  · intro h
    exact lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (sub_pos.mpr hq1) h))

lemma growth {u : Law} {r : ℝ} (hq1 : q < 1) (ht' : 0 < t)
    (h : 0 ≤ r * (u.J * u.Z)) (hb : r * (u.J * u.Z) < u.transfer q) :
    r^2 * ((u.double q t).J * (u.double q t).Z) < (u.double q t).transfer q := by
  rw [transfer_double]
  have hlt : (r * (u.J*u.Z))^2 < (u.transfer q)^2 :=
    pow_lt_pow_left₀ hb h (by decide)
  calc
    _ ≤ (1+t)^2 * t^2 * (r*(u.J*u.Z))^2 := by
      simp only [Law.double]
      have hh : 0 ≤ r^2 * t^4 * u.J^2 * (1-q) * u.S^2 :=
        mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hq1.le)) (sq_nonneg _)
      linarith only [hh]
    _ < _ := mul_lt_mul_of_pos_left hlt (by positivity)

lemma copy_beats (hq1 : q < 1) {r : ℝ} (hr : 0 < r) (h : p.Beats q r) :
    (p.copy hq ht).Beats q r := by
  rw [Beats,copy_size,copy_read, pow_add,← sq]
  exact growth hq1 ht (mul_nonneg (pow_nonneg hr.le _) (p.nn hq)) h

lemma exponential (hq1 : q < 1) (h : ¬p.Good q) : ∃ r : ℝ, 1 < r ∧ p.Beats q r := by
  have he := (p.beats_iff hq1).mpr h
  by_contra! hn
  let S := {r : ℝ | (p.read q).transfer q ≤ r^p.n * ((p.read q).J * (p.read q).Z)}
  have hs : IsClosed S := isClosed_le continuous_const ((continuous_id.pow _).mul continuous_const)
  have hm : Set.Ioi (1:ℝ) ⊆ S := fun r hr => le_of_not_gt (hn r hr)
  have hf := closure_minimal hm hs (show (1:ℝ) ∈ closure (Set.Ioi (1:ℝ)) by simp)
  exact he.not_ge hf

/-- For any positive link scale, a violating panel makes arbitrarily large
mirrors, drawing their activities from a single fixed finite set. -/
theorem witnesses (hq1 : q < 1) (h : ¬p.Good q) (hpos : 0 < q) (ht' : 0 < t) :
    ∃ K : Finset ℝ, q*t ∈ K ∧ ∃ r : ℝ, 1 < r ∧ ∀ N : ℕ,
      ∃ w : Panel.{u}, w.Uses K ∧ N ≤ w.n ∧ (w.copy hpos ht').Beats q r := by
  let K := insert (q*t) (p.G.edgeFinset.image p.z)
  have hk : q*t ∈ K := mem_insert_self _ _
  have hp : p.Uses K := fun e he =>
    mem_insert_of_mem (mem_image_of_mem p.z (SimpleGraph.mem_edgeFinset.mpr he))
  obtain ⟨r,hr,hb⟩ := p.exponential hq1 h
  have hr0 := zero_lt_one.trans hr
  have aux (N : ℕ) : ∃ w : Panel.{u}, w.Uses K ∧ N ≤ w.n ∧ w.Beats q r := by
    induction N with
    | zero => exact ⟨p,hp,Nat.zero_le _,hb⟩
    | succ N ih =>
      obtain ⟨w,hw,hn,hh⟩ := ih
      have hn' : 0 < w.n := Fintype.card_pos_iff.mpr ⟨w.a⟩
      refine ⟨w.copy hpos ht',w.copy_uses hpos ht' hk hw,?_,w.copy_beats hpos ht' hq1 hr0 hh⟩
      rw [copy_size]; omega
  refine ⟨K,hk,r,hr,?_⟩
  intro N
  obtain ⟨w,hw,hn,hh⟩ := aux N
  exact ⟨w,hw,hn,w.copy_beats hpos ht' hq1 hr0 hh⟩
end Panel

/-- Only test sufficiently large mirrors. Each q may choose a link
scale. No requirement of a uniform size cutoff across palettes or r. -/
def MirrorTest : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 → ∃ t : ℝ, 0 < t ∧
  ∀ K : Finset ℝ, q*t ∈ K → ∀ r : ℝ, 1 < r → ∃ N : ℕ,
    ∀ p : Panel.{u}, p.Uses K → N ≤ p.n →
      ((p.read q).double q t).transfer q ≤
        r^(p.n+p.n) * (((p.read q).double q t).J * ((p.read q).double q t).Z)

theorem mirror_iff : Target.{u} ↔ MirrorTest.{u} := by
  constructor
  · intro goal q hq hq'
    refine ⟨1,one_pos,fun K _ r hr => ⟨0,?_⟩⟩
    intro p _ _
    let w := p.copy hq (one_pos : (0:ℝ)<1)
    have h : w.Good q := goal w.V w.G q w.z hq hq' w.pos w.a w.b w.c w.d w.ab w.ac w.ad w.bc w.bd w.cd
    have hl : (w.read q).transfer q ≤ r^w.n * ((w.read q).J * (w.read q).Z) := by
      apply le_trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hq'.le) ((w.good_iff q).mp h)))
      exact le_mul_of_one_le_left (w.nn hq) (one_le_pow₀ hr.le)
    unfold w at hl
    rwa [Panel.copy_size,Panel.copy_read] at hl
  · intro H V _ G q z hq hq' hz a b c d hab hac had hbc hbd hcd
    let p : Panel.{u} := ⟨V,G,z,a,b,c,d,hz,hab,hac,had,hbc,hbd,hcd⟩
    change p.Good q
    by_contra h
    obtain ⟨t,ht,Ht⟩ := H q hq hq'
    obtain ⟨K,hk,r,hr,hall⟩ := p.witnesses hq' h hq ht
    obtain ⟨N,hN⟩ := Ht K hk r hr
    obtain ⟨w,hw,hn,hb⟩ := hall N
    have hl := hN w hw hn
    rw [Panel.Beats,Panel.copy_size,Panel.copy_read] at hb
    exact hb.not_ge hl

end RC.Mirror
