import MirrorQuartic
import Mathlib.Algebra.Order.Archimedean.Basic

/-! A failed quartic produces a finite counterexample with a prescribed link activity. -/
noncomputable section
open Finset Real
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation

namespace RC.Mirror
universe u
def rate (q t : ℝ) := 1 + √(1-(1-q)*strength t)

lemma rate_gt {q t : ℝ} (hq : 0 < q) (hq' : q < 1) (ht : 0 < t) : 1 < rate q t :=
  lt_add_of_pos_right 1 (Real.sqrt_pos_of_pos
    (Law.multiplier_pos hq hq' (str_lt ht).le))

lemma Law.excess_le {u : Law} {s : ℝ} (hr : u.regular) (hs : s ≤ 1) (hc : 0 ≤ u.cov) :
    u.excess s ≤ u.J*u.Z := by
  obtain ⟨_,hj,hl,hlp,hpz,_⟩ := hr
  calc
    _ ≤ s*u.J*u.L := sub_le_self _ hc
    _ ≤ u.J*u.L := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hj hs) hl
    _ ≤ _ := mul_le_mul_of_nonneg_left (hlp.trans hpz) hj

namespace Panel
variable (p : Panel.{u}) {q t : ℝ} (hq : 0 < q) (ht : 0 < t)
def tower (p : Panel.{u}) {q t : ℝ} (hq : 0 < q) (ht : 0 < t) : ℕ → Panel.{u}
  | 0 => p
  | k+1 => (p.tower hq ht k).copy hq ht

lemma tower_order (k : ℕ) : (p.tower hq ht k).n = p.n * 2^k := by
  induction k with
  | zero => simp [tower]
  | succ k ih => rw [tower,copy_size,ih,pow_succ,← mul_assoc,mul_two]

lemma tower_uses {K : Finset ℝ} (hk : q*t ∈ K) (h : p.Uses K) (k : ℕ) :
    (p.tower hq ht k).Uses K := by
  induction k with
  | zero => exact h
  | succ k ih => rw [tower]; exact copy_uses _ hq ht hk ih

include hq in
lemma valid : (p.read q).regular := Law.regular_of_graph p.G q p.z p.a p.b p.c p.d hq p.pos

lemma tower_symmetric (k : ℕ) :
    ((p.tower hq ht (k+1)).read q).P = ((p.tower hq ht (k+1)).read q).S := by
  rw [tower,copy_read]
  exact Law.balanced _ _ _

lemma tower_excess (hq' : q < 1) {δ : ℝ} (hd : 0 < δ)
    (hb : let w := (p.copy hq ht).read q
          δ*(w.J*w.Z) < w.excess (strength t)) (k : ℕ) :
    let w := (p.tower hq ht (k+1)).read q
    rate q t ^ k * δ * (w.J*w.Z) < w.excess (strength t) := by
  induction k with
  | zero => simp only [tower,pow_zero,one_mul]; exact hb
  | succ k ih =>
    have hd' := mul_pos (pow_pos (zero_lt_one.trans (rate_gt hq hq' ht)) k) hd
    have h := Law.amplify ((p.tower hq ht (k+1)).valid hq) (p.tower_symmetric hq ht k)
      hq hq' ht hd' ih
    dsimp only
    rw [tower,copy_read,pow_succ',mul_assoc (rate q t) _ δ]
    exact h

theorem negative_after (hq' : q < 1) {δ : ℝ} (hd : 0 < δ)
    (hb : let w := (p.copy hq ht).read q
          δ*(w.J*w.Z) < w.excess (strength t))
    {k : ℕ} (hk : 1 ≤ rate q t ^ k * δ) :
    ¬(p.tower hq ht (k+1)).Good q := by
  intro hg
  have h := p.tower_excess hq ht hq' hd hb k
  let w := p.tower hq ht (k+1)
  have hle := Law.excess_le (w.valid hq) (str_lt ht).le ((w.good_iff q).mp hg)
  exact h.not_ge (hle.trans (le_mul_of_one_le_left (w.nn hq) hk))

/-- Explicit positive starting margin, also when the crossing mass vanishes. -/
def margin (u : Law) (s : ℝ) := u.excess s / (1 + u.J*u.Z)

theorem initial_gap (hbad : (p.read q).quartic q (strength t) < 0) :
    let w := (p.copy hq ht).read q
    let δ := margin w (strength t)
    0 < δ ∧ δ*(w.J*w.Z) < w.excess (strength t) := by
  let w := (p.copy hq ht).read q
  have hn : 0 ≤ w.J*w.Z := (p.copy hq ht).nn hq
  have hp : 0 < w.excess (strength t) := by
    unfold w
    rw [copy_read,Law.double_excess _ _ ht]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) hbad
  have hden : 0 < 1+w.J*w.Z := by linarith
  have he : margin w (strength t) * (1+w.J*w.Z) = w.excess (strength t) :=
    div_mul_cancel₀ _ hden.ne'
  have hδ : 0 < margin w (strength t) := div_pos hp hden
  refine ⟨hδ,?_⟩
  change margin w (strength t) * (w.J*w.Z) < w.excess (strength t)
  linarith only [he,hδ]

theorem quartic_counterexample (hq' : q < 1)
    (hbad : (p.read q).quartic q (strength t) < 0) :
    ∃ k : ℕ, ¬ (p.tower hq ht (k+1)).Good q := by
  let δ := margin ((p.copy hq ht).read q) (strength t)
  obtain ⟨hd,hb⟩ := p.initial_gap hq ht hbad
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/δ) (rate_gt hq hq' ht)
  exact ⟨k,p.negative_after hq ht hq' hd hb ((div_lt_iff₀ hd).mp hk).le⟩

end Panel

theorem palette_iff {q t : ℝ} (hq : 0 < q) (hq' : q < 1) (ht : 0 < t)
    (K : Finset ℝ) (hk : q*t ∈ K) :
    (∀ p : Panel.{u}, p.Uses K → p.Good q) ↔
    (∀ p : Panel.{u}, p.Uses K → 0 ≤ (p.read q).quartic q (strength t)) := by
  constructor
  · intro h p hp
    by_contra! hbad
    obtain ⟨k,hk'⟩ := p.quartic_counterexample hq ht hq' hbad
    exact hk' (h _ (p.tower_uses hq ht hk hp _))
  · intro h p hp
    exact (p.good_iff q).mpr (Law.cov_of_quartic (p.valid hq) hq hq' (str_pos ht).le
      (str_lt ht).le (h p hp))

theorem fixed_iff {t : ℝ} (ht : 0 < t) :
    Target.{u} ↔ ∀ (q : ℝ), 0 < q → q < 1 →
      ∀ p : Panel.{u}, 0 ≤ (p.read q).quartic q (strength t) := by
  constructor
  · intro H q hq hq' p
    by_contra! hbad
    obtain ⟨k,hk⟩ := p.quartic_counterexample hq ht hq' hbad
    let w := p.tower hq ht (k+1)
    exact hk (H w.V w.G q w.z hq hq' w.pos w.a w.b w.c w.d w.ab w.ac w.ad w.bc w.bd w.cd)
  · intro H V _ G q z hq hq' hz a b c d hab hac had hbc hbd hcd
    let p : Panel.{u} := ⟨V,G,z,a,b,c,d,hz,hab,hac,had,hbc,hbd,hcd⟩
    exact (p.good_iff q).mpr (Law.cov_of_quartic (p.valid hq) hq hq' (str_pos ht).le
      (str_lt ht).le (H q hq hq' p))

end RC.Mirror
