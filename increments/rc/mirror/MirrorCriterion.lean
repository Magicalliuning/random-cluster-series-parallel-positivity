import MirrorTower

/-! Single-panel criterion. Varying the link strength across stages up to
the prescribed cap gives precisely the same test as using the cap at every stage. -/
noncomputable section
open Real
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Mirror
universe u
variable {q s t : ℝ} {w : Law}

lemma Law.opp_nn (hw : w.regular) (hq : 0 < q) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    0 ≤ w.S^2 + s*(2*w.J*w.L - (1-q)*w.L^2) := by
  obtain ⟨_,hj,hl,_,_,hls,_⟩ := hw
  have ha := pow_le_pow_left₀ hl hls 2
  have hb := mul_le_of_le_one_left (sq_nonneg w.L) hs'
  have hc : 0 ≤ s*q*w.L^2 := by positivity
  have hd : 0 ≤ s*(2*w.J*w.L) := by positivity
  linarith only [ha,hb,hc,hd]

lemma Law.keep_excess (hw : w.regular) (hq : 0 < q) (ht : 0 < t)
    (hs : strength t ≤ s) (hs' : s ≤ 1)
    (h : 0 ≤ w.quartic q s) : (w.double q t).excess s ≤ 0 := by
  have hst := (str_pos ht).le.trans hs
  have hl := Law.opp_nn hw hq hst hs'
  have hx : 0 ≤ (1+t)^2*s - t^2 := by
    have hy := mul_le_mul_of_nonneg_left hs (sq_nonneg (1+t))
    rw [str_eq ht] at hy
    exact sub_nonneg.mpr hy
  have H : 0 ≤ (1+t)^2*t^2*w.quartic q s +
      ((1+t)^2*s-t^2)*t^2*w.J^2*(w.S^2+s*(2*w.J*w.L-(1-q)*w.L^2)) :=
    add_nonneg (mul_nonneg (by positivity) h) (mul_nonneg (by positivity) hl)
  apply neg_nonneg.mp
  apply H.trans
  apply le_of_eq
  simp only [excess,quartic,cov,double]
  ring

lemma Law.keep_quartic (hw : w.regular) (hd : (w.double q t).regular)
    (hq : 0 < q) (ht : 0 < t) (hs : strength t ≤ s) (hs' : s ≤ 1)
    (h : 0 ≤ w.quartic q s) : 0 ≤ (w.double q t).quartic q s := by
  rw [quartic_balanced (balanced _ _ _)]
  apply mul_nonneg (neg_nonneg.mpr (keep_excess hw hq ht hs hs' h))
  let v := w.double q t
  change 0 ≤ v.factor q s
  have hD : 0 ≤ v.transfer q := by unfold v; rw [transfer_double]; positivity
  have hst := (str_pos ht).le.trans hs
  obtain ⟨_,hj,hl,hlp,hpz,_,_⟩ := hd
  have ha := mul_le_of_le_one_left hl hs'
  have hb := mul_le_of_le_one_left (mul_nonneg hst hl) (show 1-q ≤ 1 by linarith)
  have hc := mul_le_mul_of_nonneg_left (hb.trans (ha.trans (hlp.trans hpz))) hj
  have he : 0 ≤ 2*s*v.J^2 := by positivity
  change v.J*((1-q)*(s*v.L)) ≤ v.J*v.Z at hc
  unfold transfer at hD
  unfold factor
  linarith only [hD,hc,he]

lemma strength_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : strength x ≤ strength y := by
  have hy := hx.trans_le hxy
  have h : x/(1+x) ≤ y/(1+y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  unfold strength
  rw [← div_pow, ← div_pow]
  exact pow_le_pow_left₀ (by positivity) h 2

namespace Panel

/-- A finite sequence of mirrors. Link activities are q times the successive
positive real entries. -/
def chain (p : Panel.{u}) (hq : 0 < q) : List {x : ℝ // 0 < x} → Panel.{u}
  | [] => p
  | r::rs => (p.copy hq r.property).chain hq rs

variable (p : Panel.{u}) (hq : 0 < q) (hq' : q < 1) (ht : 0 < t)

lemma chain_step (u : {x : ℝ // 0 < x}) (l : List {x : ℝ // 0 < x}) :
    p.chain hq (l ++ [u]) = (p.chain hq l).copy hq u.property := by
  induction l generalizing p with
  | nil => rfl
  | cons r l ih => rw [List.cons_append,chain,chain,ih]

lemma chain_constant (k : ℕ) :
    p.chain hq (List.replicate k (⟨t,ht⟩ : {x : ℝ // 0 < x})) = p.tower hq ht k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', chain_step, tower, ih]

include hq' in
lemma chain_good (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : 0 ≤ (p.read q).quartic q s)
    (l : List {x : ℝ // 0 < x}) (hl : ∀ x ∈ l, strength x.val ≤ s) :
    (p.chain hq l).Good q := by
  induction l generalizing p with
  | nil => exact (p.good_iff q).mpr (Law.cov_of_quartic (p.valid hq) hq hq' hs hs' h)
  | cons r l ih =>
    rw [chain]
    apply ih _ _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hd := (p.copy hq r.property).valid hq
    rw [copy_read] at hd ⊢
    exact Law.keep_quartic (p.valid hq) hd hq r.property
      (hl _ (List.mem_cons_self ..)) hs' h

include hq' in
theorem tower_iff : (∀ k, (p.tower hq ht k).Good q) ↔
    0 ≤ (p.read q).quartic q (strength t) := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨k,hk⟩ := p.quartic_counterexample hq ht hq' hn
    exact hk (h _)
  · intro h k
    rw [← chain_constant]
    refine p.chain_good hq hq' (str_pos ht).le (str_lt ht).le h _ ?_
    intro x hx
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
    exact le_rfl

include hq' ht in
theorem bounded_iff : (∀ l : List {x : ℝ // 0 < x}, (∀ x ∈ l, x.val ≤ t) →
    (p.chain hq l).Good q) ↔ 0 ≤ (p.read q).quartic q (strength t) := by
  constructor
  · intro h
    apply (p.tower_iff hq hq' ht).mp
    intro k
    rw [← chain_constant]
    apply h
    intro x hx
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
    exact le_rfl
  · intro h l hl
    exact p.chain_good hq hq' (str_pos ht).le (str_lt ht).le h l
      (fun x hx => strength_mono x.property (hl x hx))

include hq' in
theorem all_links_iff :
    (∀ l : List {x : ℝ // 0 < x}, (p.chain hq l).Good q) ↔
    0 ≤ (p.read q).quartic q 1 := by
  constructor
  · intro h
    let w := p.read q
    let F (x : ℝ) := (1+x)^4*w.quartic q (1/(1+x)^2)
    let P (x : ℝ) := (1+x)^4*(2*w.J*w.Z*w.cov-(1-q)*w.cov^2) -
      w.J^2*((1+x)^2*(w.P^2+w.S^2)+(2*w.J*w.L-(1-q)*w.L^2))
    have hc : Continuous P := by unfold P; fun_prop
    have hs : Set.Ioi (0:ℝ) ⊆ {x | 0 ≤ P x} := by
      intro x hx
      have hx' : 0 < x := hx
      have hu := (p.bounded_iff hq hq' (inv_pos.mpr hx')).mp (fun l _ => h l)
      have he : strength x⁻¹ = 1/(1+x)^2 := by unfold strength; field_simp; ring
      rw [he] at hu
      have he' : P x = F x := by
        unfold P F Law.quartic
        field_simp
      change 0 ≤ P x
      rw [he']
      exact mul_nonneg (by positivity) hu
    have hzero : 0 ≤ P 0 := closure_minimal hs (isClosed_le continuous_const hc)
      (show (0:ℝ) ∈ closure (Set.Ioi (0:ℝ)) by simp)
    simpa [P,w,Law.quartic] using hzero
  · intro h l
    exact p.chain_good hq hq' zero_le_one le_rfl h l (fun x _ => (str_lt x.property).le)
end Panel

theorem unbounded_iff :
    Target.{u} ↔ ∀ (q : ℝ), 0 < q → q < 1 → ∀ p : Panel.{u}, 0 ≤ (p.read q).quartic q 1 := by
  constructor
  · intro H q hq hq' p
    apply (p.all_links_iff hq hq').mp
    intro l
    let w := p.chain hq l
    exact H w.V w.G q w.z hq hq' w.pos w.a w.b w.c w.d w.ab w.ac w.ad w.bc w.bd w.cd
  · intro H V _ G q z hq hq' hz a b c d ab ac ad bc bd cd
    let p : Panel.{u} := ⟨V,G,z,a,b,c,d,hz,ab,ac,ad,bc,bd,cd⟩
    exact (p.good_iff q).mpr (Law.cov_of_quartic (p.valid hq) hq hq' zero_le_one le_rfl (H q hq hq' p))

end RC.Mirror
