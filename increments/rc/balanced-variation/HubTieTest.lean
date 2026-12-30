import HubTieMirror

/-!
A common cluster parameter, equal connection masses and two simultaneous
differential tests. Only directions preserving the equality of mirror
activities are used. An arbitrarily large crossing allowance is permitted.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Symmetric
open RC.Hub RC.Hub.Single RC.Hub.Joint
open RC.Mirror RC.Box
universe u
variable {V : Type*} [Fintype V]

def Candidate (H : SimpleGraph V) (a : Quad V) (q s : ℝ)
    (p : Index (V ⊕ V) → ℝ) : Prop :=
  let G := twin H (a 2) (a 3)
  let b := twinMarks a
  Ready H.edgeFinset a ∧ Ready G.edgeFinset b ∧ OnePart G.edgeFinset b ∧
    InitialDip G b ∧ admissible H a q s p ∧ (eval H a q p).P = (eval H a q p).S

lemma selects (p : Panel.{u}) {q t s : ℝ} (hq : 0 < q) (hq' : q < 1)
    (ht : 0 < t) (hs : 0 ≤ s) (hr : BaseCase p)
    (hn : allowance ((p.copy hq ht).read q) s < 0) :
    ∃ x, Candidate p.G (marks p) q s x ∧ allowance (eval p.G (marks p) q x) s < 0 := by
  let H := p.G
  let a := marks p
  let G := twin H (a 2) (a 3)
  let b := twinMarks a
  have hc := copy_restricted p hq ht hr
  obtain ⟨x,hx,hneg⟩ := symmetric_minimum H a q s (RC.Mirror.activities H p.z q t)
    hq hq' (p.copy hq ht).pos (tied_start H p.z q t a) hn
  have hi := hx.1
  have hz : ∀ e ∈ G.edgeSet, 0 < RC.Box.activities x e := fun _ _ => activities_pos hi _
  have he := RC.Mirror.law_nonneg G (RC.Box.activities x) q (b 0) (b 1) (b 2) (b 3) hz hq
  have hj : 0 ≤ (eval H a q x).J * (eval H a q x).Z := mul_nonneg he.2 he.1
  have hb : ¬ CorrelationInequality G q (RC.Box.activities x) (b 0) (b 1) (b 2) (b 3) := by
    intro h
    exact hneg.not_ge (add_nonneg ((RC.Mirror.cov_iff _ _ _ _ _ _ _).mp h) (mul_nonneg hs hj))
  have hd := dip_of_failure G q (RC.Box.activities x) b hq hq' hz hb
  exact ⟨x,⟨hr,hc.1,hc.2.1,hd,hx,balanced_at H a q x hq (marks_inj p) hi hx.2.2.1⟩,hneg⟩

def budget (q r : ℝ) (n : ℕ) : ℝ := (r^n-1)/(1-q)

lemma budget_nonneg {q r : ℝ} (hq : q < 1) (hr : 1 < r) (n : ℕ) :
    0 ≤ budget q r n :=
  div_nonneg (sub_nonneg.mpr (one_le_pow₀ hr.le)) (sub_nonneg.mpr hq.le)

lemma loss_of_beats (p : Panel.{u}) {q r : ℝ} (hq : q < 1) (h : p.Beats q r) :
    allowance (p.read q) (budget q r p.n) < 0 := by
  rw [transfer_penalty _ hq,budget,mul_div_cancel₀ _ (sub_pos.mpr hq).ne',add_comm,sub_add_cancel]
  exact h

lemma beats_many (p : Panel.{u}) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hb : ¬ p.Good q) :
    ∃ r : ℝ, 1 < r ∧ ∀ N : ℕ, ∃ w : Panel.{u}, N ≤ w.n ∧ BaseCase w ∧ w.Beats q r := by
  let K := insert (q*1) (p.G.edgeFinset.image p.z)
  have hp : p.Uses K := fun e he =>
    mem_insert_of_mem (mem_image_of_mem p.z (SimpleGraph.mem_edgeFinset.mpr he))
  obtain ⟨r,hr,hw⟩ := balanced_growth p hq hq' (one_pos : (0:ℝ)<1) hb hp (mem_insert_self _ _)
  refine ⟨r,hr,fun N => ?_⟩
  obtain ⟨w,_,hn,hc,hh⟩ := hw N
  exact ⟨w,hn,hc.1,hh⟩

/-- For one fixed q, even a constant chosen after q can be overwhelmed. -/
theorem fixed_counterexamples (p : Panel.{u}) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hb : ¬ p.Good q) (s : ℝ) (hs : 0 ≤ s) (N : ℕ) :
    ∃ (V : Type u) (_ : Fintype V) (H : SimpleGraph V) (a : Quad V) (x : Index (V ⊕ V) → ℝ),
      N ≤ Fintype.card V ∧ Candidate H a q s x ∧ allowance (eval H a q x) s < 0 := by
  obtain ⟨r,hr,hw⟩ := beats_many p hq hq' hb
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1+(1-q)*s) hr
  obtain ⟨w,hl,hrd,hh⟩ := hw (N+n)
  let y := w.copy hq (one_pos : (0:ℝ)<1)
  have hy : y.Beats q r := w.copy_beats hq _ hq' (zero_lt_one.trans hr) hh
  have hlen : n ≤ y.n := by rw [show y.n = w.n + w.n from w.copy_size hq _]; omega
  have hn' : allowance (y.read q) s < 0 := by
    rw [transfer_penalty _ hq']
    exact (mul_le_mul_of_nonneg_right (hn.le.trans (pow_le_pow_right₀ hr.le hlen))
      (y.nn hq)).trans_lt hy
  obtain ⟨x,hx,hbad⟩ := selects w hq hq' (one_pos : (0:ℝ)<1) hs hrd hn'
  exact ⟨w.V,w.finite,w.G,marks w,x,(Nat.le_add_right _ _).trans hl,hx,hbad⟩

/-- The exponential version keeps one common growth rate for every
order cutoff and uses that same rate in the variational test. -/
theorem growing_counterexamples (p : Panel.{u}) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hb : ¬ p.Good q) :
    ∃ r : ℝ, 1 < r ∧ ∀ N : ℕ,
      ∃ (V : Type u) (_ : Fintype V) (H : SimpleGraph V) (a : Quad V) (x : Index (V ⊕ V) → ℝ),
        let s := budget q r (Fintype.card V + Fintype.card V)
        N ≤ Fintype.card V ∧ Candidate H a q s x ∧ allowance (eval H a q x) s < 0 := by
  obtain ⟨r,hr,hw⟩ := beats_many p hq hq' hb
  refine ⟨r,hr,fun N => ?_⟩
  obtain ⟨w,hl,hrd,hh⟩ := hw N
  have hh' := w.copy_beats hq (one_pos : (0:ℝ)<1) hq' (zero_lt_one.trans hr) hh
  have hn := loss_of_beats _ hq' hh'
  rw [Panel.copy_size] at hn
  obtain ⟨x,hx,hbad⟩ := selects w hq hq' (one_pos : (0:ℝ)<1)
    (budget_nonneg hq' hr _) hrd hn
  exact ⟨w.V,w.finite,w.G,marks w,x,hl,hx,hbad⟩

def At (q s : ℝ) (N : ℕ) : Prop :=
  ∀ (V : Type*) [Fintype V] (H : SimpleGraph V) (a : Quad V) x,
    N ≤ Fintype.card V → Candidate H a q s x → 0 ≤ allowance (eval H a q x) s

def Growth (q r : ℝ) (N : ℕ) : Prop :=
  ∀ (V : Type*) [Fintype V] (H : SimpleGraph V) (a : Quad V) x,
    let s := budget q r (Fintype.card V + Fintype.card V)
    N ≤ Fintype.card V → Candidate H a q s x → 0 ≤ allowance (eval H a q x) s

def Sign (q : ℝ) : Prop :=
  ∀ p : Panel.{u}, p.Good q

lemma nonnegative_of_sign {q : ℝ} (h : Sign.{u} q) (hq : 0 < q) {s : ℝ} (hs : 0 ≤ s)
    (V : Type u) [Fintype V] (H : SimpleGraph V) (a : Quad V)
    (x : Index (V ⊕ V) → ℝ) (hc : Candidate H a q s x) :
    0 ≤ allowance (eval H a q x) s := by
  let G := twin H (a 2) (a 3)
  let b := twinMarks a
  have hu := hc.2.1.distinct
  have hz : ∀ e ∈ G.edgeSet, 0 < RC.Box.activities x e := fun _ _ => activities_pos hc.2.2.2.2.1.1 _
  let p : Panel.{u} := ⟨V ⊕ V,G,RC.Box.activities x,b 0,b 1,b 2,b 3,hz,
    hu.ne (by decide),hu.ne (by decide),hu.ne (by decide),
    hu.ne (by decide),hu.ne (by decide),hu.ne (by decide)⟩
  exact add_nonneg ((p.good_iff q).mp (h p)) (mul_nonneg hs (p.nn hq))

theorem fixed_iff (q : ℝ) (hq : 0 < q) (hq' : q < 1) (s : ℝ) (hs : 0 ≤ s) (N : ℕ) :
    Sign.{u} q ↔ At.{u} q s N := by
  refine ⟨fun h V _ H a x _ hc => nonnegative_of_sign h hq hs V H a x hc,?_⟩
  intro ht p
  by_contra hn
  obtain ⟨W,f,G,a,x,hW,hc,hbad⟩ := fixed_counterexamples p hq hq' hn s hs N
  exact hbad.not_ge (ht W G a x hW hc)

theorem growth_iff (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    Sign.{u} q ↔ ∀ r : ℝ, 1 < r → ∃ N, Growth.{u} q r N := by
  constructor
  · intro h r hr
    exact ⟨0,fun V _ H a x _ => nonnegative_of_sign h hq (budget_nonneg hq' hr _) V H a x⟩
  intro ht p
  by_contra hn
  obtain ⟨r,hr,hw⟩ := growing_counterexamples p hq hq' hn
  obtain ⟨N,hN⟩ := ht r hr
  obtain ⟨W,f,G,a,x,hW,hc,hbad⟩ := hw N
  exact hbad.not_ge (hN W G a x hW hc)

theorem original_iff :
    Target.{u} ↔ ∀ q : ℝ, 0 < q → q < 1 → ∃ s : ℝ, 0 ≤ s ∧ ∃ N, At.{u} q s N := by
  constructor
  · intro h q hq hq'
    refine ⟨0,le_rfl,0,(fixed_iff q hq hq' _ le_rfl _).mp ?_⟩
    intro p
    exact h p.V p.G q p.z hq hq' p.pos p.a p.b p.c p.d p.ab p.ac p.ad p.bc p.bd p.cd
  intro ht V _ G q z hq hq' hz a b c d hab hac had hbc hbd hcd
  obtain ⟨s,hs,N,hN⟩ := ht q hq hq'
  exact (fixed_iff q hq hq' s hs N).mpr hN
    ⟨V,G,z,a,b,c,d,hz,hab,hac,had,hbc,hbd,hcd⟩

end RC.Symmetric
