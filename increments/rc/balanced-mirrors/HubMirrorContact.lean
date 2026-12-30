import HubLossCore
import MirrorReduction
import Mathlib.Analysis.SpecificLimits.Basic

/-!
The growth criterion requires no direct mark edges and only components
touching all four marks. A constant per finite palette suffices as well.
Neither formulation divides by the crossing mass.
-/

noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming connectivityEvent → CE
namespace RC.Hub.Triple
open RC.Hub.Base
universe u
variable {V : Type*} [Fintype V]

lemma event_identity (G : SimpleGraph V) (z : Sym2 V → ℝ) (q : ℝ)
    (P : Event V) (f : Ed V → ℝ) (hf : ∀ A, f A = if P A then 1 else 0) :
    μ G.edgeFinset z q ∅ P =
      ∑ A ∈ G.edgeFinset.powerset, OMA.S_random_cluster_connectivity_positive_correlation.weight q z A * f A := by
  unfold μ
  refine sum_congr rfl fun A _ => ?_
  rw [hf,empty_union]
  by_cases h : P A <;> simp [OMA.S_random_cluster_connectivity_positive_correlation.weight,h]

lemma tables_match (G : SimpleGraph V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) :
    let T := baseLaw G.edgeFinset z q a
    let M := RC.Mirror.law G z q (a 0) (a 1) (a 2) (a 3)
    T.Z = M.Z ∧ T.J = M.J ∧ T.cov = M.cov := by
  have hZ : (baseLaw G.edgeFinset z q a).Z =
      ∑ A ∈ G.edgeFinset.powerset, OMA.S_random_cluster_connectivity_positive_correlation.weight q z A := by
    rw [baseLaw,readLaw_Z]
    simp only [RC.Hub.Z,μ,empty_union,if_true,OMA.S_random_cluster_connectivity_positive_correlation.weight]
  refine ⟨hZ,?_,?_⟩
  · apply event_identity G z q (Jump (a 0) (a 1) (a 2) (a 3))
      (RC.Mirror.jump (a 0) (a 1) (a 2) (a 3))
    intro A
    by_cases hy : CE (a 2) (a 3) A
    · simp [Jump,RC.Mirror.jump,RC.Mirror.put,RC.Mirror.hit,hy,
        inc_conn (subset_insert s(a 0,a 1) A) hy]
    by_cases hc : CE (a 2) (a 3) (insert s(a 0,a 1) A) <;>
      simp [Jump,RC.Mirror.jump,RC.Mirror.put,RC.Mirror.hit,hy,hc]
  · have hX := event_identity G z q (CE (a 0) (a 1)) (RC.Mirror.hit (a 0) (a 1))
      (fun _ => rfl)
    have hY := event_identity G z q (CE (a 2) (a 3)) (RC.Mirror.hit (a 2) (a 3))
      (fun _ => rfl)
    have hL := event_identity G z q (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A)
      (fun A => RC.Mirror.hit (a 0) (a 1) A * RC.Mirror.hit (a 2) (a 3) A) (by
        intro A
        by_cases hx : CE (a 0) (a 1) A <;> by_cases hy : CE (a 2) (a 3) A <;>
          simp [RC.Mirror.hit,hx,hy])
    rw [Law.cov_eq,hZ,baseLaw,readLaw_X,readLaw_Y,hX,hY]
    simp only [readLaw,hL,RC.Mirror.Law.cov,RC.Mirror.law]

theorem transfer_iff (G : SimpleGraph V) (z : Sym2 V → ℝ) (q b : ℝ) (a : Quad V)
    (hq' : q < 1) :
    let M := RC.Mirror.law G z q (a 0) (a 1) (a 2) (a 3)
    M.transfer q ≤ b*(M.J*M.Z) ↔ AllowedLoss (baseLaw G.edgeFinset z q a) ((b-1)/(1-q)) := by
  obtain ⟨hz,hj,hc⟩ := tables_match G z q a
  dsimp only
  rw [AllowedLoss,hz,hj,hc,RC.Mirror.Law.transfer]
  have hd := sub_pos.mpr hq'
  constructor
  · intro h
    apply nonneg_of_mul_nonneg_right _ hd
    rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hd.ne']
    linarith only [h]
  intro h
  have he := mul_nonneg hd.le h
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hd.ne'] at he
  linarith only [he]

def ContactGrowth : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 → ∀ K : Finset ℝ, ∀ r : ℝ, 1 < r → ∃ N : ℕ,
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (z : Sym2 V → ℝ) (a : Quad V),
    Function.Injective a → N ≤ Fintype.card V →
    (∀ e ∈ G.edgeSet, 0 < z e) → (∀ e ∈ G.edgeSet, z e ∈ K) →
    NoMarkEdges G.edgeFinset a → FourContact G.edgeFinset a →
    AllowedLoss (baseLaw G.edgeFinset z q a) ((r^Fintype.card V-1)/(1-q))

def PaletteCap : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 → ∀ K : Finset ℝ, ∃ s : ℝ, 0 ≤ s ∧
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (z : Sym2 V → ℝ) (a : Quad V),
    Function.Injective a → (∀ e ∈ G.edgeSet, 0 < z e) → (∀ e ∈ G.edgeSet, z e ∈ K) →
    NoMarkEdges G.edgeFinset a → FourContact G.edgeFinset a →
    AllowedLoss (baseLaw G.edgeFinset z q a) s

lemma cap_of_original (h : Target.{u}) : PaletteCap.{u} := by
  intro q hq hq' K
  refine ⟨0,le_rfl,?_⟩
  intro W _ G z a ha hz _ _ _
  rw [AllowedLoss,zero_mul,add_zero,← graph_iff]
  exact h W G q z hq hq' hz (a 0) (a 1) (a 2) (a 3)
    (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
    (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))

lemma growth_of_cap (h : PaletteCap.{u}) : ContactGrowth.{u} := by
  intro q hq hq' K r hr
  obtain ⟨s,_,hh⟩ := h q hq hq' K
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (1+s*(1-q)) hr
  refine ⟨N,?_⟩
  intro W _ G z a ha hn hz hk hno hco
  have hscale : s ≤ (r^Fintype.card W - 1)/(1-q) := by
    apply (le_div_iff₀ (sub_pos.mpr hq')).mpr
    linarith only [hN,pow_le_pow_right₀ hr.le hn]
  have hp : ∀ e ∈ G.edgeFinset, 0 ≤ z e :=
    fun e he => (hz e (SimpleGraph.mem_edgeFinset.mp he)).le
  have h0 := hh W G z a ha hz hk hno hco
  unfold AllowedLoss at h0 ⊢
  exact h0.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hscale
      (mul_nonneg (RC.Hub.Triple.jump_nonneg _ z q a hq hp) (total_nonneg' _ z q a hq hp))))

lemma growth_for_panel (h : ContactGrowth.{u}) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (K : Finset ℝ) (r : ℝ) (hr : 1 < r) :
    ∃ N, ∀ p : RC.Mirror.Panel.{u}, p.Uses K → N ≤ p.n → ¬ p.Beats q r := by
  obtain ⟨N,hN⟩ := h q hq hq' K r hr
  refine ⟨N,?_⟩
  intro p hu hp hb
  let a : Quad p.V := ![p.a,p.b,p.c,p.d]
  have ha : Function.Injective a := by
    have ab := p.ab
    have ac := p.ac
    have ad := p.ad
    have bc := p.bc
    have bd := p.bd
    have cd := p.cd
    intro i j; fin_cases i <;> fin_cases j <;> simp [a] <;> grind
  let s := (r ^ p.n - 1)/(1-q)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr (one_le_pow₀ hr.le)) (sub_nonneg.mpr hq'.le)
  have hneg : ¬ AllowedLoss (baseLaw p.G.edgeFinset p.z q a) s :=
    fun hh => hb.not_ge ((transfer_iff p.G p.z q (r ^ p.n) a hq').mpr hh)
  obtain ⟨H,hle,hn,hc,hbad⟩ := loss_graph p.G p.z q s a ha hq hq' hs p.pos hneg
  have hsub := SimpleGraph.edgeSet_mono hle
  exact hbad (hN p.V H p.z a ha hp (fun e he => p.pos e (hsub he))
    (fun e he => hu e (hsub he)) hn hc)

theorem original_of_growth (h : ContactGrowth.{u}) : Target.{u} := by
  intro W _ G q z hq hq' hz a b c d ab ac ad bc bd cd
  let p : RC.Mirror.Panel.{u} := ⟨W,G,z,a,b,c,d,hz,ab,ac,ad,bc,bd,cd⟩
  change p.Good q
  by_contra hn
  obtain ⟨K,hk,r,hr,hall⟩ := p.witnesses hq' hn hq (one_pos : (0:ℝ) < 1)
  obtain ⟨N,hN⟩ := growth_for_panel h hq hq' K r hr
  obtain ⟨w,hw,hnw,hb⟩ := hall N
  exact hN (w.copy hq (one_pos : (0:ℝ) < 1)) (w.copy_uses hq _ hk hw)
    (by rw [RC.Mirror.Panel.copy_size];omega) hb

theorem growth_iff : Target.{u} ↔ ContactGrowth.{u} :=
  ⟨fun h => growth_of_cap (cap_of_original h),original_of_growth⟩

theorem cap_iff : Target.{u} ↔ PaletteCap.{u} :=
  ⟨cap_of_original,fun h => original_of_growth (growth_of_cap h)⟩

end RC.Hub.Triple
