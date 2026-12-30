import HubSingleGraph
import HubTripleSelect
import HubPeel
import Mathlib.Analysis.SpecificLimits.Basic

/-!
A common fixed finite palette for arbitrarily large balanced violations.
Only one active unmarked component is required, and the marked vertices
are independent. The threshold is allowed to depend on q, the palette
and the base of the requested growth rate.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming connectivityEvent → CE
namespace RC.Hub.Single
open RC.Hub.Triple RC.Hub.Support RC.Hub.Base
open RC.Mirror
universe u
variable {V : Type*}

def interior (E : Ed V) (a : Quad V) :=
  E.filter fun e => ∀ x ∈ e, Unmarked a x

lemma interior_pair {E : Ed V} {a : Quad V} {x y : V} (he : s(x,y) ∈ E)
    (hx : Unmarked a x) (hy : Unmarked a y) : s(x,y) ∈ interior E a := by
  simp only [interior,mem_filter]
  refine ⟨he,?_⟩
  rintro w hw
  rcases Sym2.mem_iff.mp hw with h|h
  · exact h.symm ▸ hx
  · exact h.symm ▸ hy

lemma cluster_piece (E : Ed V) (a : Quad V) {x : V} (hx : Unmarked a x) :
    Piece E a {y | CE x y (interior E a)} := by
  have un (y : V) (hy : CE x y (interior E a)) : Unmarked a y := by
    rw [CE,SimpleGraph.reachable_iff_reflTransGen] at hy
    cases hy with
    | refl => exact hx
    | @tail u v _ hadj =>
      have he : s(u,y) ∈ interior E a := ((SimpleGraph.fromEdgeSet_adj _).mp hadj).1
      simp only [interior,mem_filter] at he
      exact he.2 _ (by simp)
  refine ⟨un,?_⟩
  intro u hu v he
  by_cases hv : v ∈ Set.range a
  · exact Or.inr hv
  have ht : Unmarked a v := fun j hj => hv ⟨j,hj⟩
  exact Or.inl ((show CE x u (interior E a) from hu).trans
    (mem_conn (interior_pair he (un _ hu) ht)))

/-- In the unmarked graph, all vertices with any real incident edge
are connected to one another. -/
theorem one_active {E : Ed V} {a : Quad V} (h : OnePart E a)
    {x y u v : V} (hx : Unmarked a x) (hy : Unmarked a y)
    (he : s(x,u) ∈ E) (hf : s(y,v) ∈ E) : CE x y (interior E a) := by
  obtain ⟨w,_,_,hw⟩ := h
  have xw : CE x w (interior E a) :=
    hw _ (cluster_piece E a hx) ⟨x,SimpleGraph.Reachable.rfl,u,he⟩
  have yw : CE y w (interior E a) :=
    hw _ (cluster_piece E a hy) ⟨y,SimpleGraph.Reachable.rfl,v,hf⟩
  exact xw.trans yw.symm

def marks (p : Panel.{u}) : Quad p.V := ![p.a,p.b,p.c,p.d]
def BaseCase (p : Panel.{u}) := Ready p.G.edgeFinset (marks p)
def Restricted (p : Panel.{u}) (q : ℝ) :=
  BaseCase p ∧ OnePart p.G.edgeFinset (marks p) ∧ (p.read q).P = (p.read q).S

lemma marks_inj (p : Panel.{u}) : Function.Injective (marks p) := by
  have ab := p.ab
  have ac := p.ac
  have ad := p.ad
  have bc := p.bc
  have bd := p.bd
  have cd := p.cd
  intro i j;fin_cases i <;> fin_cases j <;> simp [marks] <;> grind

lemma copy_restricted (p : Panel.{u}) {q t : ℝ} (hq : 0 < q) (ht : 0 < t)
    (h : BaseCase p) : Restricted (p.copy hq ht) q := by
  have h₁ := twin_ready (show Ready p.G.edgeFinset (marks p) from h)
  have h₂ := twin_one (show Ready p.G.edgeFinset (marks p) from h)
  refine ⟨?_,?_,?_⟩
  · change Ready (twin p.G p.c p.d).edgeFinset (twinMarks (marks p))
    rw [edge_twin]
    exact h₁
  · change OnePart (twin p.G p.c p.d).edgeFinset (twinMarks (marks p))
    rw [edge_twin]
    exact h₂
  · rw [Panel.copy_read]
    simp only [RC.Mirror.Law.double]
    ring

/-- Selection preserves the original vertex set, activities, probes
and q. Removed edges may leave isolated vertices. -/
lemma initial (p : Panel.{u}) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hb : ¬ p.Good q) :
    ∃ H : SimpleGraph p.V, H ≤ p.G ∧ Ready H.edgeFinset (marks p) ∧
      ¬ CorrelationInequality H q p.z p.a p.b p.c p.d := by
  let a := marks p
  have ha : Function.Injective a := marks_inj p
  have hh : Bad p.G.edgeFinset p.z q a :=
    ⟨ha,fun h => hb ((graph_iff p.G q p.z a).mpr h)⟩
  have hz : ∀ e ∈ p.G.edgeFinset, 0 ≤ p.z e :=
    fun e he => (p.pos _ (SimpleGraph.mem_edgeFinset.mp he)).le
  have hl : ∀ x, s(x,x) ∉ p.G.edgeFinset :=
    fun x hx => p.G.loopless.irrefl x (SimpleGraph.mem_edgeFinset.mp hx)
  let E := removeDirect p.G.edgeFinset a
  have hE : E ⊆ p.G.edgeFinset := keep_remove
  have he : Bad E p.z q a := remove_bad hh hq hq' hz hl
  let K := reduced E a
  have hK : K ⊆ E := reduced_sub _ _
  have hk : Bad K p.z q a := by
    refine ⟨ha,fun hk => he.2 ?_⟩
    exact restore_reduced E p.z q a ha hq hq'
      (fun i hi => hz _ (hE hi)) hk E (Subset.refl _) hK
  have hno : NoMarkEdges K a := by
    intro i j he
    have hr := hK he
    simp only [E,removeDirect,mem_filter] at hr
    exact hr.2 i j rfl
  have hports : Ports K a := by
    intro i
    obtain ⟨x,hx⟩ := bad_incident hk i
    refine ⟨x,?_,hx⟩
    intro j hj
    exact hno i j (hj.symm ▸ hx)
  let H := p.G.deleteEdges ↑(p.G.edgeFinset \ K)
  have hc := gcut H p.G K (hK.trans hE) rfl
  refine ⟨H,SimpleGraph.deleteEdges_le _,?_,?_⟩
  · rw [hc]
    exact ⟨ha,hno,reduced_four _ _,hports⟩
  · change ¬ CorrelationInequality H q p.z (a 0) (a 1) (a 2) (a 3)
    rw [graph_iff,hc]
    exact hk.2

theorem balanced_growth (p : Panel.{u}) {q t : ℝ} (hq : 0 < q) (hq' : q < 1) (ht : 0 < t)
    (hb : ¬ p.Good q) {K : Finset ℝ} (hu : p.Uses K) (hl : q*t ∈ K) :
    ∃ r : ℝ, 1 < r ∧ ∀ N : ℕ, ∃ w : Panel.{u},
      w.Uses K ∧ N ≤ w.n ∧ Restricted w q ∧ w.Beats q r := by
  obtain ⟨H,hle,hready,hbad⟩ := initial p hq hq' hb
  have hsub := SimpleGraph.edgeSet_mono hle
  let v : Panel.{u} := ⟨p.V,H,p.z,p.a,p.b,p.c,p.d,
    fun e he => p.pos _ (hsub he),p.ab,p.ac,p.ad,p.bc,p.bd,p.cd⟩
  have hv : v.Uses K := fun e he => hu _ (hsub he)
  obtain ⟨r,hr,hv'⟩ := v.exponential hq' hbad
  have hr0 := zero_lt_one.trans hr
  have aux : ∀ n : ℕ, ∃ w : Panel.{u}, w.Uses K ∧ n ≤ w.n ∧ BaseCase w ∧ w.Beats q r := by
    intro n
    induction n with
    | zero => exact ⟨v,hv,Nat.zero_le _,hready,hv'⟩
    | succ n ih =>
      obtain ⟨w,hw,hn,hc,he⟩ := ih
      have hn' : 0 < w.n := Fintype.card_pos_iff.mpr ⟨w.a⟩
      exact ⟨w.copy hq ht,w.copy_uses hq ht hl hw,by rw [Panel.copy_size];omega,
        (copy_restricted w hq ht hc).1,w.copy_beats hq ht hq' hr0 he⟩
  refine ⟨r,hr,fun N => ?_⟩
  obtain ⟨w,hw,hn,hc,he⟩ := aux N
  exact ⟨w.copy hq ht,w.copy_uses hq ht hl hw,by rw [Panel.copy_size];omega,
    copy_restricted w hq ht hc,w.copy_beats hq ht hq' hr0 he⟩

def SingleGrowth : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 → ∀ K : Finset ℝ, ∀ r : ℝ, 1 < r → ∃ N : ℕ,
    ∀ w : Panel.{u}, w.Uses K → N ≤ w.n → Restricted w q → ¬ w.Beats q r

def SingleCap : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 → ∀ K : Finset ℝ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ w : Panel.{u}, w.Uses K → Restricted w q →
      (w.read q).transfer q ≤ C * ((w.read q).J * (w.read q).Z)

theorem original_of_growth (h : SingleGrowth.{u}) : Target.{u} := by
  intro W _ G q z hq hq' hz a b c d ab ac ad bc bd cd
  let p : Panel.{u} := ⟨W,G,z,a,b,c,d,hz,ab,ac,ad,bc,bd,cd⟩
  by_contra hn
  let K := insert (q*1) (G.edgeFinset.image z)
  have hp : p.Uses K := fun e he =>
    mem_insert_of_mem (mem_image_of_mem z (SimpleGraph.mem_edgeFinset.mpr he))
  obtain ⟨r,hr,hall⟩ := balanced_growth p hq hq' (one_pos : (0:ℝ) < 1) hn hp (mem_insert_self _ _)
  obtain ⟨N,hN⟩ := h q hq hq' K r hr
  obtain ⟨w,hw,hn',hres,hb'⟩ := hall N
  exact hN w hw hn' hres hb'

theorem cap_of_original (h : Target.{u}) : SingleCap.{u} := by
  intro q hq hq' K
  refine ⟨1,le_rfl,?_⟩
  intro w _ _
  rw [one_mul,RC.Mirror.Law.transfer]
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hq'.le)
    ((w.good_iff q).mp (h w.V w.G q w.z hq hq' w.pos w.a w.b w.c w.d
      w.ab w.ac w.ad w.bc w.bd w.cd)))

theorem growth_of_cap (h : SingleCap.{u}) : SingleGrowth.{u} := by
  intro q hq hq' K r hr
  obtain ⟨C,_,hh⟩ := h q hq hq' K
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt C hr
  refine ⟨N,?_⟩
  intro w hw hn hc
  exact not_lt_of_ge ((hh w hw hc).trans
    (mul_le_mul_of_nonneg_right (hN.le.trans (pow_le_pow_right₀ hr.le hn)) (w.nn hq)))

theorem growth_iff : Target.{u} ↔ SingleGrowth.{u} :=
  ⟨fun h => growth_of_cap (cap_of_original h), original_of_growth⟩

theorem cap_iff : Target.{u} ↔ SingleCap.{u} :=
  ⟨cap_of_original,fun h => original_of_growth (growth_of_cap h)⟩

end RC.Hub.Single
