import HubStarSum

/-! Four-arm extension with unrestricted old graph and positive q. -/

noncomputable section
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

section
variable {V : Type*} [Finite V] [DecidableEq V]

def baseLaw (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) :=
  readLaw E z q ∅ (a 0) (a 1) (a 2) (a 3)

lemma read_base (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) :
    (baseLaw E z q a).cov = (w00 q (masses E z q a)).cov := by
  rw [← row_w00,← profile_law,Law.scale_cov]
  simp only [List.length_nil,pow_zero,one_pow,one_mul,pins,baseLaw]

theorem eligible_graph (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ E, 0 ≤ z e) (h : 0 ≤ (baseLaw E z q a).cov) :
    Eligible q (masses E z q a) := by
  rw [read_base] at h
  exact ⟨hq,hq',masses_nn _ _ _ hq hz _,sep_positive _ _ _ hq hz a ha,
    graph_admissible E z q hq hq' hz a h⟩

theorem star_identity (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v : V) (a : Quad V)
    (hv : ∀ x, s(v,x) ∉ E) (hn : ∀ j, a j ≠ v) (ha : Function.Injective a)
    (y : Quad ℝ) (hy : ∀ i, z s(v,a i) = q*y i) :
    (baseLaw (starEdges E v a) z q a).cov = numerator (book q (masses E z q a)) y := by
  let f (P : Prop → Prop → Prop) := fun A : Ed V => P (CE (a 0) (a 1) A) (CE (a 2) (a 3) A)
  have hw (P : Prop → Prop → Prop) : Watches a (f P) :=
    fun _ _ he hf => iff_of_eq (congrArg₂ P (propext he) (propext hf))
  have hh := star_sum E z q v a hv hn ha y hy
  have hD := hh _ (hw fun x y => ¬x ∧ ¬y) Law.D (fun _ _ => rfl)
  have hU := hh _ (hw fun x y => x ∧ ¬y) Law.U (fun _ _ => rfl)
  have hV := hh _ (hw fun x y => ¬x ∧ y) Law.V (fun _ _ => rfl)
  have hW := hh _ (hw And) Law.W (fun _ _ => rfl)
  rw [numerator,← hD,← hU,← hV,← hW]
  rfl

theorem star_extension (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v : V) (a : Quad V)
    (hv : ∀ x, s(v,x) ∉ E) (hn : ∀ j, a j ≠ v) (ha : Function.Injective a)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ starEdges E v a, 0 ≤ z e)
    (h : 0 ≤ (baseLaw E z q a).cov) :
    0 ≤ (baseLaw (starEdges E v a) z q a).cov := by
  let y : Quad ℝ := fun i => z s(v,a i) / q
  have hy (i : Fin 4) : z s(v,a i) = q * y i := (mul_div_cancel₀ _ hq.ne').symm
  have he : E ⊆ starEdges E v a := by
    intro e hh
    simp [starEdges,hh]
  have h₀ := eligible_graph E z q a ha hq hq' (fun e hh => hz e (he hh)) h
  rw [star_identity E z q v a hv hn ha y hy]
  apply arm_nonneg h₀
  intro i
  have hi : s(v,a i) ∈ starEdges E v a := by fin_cases i <;> simp [starEdges]
  exact div_nonneg (hz _ hi) hq.le

lemma hide_edges (E K : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) (h : E ⊆ K) :
    baseLaw K (fun e => if e ∈ E then z e else 0) q a = baseLaw E z q a := by
  have hh (X : Event V) :
      μ K (fun e => if e ∈ E then z e else 0) q ∅ X = μ E z q ∅ X := by
    refine Eq.trans (sum_subset (powerset_mono.mpr h) ?_).symm ?_
    · intro A _ hm
      obtain ⟨e,he,hx⟩ := not_subset.mp (mt mem_powerset.mpr hm)
      rw [prod_eq_zero he (if_neg hx),mul_zero]
    · refine sum_congr rfl fun A hA => ?_
      congr 1
      exact prod_congr rfl (fun i hi => if_pos (mem_powerset.mp hA hi))
  simp only [baseLaw,readLaw,hh]

lemma change_weights (E : Ed V) (z z' : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (h : ∀ e ∈ E, z e = z' e) : baseLaw E z q a = baseLaw E z' q a := by
  have he (X : Event V) : μ E z q ∅ X = μ E z' q ∅ X := by
    refine sum_congr rfl fun A hA => ?_
    congr 1
    exact prod_congr rfl (fun i hi => h _ (mem_powerset.mp hA hi))
  simp only [baseLaw,readLaw,he]

theorem star_between {E K : Ed V} (z : Sym2 V → ℝ) (q : ℝ) (v : V) (a : Quad V)
    (hv : ∀ x, s(v,x) ∉ E) (hn : ∀ j, a j ≠ v) (ha : Function.Injective a)
    (he : E ⊆ K) (hk : K ⊆ starEdges E v a)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ K, 0 ≤ z e)
    (h : 0 ≤ (baseLaw E z q a).cov) : 0 ≤ (baseLaw K z q a).cov := by
  let z' := fun e => if e ∈ K then z e else 0
  rw [← hide_edges K _ z q a hk]
  apply star_extension E z' q v a hv hn ha hq hq'
  · intro e _
    unfold z'
    split
    · exact hz _ ‹_›
    · exact le_rfl
  · rwa [change_weights E z' z q a (fun e hi => if_pos (he hi))]

end

section
variable {V : Type*} [Fintype V]

theorem graph_iff (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ) (a : Quad V) :
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3) ↔
    0 ≤ (baseLaw G.edgeFinset z q a).cov := by
  rw [read_base,old_sign]

theorem four_star (G H : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ) (v : V) (a : Quad V)
    (hv : ∀ x, s(v,x) ∉ G.edgeFinset) (hn : ∀ i, a i ≠ v) (ha : Function.Injective a)
    (he : G.edgeFinset ⊆ H.edgeFinset) (hk : H.edgeFinset ⊆ starEdges G.edgeFinset v a)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ H.edgeSet, 0 < z e)
    (h : CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)) :
    CorrelationInequality H q z (a 0) (a 1) (a 2) (a 3) := by
  rw [graph_iff] at h ⊢
  exact star_between z q v a hv hn ha he hk hq hq'
    (fun e h => (hz _ (SimpleGraph.mem_edgeFinset.mp h)).le) h

end
end RC.Hub
