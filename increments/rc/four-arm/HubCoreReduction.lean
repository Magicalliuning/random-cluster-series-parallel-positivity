import HubExtension

/-!
An arbitrary number of centers attached to any subsets of the marks,
with no requirement that the subset be proper. The earlier R2
correlation_restore_stars assumes a missing arm for each center.
-/
noncomputable section
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

variable {V : Type*}

def Unmarked (a : Quad V) (x : V) := ∀ i, a i ≠ x
def Center (E : Ed V) (a : Quad V) (v : V) :=
  Unmarked a v ∧ ∀ x, s(v,x) ∈ E → ∃ i, a i = x

def NoCenter (E : Ed V) (a : Quad V) : Prop :=
  ∀ v, Unmarked a v → ∀ u, s(v,u) ∈ E → ∃ x, s(v,x) ∈ E ∧ Unmarked a x

def drop (E : Ed V) (W : Finset V) := E.filter fun e => ∀ v ∈ W, v ∉ e
def trim (E : Ed V) (v : V) := E.filter fun e => v ∉ e

lemma trimmed (E : Ed V) (v x : V) : s(v,x) ∉ trim E v := by simp [trim]
lemma trim_sub (E : Ed V) (v : V) : trim E v ⊆ E := filter_subset _ _

lemma subset_star {E : Ed V} {a : Quad V} {v : V} (h : Center E a v) :
    E ⊆ starEdges (trim E v) v a := by
  have hi (u : V) (he : s(v,u) ∈ E) : s(v,u) ∈ starEdges (trim E v) v a := by
    obtain ⟨i,rfl⟩ := h.2 u he
    fin_cases i <;> simp [starEdges]
  intro e he
  by_cases hv : v ∈ e
  · induction e using Sym2.ind with
    | _ x y =>
      rcases Sym2.mem_iff.mp hv with h|h
      · subst x
        exact hi _ he
      · subst y
        rw [Sym2.eq_swap] at he ⊢
        exact hi _ he
  have h' : e ∈ trim E v := mem_filter.mpr ⟨he,hv⟩
  simp [starEdges,h']

lemma trim_eq (E : Ed V) (W : Finset V) (v : V) :
    drop E (insert v W) = drop (trim E v) W := by
  ext e; simp [drop,trim,and_assoc]

lemma under_drop (E : Ed V) (W : Finset V) : drop E W ⊆ E := by
  intro e he
  simp only [drop,mem_filter] at he
  exact he.1

variable [Fintype V]

theorem restores (E : Ed V) (a : Quad V) (ha : Function.Injective a) (W : Finset V)
    (hw : ∀ v ∈ W, Center E a v)
    (q : ℝ) (z : Sym2 V → ℝ) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ E, 0 ≤ z e)
    (h : 0 ≤ (baseLaw (drop E W) z q a).cov) :
    0 ≤ (baseLaw E z q a).cov := by
  induction W using Finset.induction_on generalizing E with
  | empty => simpa [drop] using h
  | @insert v W hv ih =>
    have hv' := hw v (mem_insert_self _ _)
    rw [trim_eq] at h
    have hi (x : V) (hx : x ∈ W) : Center (trim E v) a x := by
      have hh := hw x (mem_insert_of_mem hx)
      exact ⟨hh.1,fun u he => hh.2 u (trim_sub E v he)⟩
    exact star_between z q v a (trimmed E v) hv'.1 ha (trim_sub E v) (subset_star hv')
      hq hq' hz (ih _ hi (fun e he => hz e (trim_sub _ _ he)) h)

lemma graph_support (G : SimpleGraph V) (K : Ed V) (hk : K ⊆ G.edgeFinset) :
    (G.deleteEdges (↑(G.edgeFinset \ K) : Set (Sym2 V))).edgeFinset = K := by
  rw [SimpleGraph.edgeFinset_deleteEdges,Finset.sdiff_sdiff_eq_self hk]

lemma gcut (H G : SimpleGraph V) (K : Ed V) (hk : K ⊆ G.edgeFinset)
    (he : H = G.deleteEdges ↑(G.edgeFinset \ K)) : H.edgeFinset = K := by
  ext e
  rw [SimpleGraph.mem_edgeFinset]
  have h := congrArg (fun U : Finset (Sym2 V) => e ∈ U) (graph_support G K hk)
  simp only [SimpleGraph.mem_edgeFinset] at h
  rw [he]
  exact Iff.of_eq h

theorem many_stars (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ) (a : Quad V)
    (ha : Function.Injective a) (W : Finset V) (hw : ∀ v ∈ W, Center G.edgeFinset a v)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (h : CorrelationInequality
      (G.deleteEdges ↑(G.edgeFinset \ drop G.edgeFinset W)) q z (a 0) (a 1) (a 2) (a 3)) :
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3) := by
  rw [graph_iff] at h ⊢
  rw [gcut _ G _ (under_drop G.edgeFinset W) rfl] at h
  exact restores _ _ ha W hw q z hq hq' (fun _ he => (hz _ (SimpleGraph.mem_edgeFinset.mp he)).le) h

/-- The smaller failing graph retains the original vertices, marks,
activities, and q. Every active unmarked vertex has an unmarked neighbor. -/
theorem core_witness (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ) (a : Quad V)
    (ha : Function.Injective a)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (h : ¬CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ NoCenter H.edgeFinset a ∧
      ¬CorrelationInequality H q z (a 0) (a 1) (a 2) (a 3) := by
  have descend (K : Ed V) (hK : K ⊆ G.edgeFinset)
      (hb : ¬ 0 ≤ (baseLaw K z q a).cov) :
      ∃ L ⊆ K, NoCenter L a ∧ ¬ 0 ≤ (baseLaw L z q a).cov := by
    induction K using Finset.strongInductionOn with
    | _ K ih =>
      by_cases hc : NoCenter K a
      · exact ⟨K,Subset.refl _,hc,hb⟩
      unfold NoCenter at hc
      push Not at hc
      obtain ⟨v,hv,u,hu,hh⟩ := hc
      have hs : Center K a v := by
        refine ⟨hv,fun x hx => ?_⟩
        have := hh x hx
        unfold Unmarked at this
        push Not at this
        exact this
      have hk : trim K v ⊂ K := (Finset.ssubset_iff_of_subset (trim_sub K v)).mpr
        ⟨_,hu,trimmed K v u⟩
      have hz' : ∀ e ∈ K, 0 ≤ z e := fun e he => (hz e (SimpleGraph.mem_edgeFinset.mp (hK he))).le
      have hn := mt (star_between z q v a (trimmed K v) hv ha hk.1 (subset_star hs) hq hq' hz') hb
      obtain ⟨L,hL,hl⟩ := ih _ hk (hk.1.trans hK) hn
      exact ⟨L,hL.trans hk.1,hl⟩
  rw [graph_iff] at h
  obtain ⟨L,hL,hl,hn⟩ := descend _ (Subset.refl _) h
  refine ⟨G.deleteEdges ↑(G.edgeFinset \ L),SimpleGraph.deleteEdges_le _,?_⟩
  rw [graph_iff]
  rw [gcut (G.deleteEdges ↑(G.edgeFinset \ L)) G L hL rfl]
  exact ⟨hl,hn⟩

def CoreTarget : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
    0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
    ∀ a : Quad V, Function.Injective a → NoCenter G.edgeFinset a →
      CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)

universe u

theorem core_iff : Target.{u} ↔ CoreTarget.{u} := by
  constructor
  · intro h W _ G q z hq hq' hz a ha _
    exact h W G q z hq hq' hz (a 0) (a 1) (a 2) (a 3)
      (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
      (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
  intro h W _ G q z hq hq' hz a b c d h₁ h₂ h₃ h₄ h₅ h₆
  let u : Quad W := ![a,b,c,d]
  have hu : Function.Injective u := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [u] <;> grind
  by_contra ht
  obtain ⟨H,hH,hn,hf⟩ := core_witness G q z u hu hq hq' hz ht
  exact hf (h W H q z hq hq' (fun e he => hz e (SimpleGraph.edgeSet_mono hH he)) u hu hn)

end RC.Hub
