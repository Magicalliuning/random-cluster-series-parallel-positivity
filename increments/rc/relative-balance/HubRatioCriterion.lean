import HubRatioPins

/-!
A fixed-q reduction to balancing the two conditioned edge marginal
sums on every unpinned edge. Neither the test nor its hypotheses
assume a sign for the current graph.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming connectivityEvent → CE
namespace RC.Relative
open RC.Hub RC.Hub.Base
variable {V : Type*} [Fintype V] {E I : Ed V} {q : ℝ} {z : Sym2 V → ℝ}
  {X Y : Event V}

theorem descend (hd : Disjoint E I) (hz : ∀ e ∈ E, 0 < z e)
    (hb : ¬ good E I X Y q z) :
    ∃ (K J : Ed V) (w : Sym2 V → ℝ), Disjoint K J ∧ K ∪ J ⊆ E ∪ I ∧
      (∀ e ∈ K, 0 < w e) ∧ Proper K J X Y q ∧ ¬ good K J X Y q w := by
  induction E using Finset.strongInductionOn generalizing I z with
  | _ E ih =>
    by_cases hp : Proper E I X Y q
    · exact ⟨E,I,z,hd,Subset.refl _,hz,hp,hb⟩
    unfold Proper at hp
    push Not at hp
    obtain ⟨v,hv,e,he,hbad⟩ := hp
    have hsub := erase_subset e E
    have hz' : ∀ j ∈ E.erase e, 0 < v j := fun j hj => hv j (hsub hj)
    by_cases h : good (E.erase e) I X Y q v
    · have hfail : ¬ good (E.erase e) (insert e I) X Y q v := by tauto
      have hd' : Disjoint (E.erase e) (insert e I) :=
        disjoint_insert_right.mpr ⟨notMem_erase _ _,hd.mono_left hsub⟩
      obtain ⟨K,J,w,h1,h2,h3⟩ := ih _ (erase_ssubset he) hd' hz' hfail
      rw [union_insert,← insert_union,insert_erase he] at h2
      exact ⟨K,J,w,h1,h2,h3⟩
    obtain ⟨K,J,w,h1,h2,h3⟩ := ih _ (erase_ssubset he) (hd.mono_left hsub) hz' h
    exact ⟨K,J,w,h1,h2.trans (union_subset_union hsub (Subset.refl _)),h3⟩

structure Candidate (E I : Ed V) (X Y : Event V) (q : ℝ) (z : Sym2 V → ℝ) : Prop where
  top : both X Y (I ∪ E)
  survives : ∀ e ∈ E, both X Y (I ∪ E.erase e)
  balance : Balanced E I X Y q z
  faces : ∀ e ∈ E, good (E.erase e) I X Y q z ∧ good (E.erase e) (insert e I) X Y q z
  opposite : ∀ e ∈ E,
    (rate E I q z X e - rate E I q z allEvent e) *
    (rate E I q z Y e - rate E I q z allEvent e) < 0

theorem select (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E, 0 < z e)
    (a b c d : V) (hbad : ¬ good E I (CE a b) (CE c d) q z)
    (hp : Proper E I (CE a b) (CE c d) q) :
    ∃ w : Sym2 V → ℝ, (∀ e ∈ E, 0 < w e) ∧
      relative E I (CE a b) (CE c d) q w ≤ relative E I (CE a b) (CE c d) q z ∧
      Candidate E I (CE a b) (CE c d) q w ∧ ¬ good E I (CE a b) (CE c d) q w := by
  have hx := conn_up a b
  have hy := conn_up c d
  have ht := top_event hq hz hx hy hbad
  have hu : ∀ j ∈ E, both (CE a b) (CE c d) (I ∪ E.erase j) :=
    fun j hj => nonessential hq hz hbad hj (hp z hz j hj).2
  have hlt := (bad_iff hq hz ht).mp hbad
  obtain ⟨w,hw,hle,_,hbal⟩ := bounded_balance hq hq' hz hx hy ht hu hp (sub_pos.mpr hlt) le_rfl
  have hr := hle.trans_lt hlt
  refine ⟨w,hw,hle,⟨ht,hu,hbal,hp w hw,?_⟩,(bad_iff hq hw ht).mpr hr⟩
  intro j hj
  obtain ⟨hd,hf⟩ := hp w hw j hj
  have h₁ := rate_floor hq hq' hw (hx.both_up hy) ht hj
  have h₂ := rate_floor hq hq' hw (I := I) (P := allEvent) (fun _ _ _ _ => trivial) trivial hj
  have hwj := hw _ hj
  have ht0 : 0 < w j/(1+w j) := by positivity
  exact (response_product hr (ht0.trans_le h₁) (ht0.trans_le h₂) (hbal j hj)
    (deletion_bound hq hw ht hj hd) (forcing_bound hq hw ht hj hf)).1

theorem witness (G : SimpleGraph V) (a b c d : V) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ G.edgeSet, 0 < z e) (hb : ¬ CorrelationInequality G q z a b c d) :
    ∃ (K J : Ed V) (w : Sym2 V → ℝ), Disjoint K J ∧ K ∪ J ⊆ G.edgeFinset ∧
      (∀ e ∈ K, 0 < w e) ∧ Candidate K J (CE a b) (CE c d) q w ∧
      ¬ good K J (CE a b) (CE c d) q w := by
  rw [sign_bridge] at hb
  obtain ⟨K,J,u,hd,hs,hu,hp,hfail⟩ := descend (disjoint_empty_right _)
    (fun e he => hz e (SimpleGraph.mem_edgeFinset.mp he)) hb
  rw [union_empty] at hs
  obtain ⟨w,hw,_,hcan,hn⟩ := select hq hq' hu a b c d hfail hp
  exact ⟨K,J,w,hd,hs,hw,hcan,hn⟩

/-- An equivalence even for one fixed ambient graph, one fixed q and
the four specified marks, with all its edge-deleted subgraphs. -/
theorem fixed_iff (G : SimpleGraph V) (a b c d : V) (hq : 0 < q) (hq' : q < 1) :
    (∀ H : SimpleGraph V, H ≤ G → ∀ z : Sym2 V → ℝ, (∀ e ∈ H.edgeSet, 0 < z e) →
      CorrelationInequality H q z a b c d) ↔
    ∀ (K J : Ed V) (w : Sym2 V → ℝ), Disjoint K J → K ∪ J ⊆ G.edgeFinset →
      (∀ e ∈ K, 0 < w e) → Candidate K J (CE a b) (CE c d) q w →
      good K J (CE a b) (CE c d) q w := by
  constructor
  · intro hh K J w hd hs hw _
    by_contra hb
    obtain ⟨H,z,_,hle,hz,hbad⟩ := return_pins G a b c d hd hs hw hb
    exact hbad (hh H hle z hz)
  intro ht H hle z hz
  by_contra hb
  obtain ⟨K,J,w,hd,hs,hw,hc,hbad⟩ := witness H a b c d hq hq' hz hb
  have hsub : H.edgeFinset ⊆ G.edgeFinset := fun _ he =>
    SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hle (SimpleGraph.mem_edgeFinset.mp he))
  exact hbad (ht K J w hd (hs.trans hsub) hw hc)

def Test : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (q : ℝ), 0 < q → q < 1 →
    ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∀ (K J : Ed V) (w : Sym2 V → ℝ), Disjoint K J → K ∪ J ⊆ G.edgeFinset →
        (∀ e ∈ K, 0 < w e) → Candidate K J (CE a b) (CE c d) q w →
        good K J (CE a b) (CE c d) q w

universe u

theorem original_iff : Target.{u} ↔ Test.{u} := by
  constructor
  · intro hall W _ G q hq hq' a b c d h₁ h₂ h₃ h₄ h₅ h₆
    exact (fixed_iff G a b c d hq hq').mp
      (fun H _ z hz => hall W H q z hq hq' hz a b c d h₁ h₂ h₃ h₄ h₅ h₆)
  intro ht W _ G q z hq hq' hz a b c d h₁ h₂ h₃ h₄ h₅ h₆
  exact (fixed_iff G a b c d hq hq').mpr (ht W G q hq hq' a b c d h₁ h₂ h₃ h₄ h₅ h₆)
    G le_rfl z hz

end RC.Relative
