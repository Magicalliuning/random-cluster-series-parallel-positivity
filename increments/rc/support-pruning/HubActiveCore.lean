import HubCompress

/-!
An equivalence for each value of q and each pair of vertex and edge
budgets. Compressing an arbitrary input to its active interior improves
the vertex budget before the reduction. The reduction permits the old
core descent to change the activities and marks, but never the value of q.
-/

noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Hub.Support
universe u

def FullInterior {V : Type*} (E : Ed V) (a : Quad V) : Prop :=
  ∀ x, Unmarked a x → InternalTriple E a x

def Bounded (q : ℝ) (N M : ℕ) : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (z : Sym2 V → ℝ) (a : Quad V),
    Fintype.card V ≤ N → G.edgeFinset.card ≤ M →
    (∀ e ∈ G.edgeSet, 0 < z e) → Function.Injective a →
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)

def CoreTest (q : ℝ) (N M : ℕ) : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (z : Sym2 V → ℝ) (a : Quad V),
    7 ≤ Fintype.card V → Fintype.card V ≤ N → G.edgeFinset.card ≤ M →
    (∀ e ∈ G.edgeSet, 0 < z e) → Function.Injective a →
    UltraDumbbellCore G.edgeFinset a → FullInterior G.edgeFinset a →
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)

lemma full_or_smaller {V : Type*} [Fintype V] (E : Ed V) (a : Quad V) :
    FullInterior E a ∨ (keepVerts E a).card < Fintype.card V := by
  by_cases hi : FullInterior E a
  · exact Or.inl hi
  unfold FullInterior at hi
  push Not at hi
  obtain ⟨x,hx,hnt⟩ := hi
  exact Or.inr (card_lt_univ_of_notMem ((outside E a x).mpr ⟨hx,hnt⟩))

/-- Both size bounds are retained. No assumption on the sign of any
individual coefficient or fibre is needed. -/
theorem bounded_iff (q : ℝ) (hq : 0 < q) (hq' : q < 1) (N M : ℕ) :
    Bounded.{u} q N M ↔ CoreTest.{u} q N M := by
  constructor
  · intro hall V _ G z a _ hN hM hz ha _ _
    exact hall V G z a hN hM hz ha
  intro ht V _ G z a hN hM hz ha
  suffices aux : ∀ k : ℕ, ∀ (W : Type u) [Fintype W] (K : SimpleGraph W)
      (w : Sym2 W → ℝ) (b : Quad W),
      Fintype.card W = k → k ≤ N → K.edgeFinset.card ≤ M →
      (∀ e ∈ K.edgeSet, 0 < w e) → Function.Injective b →
      CorrelationInequality K q w (b 0) (b 1) (b 2) (b 3) from
    aux _ V G z a rfl hN hM hz ha
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro W _ K w b hk hkN hKM hw hb
    by_contra hbad
    obtain ⟨H,w',b',hle,hw',hb',hcore,h7,hfail⟩ :=
      ultra_dumbbell_core_witness K q w b hb hq hq' hw hbad
    have hHM := hle.trans hKM
    apply hfail
    rcases full_or_smaller H.edgeFinset b' with hfull | hlt
    · exact ht W H w' b' h7 (hk.le.trans hkN) hHM hw' hb' hcore hfull
    let S := keepVerts H.edgeFinset b'
    have hs : S.card < k := hlt.trans_le hk.le
    apply restore_induce H q w' hq hq' hw' b' hb'
    exact ih S.card hs ↥(S : Set W) (H.induce (S : Set W)) _ _
      (Fintype.card_coe S) (hs.le.trans hkN) ((induce_card H S).trans hHM)
      (induce_activity H S w' hw') (inside_inj H.edgeFinset hb')

/-- A bad instance forces a bad core with at most four vertices plus
the number of active interior vertices of the original input. -/
theorem active_witness {V : Type u} [Fintype V] (G : SimpleGraph V)
    (q : ℝ) (z : Sym2 V → ℝ) (a : Quad V)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (ha : Function.Injective a)
    (hbad : ¬ CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (w : Sym2 W → ℝ) (b : Quad W),
      7 ≤ Fintype.card W ∧ Fintype.card W ≤ 4 + (activeInterior G.edgeFinset a).card ∧
      H.edgeFinset.card ≤ G.edgeFinset.card ∧
      (∀ e ∈ H.edgeSet, 0 < w e) ∧ Function.Injective b ∧
      UltraDumbbellCore H.edgeFinset b ∧ FullInterior H.edgeFinset b ∧
      ¬ CorrelationInequality H q w (b 0) (b 1) (b 2) (b 3) := by
  let S := keepVerts G.edgeFinset a
  have h : ¬ CoreTest.{u} q (4 + (activeInterior G.edgeFinset a).card) G.edgeFinset.card := by
    intro ht
    apply hbad
    apply restore_induce G q z hq hq' hz a ha
    have hc : Fintype.card ↥(S : Set V) = 4 + (activeInterior G.edgeFinset a).card :=
      (Fintype.card_coe S).trans (keep_card G.edgeFinset a ha)
    exact (bounded_iff q hq hq' _ _).mpr ht ↥(S : Set V) (G.induce (S : Set V)) _ _
      hc.le (induce_card G S) (induce_activity G S z hz) (inside_inj G.edgeFinset ha)
  unfold CoreTest at h
  push Not at h
  exact h

theorem original_iff :
    Target.{u} ↔ ∀ q : ℝ, 0 < q → q < 1 → ∀ N M, CoreTest.{u} q N M := by
  constructor
  · intro hall q hq hq' N M V _ G z a _ _ _ hz ha _ _
    exact hall V G q z hq hq' hz (a 0) (a 1) (a 2) (a 3)
      (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
      (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
  intro ht V _ G q z hq hq' hz a b c d h₁ h₂ h₃ h₄ h₅ h₆
  let f : Quad V := ![a,b,c,d]
  have hf : Function.Injective f := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [f] <;> grind
  exact (bounded_iff q hq hq' _ _).mpr (ht q hq hq' _ _) V G z f le_rfl le_rfl hz hf

end RC.Hub.Support
