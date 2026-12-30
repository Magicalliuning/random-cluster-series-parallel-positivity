import HubSevenVertex
import HubTripleSelect
import HubWindow

/-!
A seven-vertex test on a pruned support of arbitrary ambient order.
The same cluster parameter and the assigned positive activities are used
in the input and in the contact deletion. The second reduction uses
the general core witnesses and may change marks and activities.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Hub.SevenLift
open RC.Hub.Support RC.Hub.Triple
universe u
variable {V : Type u} [Fintype V]

theorem after_pruning (G : SimpleGraph V) (a : Quad V) (q : ℝ) (z : Sym2 V → ℝ)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (r : ℕ) (hs : (widthSet (reduced G.edgeFinset a) a r).card ≤ 7) :
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3) := by
  by_contra hbad
  obtain ⟨H,hg,he,_,hn⟩ := fixed_witness G q z a hq hq' hz ha hbad
  apply hn
  have hw : ∀ e ∈ H.edgeSet, 0 < z e := fun e hf => hz _ (SimpleGraph.edgeSet_mono hg hf)
  have hs' : (widthSet H.edgeFinset a r).card ≤ 7 := by rwa [he]
  apply by_width H q z a hq hq' hw ha r 7 _ hs' le_rfl
  intro W _ J y b hcard _ hy hb
  exact seven_vertex_correlation J hcard q y hq hq' hy (b 0) (b 1) (b 2) (b 3)
    (hb.ne (by decide)) (hb.ne (by decide)) (hb.ne (by decide))
    (hb.ne (by decide)) (hb.ne (by decide)) (hb.ne (by decide))

theorem up_to_three (G : SimpleGraph V) (a : Quad V) (q : ℝ) (z : Sym2 V → ℝ)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (hs : (activeInterior (reduced G.edgeFinset a) a).card ≤ 3) :
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3) := by
  refine after_pruning G a q z ha hq hq' hz 0 ?_
  apply (card_le_card (width_zero_le _ _)).trans
  rw [keep_card _ _ ha]
  omega

theorem four_thin (G : SimpleGraph V) (a : Quad V) (q : ℝ) (z : Sym2 V → ℝ)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (hs : (activeInterior (reduced G.edgeFinset a) a).card ≤ 4)
    (i : Fin 4)
    (hthin : ∀ x y, x ∈ activeInterior (reduced G.edgeFinset a) a →
      y ∈ activeInterior (reduced G.edgeFinset a) a →
      s(a i,x) ∈ G.edgeFinset → s(a i,y) ∈ G.edgeFinset → x = y) :
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3) := by
  refine after_pruning G a q z ha hq hq' hz 0 ?_
  exact (save_one _ a ha i (fun x y hx hy hi hj => hthin x y hx hy
    (reduced_sub _ _ hi) (reduced_sub _ _ hj))).trans (by omega)

def Test (q : ℝ) (N M : ℕ) : Prop :=
  ∀ (W : Type*) [Fintype W] (G : SimpleGraph W) (z : Sym2 W → ℝ) (a : Quad W),
    8 ≤ Fintype.card W → Fintype.card W ≤ N → G.edgeFinset.card ≤ M →
    (∀ e ∈ G.edgeSet, 0 < z e) → Function.Injective a →
    UltraDumbbellCore G.edgeFinset a → FourContact G.edgeFinset a →
    FullInterior G.edgeFinset a →
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)

theorem bounded_iff (q : ℝ) (hq : 0 < q) (hq' : q < 1) (N M : ℕ) :
    Bounded.{u} q N M ↔ Test.{u} q N M := by
  constructor
  · intro hall V _ G z a _ hN hM hz ha _ _ _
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
    obtain ⟨H,w',b',hle,hw',hb',hcore,hfour,h7,hfail⟩ :=
      RC.Hub.Triple.core_witness K q w b hq hq' hw hb hbad
    have h8 : 8 ≤ Fintype.card W := by
      by_contra! hn
      exact hfail (seven_vertex_correlation H (by omega) q w' hq hq' hw'
        (b' 0) (b' 1) (b' 2) (b' 3)
        (hb'.ne (by decide)) (hb'.ne (by decide)) (hb'.ne (by decide))
        (hb'.ne (by decide)) (hb'.ne (by decide)) (hb'.ne (by decide)))
    have hHM := hle.trans hKM
    apply hfail
    rcases full_or_smaller H.edgeFinset b' with hfull | hlt
    · exact ht W H w' b' h8 (hk.le.trans hkN) hHM hw' hb' hcore hfour hfull
    let S := keepVerts H.edgeFinset b'
    have hs : S.card < k := hlt.trans_le hk.le
    apply restore_induce H q w' hq hq' hw' b' hb'
    exact ih S.card hs ↥(S : Set W) (H.induce (S : Set W)) _ _
      (Fintype.card_coe S) (hs.le.trans hkN) ((induce_card H S).trans hHM)
      (induce_activity H S w' hw') (inside_inj H.edgeFinset hb')

theorem original_iff :
    Target.{u} ↔ ∀ q : ℝ, 0 < q → q < 1 → ∀ N M, Test.{u} q N M := by
  constructor
  · intro hall q hq hq' N M V _ G z a _ _ _ hz ha _ _ _
    exact hall V G q z hq hq' hz (a 0) (a 1) (a 2) (a 3)
      (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
      (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
  intro ht V _ G q z hq hq' hz a b c d h₁ h₂ h₃ h₄ h₅ h₆
  let f : Quad V := ![a,b,c,d]
  have hf : Function.Injective f := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [f] <;> grind
  exact (bounded_iff q hq hq' _ _).mpr (ht q hq hq' _ _) V G z f le_rfl le_rfl hz hf

end RC.Hub.SevenLift
