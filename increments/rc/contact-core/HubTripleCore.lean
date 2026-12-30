import HubTripleGraph
import HubDumbbellExt

/-!
Any unmarked piece that misses at least one mark can be removed.
The piece may contain arbitrarily many edges and vertices. Combining
this with previous reductions gives a four-contact core at fixed q.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Hub.Triple
variable {V : Type*}

/-- A union of components of the graph on the unmarked vertices. -/
structure Piece (E : Ed V) (a : Quad V) (S : Set V) : Prop where
  unmarked : ∀ u ∈ S, Unmarked a u
  closes : ∀ u ∈ S, ∀ v, s(u,v) ∈ E → v ∈ S ∨ v ∈ Set.range a

def Avoids (E : Ed V) (a : Quad V) (S : Set V) : Prop :=
  ∃ i, ∀ u ∈ S, s(a i,u) ∉ E

def FourContact (E : Ed V) (a : Quad V) : Prop :=
  ∀ S : Set V, Piece E a S → Avoids E a S → ∀ u ∈ S, ∀ v, s(u,v) ∉ E

def off (E : Ed V) (S : Set V) : Ed V := E.filter fun e => ∀ x ∈ e, x ∉ S

theorem off_sub (E : Ed V) (S : Set V) : off E S ⊆ E := filter_subset _ _

lemma off_pair (E : Ed V) (S : Set V) (u v : V) :
    s(u,v) ∈ off E S ↔ s(u,v) ∈ E ∧ u ∉ S ∧ v ∉ S := by
  simp only [off,mem_filter,Sym2.mem_iff]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h,hn u (.inl rfl),hn v (.inr rfl)⟩
  · rintro ⟨h,hu,hv⟩
    refine ⟨h,?_⟩
    rintro x (rfl|rfl) <;> assumption

lemma Piece.shared {E : Ed V} {a : Quad V} {S : Set V} (p : Piece E a S) :
    MeetsAtMarks (off E S) (E \ off E S) a := by
  intro u v w huv huw
  have hu := ((off_pair E S u v).mp huv).2.1
  obtain ⟨he,hn⟩ := mem_sdiff.mp huw
  have hw : w ∈ S := by
    by_contra hh
    exact hn ((off_pair _ _ _ _).mpr ⟨he,hu,hh⟩)
  exact (p.closes w hw u (by rwa [Sym2.eq_swap])).resolve_left hu

lemma Piece.omit_mark {E : Ed V} {a : Quad V} {S : Set V}
    (p : Piece E a S) (m : Avoids E a S) :
    ∃ i, ∀ x, s(a i,x) ∉ E \ off E S := by
  obtain ⟨i,hi⟩ := m
  refine ⟨i,fun x hx => ?_⟩
  obtain ⟨he,hn⟩ := mem_sdiff.mp hx
  exact hn ((off_pair _ _ _ _).mpr
    ⟨he,fun ha => p.unmarked (a i) ha i rfl,fun hu => hi x hu he⟩)

lemma Piece.sub {E K : Ed V} {a : Quad V} {S : Set V}
    (p : Piece E a S) (h : K ⊆ E) : Piece K a S :=
  ⟨p.unmarked,fun u hu v hv => p.closes u hu v (h hv)⟩

lemma Avoids.sub {E K : Ed V} {a : Quad V} {S : Set V}
    (m : Avoids E a S) (h : K ⊆ E) : Avoids K a S := by
  obtain ⟨i,hi⟩ := m
  exact ⟨i,fun u hu he => hi u hu (h he)⟩

variable [Fintype V]

theorem restore_piece (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (S : Set V) (p : Piece E a S) (m : Avoids E a S)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E, 0 ≤ z e)
    (h : 0 ≤ (baseLaw (off E S) z q a).cov) : 0 ≤ (baseLaw E z q a).cov := by
  have hu := union_sdiff_of_subset (off_sub E S)
  have hh := attach (off E S) (E \ off E S) z q a ha disjoint_sdiff p.shared
    (p.omit_mark m) hq hq' (by rw [hu];exact hz) h
  rwa [hu] at hh

theorem trim_witness (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ) (a : Quad V)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (ha : Function.Injective a)
    (hb : ¬ CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3))
    (hbad : ¬ FourContact G.edgeFinset a) :
    ∃ H : SimpleGraph V, H.edgeFinset ⊂ G.edgeFinset ∧
      ¬ CorrelationInequality H q z (a 0) (a 1) (a 2) (a 3) := by
  unfold FourContact at hbad
  push Not at hbad
  obtain ⟨S,hp,hm,u,hu,v,he⟩ := hbad
  let K := off G.edgeFinset S
  have hs : K ⊂ G.edgeFinset :=
    (ssubset_iff_of_subset (off_sub _ _)).mpr
      ⟨_,he,fun hk => ((off_pair _ _ _ _).mp hk).2.1 hu⟩
  have hl : ∀ x, s(x,x) ∉ K :=
    fun x hx => G.loopless.irrefl x (SimpleGraph.mem_edgeFinset.mp (hs.1 hx))
  let H := SimpleGraph.fromEdgeSet (K : Set (Sym2 V))
  have hh : ∀ inst : Fintype H.edgeSet, @SimpleGraph.edgeFinset V H inst = K :=
    fun inst => @fromEdgeSet_edgeFinset_eq V K hl inst
  refine ⟨H,by rw [hh _];exact hs,?_⟩
  rw [graph_iff,hh _]
  rw [graph_iff] at hb
  exact mt (restore_piece _ z q a ha S hp hm hq hq'
    (fun e hi => (hz e (SimpleGraph.mem_edgeFinset.mp hi)).le)) hb

theorem core_witness (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ) (a : Quad V)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (ha : Function.Injective a)
    (hb : ¬ CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)) :
    ∃ (H : SimpleGraph V) (w : Sym2 V → ℝ) (b : Quad V),
      H.edgeFinset.card ≤ G.edgeFinset.card ∧
      (∀ e ∈ H.edgeSet, 0 < w e) ∧ Function.Injective b ∧
      UltraDumbbellCore H.edgeFinset b ∧ FourContact H.edgeFinset b ∧
      7 ≤ Fintype.card V ∧ ¬ CorrelationInequality H q w (b 0) (b 1) (b 2) (b 3) := by
  generalize hM : G.edgeFinset.card = M
  induction M using Nat.strong_induction_on generalizing G z a with
  | h M ih =>
    obtain ⟨H,w,b,hle,hw,hb',hu,h7,hfail⟩ :=
      ultra_dumbbell_core_witness G q z a ha hq hq' hz hb
    have hHM : H.edgeFinset.card ≤ M := hle.trans hM.le
    by_cases hc : FourContact H.edgeFinset b
    · exact ⟨H,w,b,hHM,hw,hb',hu,hc,h7,hfail⟩
    obtain ⟨J,hJ,hf⟩ := trim_witness H q w b hq hq' hw hb' hfail hc
    have hJM := (card_lt_card hJ).trans_le hHM
    have hwJ : ∀ e ∈ J.edgeSet, 0 < w e :=
      fun e he => hw e (SimpleGraph.mem_edgeFinset.mp (hJ.1 (SimpleGraph.mem_edgeFinset.mpr he)))
    obtain ⟨L,w',c,hL,hh⟩ := ih _ hJM J w b hwJ hb' hf rfl
    exact ⟨L,w',c,hL.trans hJM.le,hh⟩

def ContactTarget : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
    0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
    ∀ a : Quad V, Function.Injective a → UltraDumbbellCore G.edgeFinset a →
      FourContact G.edgeFinset a → 7 ≤ Fintype.card V →
      CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)

universe u

theorem original_iff : Target.{u} ↔ ContactTarget.{u} := by
  constructor
  · intro hall W _ G q z hq hq' hz a ha _ _ _
    exact hall W G q z hq hq' hz (a 0) (a 1) (a 2) (a 3)
      (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
      (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
  intro ht W _ G q z hq hq' hz a b c d h₁ h₂ h₃ h₄ h₅ h₆
  let f : Quad W := ![a,b,c,d]
  have hf : Function.Injective f := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [f] <;> grind
  by_contra hbad
  obtain ⟨H,w,g,_,hw,hg,hu,hc,h7,hfail⟩ := core_witness G q z f hq hq' hz hf hbad
  exact hfail (ht W H q w hq hq' hw g hg hu hc h7)

end RC.Hub.Triple
