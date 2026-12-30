import HubTripleCore

/-!
Canonical simultaneous removal at fixed marks, activities and q.
The resulting graph consists of the edges between the four marks and
all unmarked components touching all four, with their incident edges.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Hub.Triple
variable {V : Type*}

def Light (E : Ed V) (a : Quad V) (x : V) : Prop :=
  ∃ S : Set V, x ∈ S ∧ Piece E a S ∧ Avoids E a S

def reduced (E : Ed V) (a : Quad V) : Ed V :=
  off E {x | Light E a x}

theorem reduced_sub (E : Ed V) (a : Quad V) : reduced E a ⊆ E :=
  off_sub _ _

lemma reduced_pair (E : Ed V) (a : Quad V) (u v : V) :
    s(u,v) ∈ reduced E a ↔ s(u,v) ∈ E ∧ ¬ Light E a u ∧ ¬ Light E a v :=
  off_pair _ _ _ _

lemma light_unmarked {E : Ed V} {a : Quad V} {u : V} (h : Light E a u) :
    Unmarked a u := by
  obtain ⟨S,hu,hp,_⟩ := h
  exact hp.unmarked u hu

lemma keep_neighbors {E : Ed V} {a : Quad V} {u v : V} (hu : Unmarked a u)
    (hl : ¬ Light E a u) (he : s(u,v) ∈ E) : s(u,v) ∈ reduced E a := by
  refine (reduced_pair _ _ _ _).mpr ⟨he,hl,?_⟩
  rintro ⟨S,hv,p,m⟩
  rcases p.closes v hv u (by rwa [Sym2.eq_swap]) with hs|⟨i,hi⟩
  · exact hl ⟨S,hs,p,m⟩
  · exact hu i hi

theorem reduced_four (E : Ed V) (a : Quad V) :
    FourContact (reduced E a) a := by
  intro S p m u hu v he
  let T : Set V := {x | x ∈ S ∧ ¬ Light E a x}
  have hp : Piece E a T := by
    refine ⟨fun x hx => p.unmarked x hx.1,?_⟩
    intro x hx y hxy
    have hf := keep_neighbors (p.unmarked x hx.1) hx.2 hxy
    exact (p.closes _ hx.1 _ hf).imp_left
      (fun hy => ⟨hy,((reduced_pair _ _ _ _).mp hf).2.2⟩)
  have hm : Avoids E a T := by
    obtain ⟨i,hi⟩ := m
    refine ⟨i,fun x hx h => hi x hx.1 ?_⟩
    rw [Sym2.eq_swap]
    exact keep_neighbors (p.unmarked x hx.1) hx.2 (by rwa [Sym2.eq_swap])
  have hn := ((reduced_pair _ _ _ _).mp he).2.1
  exact hn ⟨T,⟨hu,hn⟩,hp,hm⟩

theorem reduced_idempotent (E : Ed V) (a : Quad V) :
    reduced (reduced E a) a = reduced E a := by
  apply Subset.antisymm (reduced_sub _ _)
  have hs (x y : V) (he : s(x,y) ∈ reduced E a) : ¬ Light (reduced E a) a x := by
    rintro ⟨S,hx,hp,hm⟩
    exact reduced_four E a S hp hm x hx y he
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    exact (reduced_pair _ _ _ _).mpr ⟨he,hs x y he,hs y x (by rwa [Sym2.eq_swap])⟩

variable [Fintype V]

/-- The intermediate graph may keep any subset of the discarded edges. -/
theorem restore_reduced (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ E, 0 ≤ z e)
    (h : 0 ≤ (baseLaw (reduced E a) z q a).cov) :
    ∀ K, K ⊆ E → reduced E a ⊆ K → 0 ≤ (baseLaw K z q a).cov := by
  intro K
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    intro hK hs
    by_cases hsub : K ⊆ reduced E a
    · rw [Subset.antisymm hsub hs];exact h
    have hex : ∃ u v, s(u,v) ∈ K ∧ Light E a u := by
      obtain ⟨e,he,hn⟩ := Finset.not_subset.mp hsub
      induction e using Sym2.ind with
      | _ u v =>
        by_cases hu : Light E a u
        · exact ⟨u,v,he,hu⟩
        refine ⟨v,u,by rwa [Sym2.eq_swap],?_⟩
        by_contra hv
        exact hn ((reduced_pair E a _ _).mpr ⟨hK he,hu,hv⟩)
    obtain ⟨u,v,he,S,hu,p,m⟩ := hex
    have hlt : off K S ⊂ K :=
      (ssubset_iff_of_subset (off_sub _ _)).mpr
        ⟨_,he,fun hf => ((off_pair _ _ _ _).mp hf).2.1 hu⟩
    apply restore_piece K z q a ha S (p.sub hK) (m.sub hK) hq hq'
      (fun e he => hz e (hK he))
    apply ih _ hlt (hlt.1.trans hK)
    intro e hmem
    simp only [off,mem_filter]
    refine ⟨hs hmem,?_⟩
    simp only [reduced,off,mem_filter] at hmem
    exact fun x hx hxS => hmem.2 x hx ⟨S,hxS,p,m⟩

theorem fixed_witness (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ) (a : Quad V)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (ha : Function.Injective a)
    (hb : ¬ CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeFinset = reduced G.edgeFinset a ∧
      FourContact H.edgeFinset a ∧ ¬ CorrelationInequality H q z (a 0) (a 1) (a 2) (a 3) := by
  let K := reduced G.edgeFinset a
  have hs : K ⊆ G.edgeFinset := reduced_sub _ _
  let H := G.deleteEdges ↑(G.edgeFinset \ K)
  have he := gcut H G K hs rfl
  refine ⟨H,SimpleGraph.deleteEdges_le _,he,?_,?_⟩
  · rw [he];exact reduced_four _ _
  rw [graph_iff,he]
  rw [graph_iff] at hb
  exact fun h => hb (restore_reduced _ z q a ha hq hq'
    (fun e he => (hz e (SimpleGraph.mem_edgeFinset.mp he)).le) h
    G.edgeFinset (Subset.refl _) hs)

end RC.Hub.Triple
