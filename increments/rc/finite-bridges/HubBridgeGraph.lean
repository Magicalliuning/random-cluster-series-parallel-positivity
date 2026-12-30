import HubBridgeState

/-!
Two distinct networks with two independent positive link activities.
Both networks can have arbitrary internal edge activities.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Bridge
open RC.Mirror (Mode Conf slots active hit sum_union_ps sum_map_ps)
universe u
variable {V W : Type u} [Fintype V] [Fintype W]
  (G : SimpleGraph V) (H : SimpleGraph W)
  (z : Sym2 V → ℝ) (w : Sym2 W → ℝ) (q x y : ℝ) (c d : V × W)

def network : SimpleGraph (V ⊕ W) := spanningGraph (full G.edgeFinset H.edgeFinset c d)

def activity (e : Sym2 (V ⊕ W)) : ℝ :=
  if e ∈ G.edgeFinset.map left then z (e.map (Sum.elim id (fun _ => c.1)))
  else if e ∈ H.edgeFinset.map right then w (e.map (Sum.elim (fun _ => c.2) id))
  else if e = link c then q*x else q*y

lemma edges : (network G H c d).edgeFinset = full G.edgeFinset H.edgeFinset c d := by
  ext e
  rw [SimpleGraph.mem_edgeFinset,network,spanningGraph,SimpleGraph.edgeSet_fromEdgeSet,
      Set.mem_sdiff,mem_coe,Sym2.mem_diagSet]
  refine and_iff_left_of_imp ?_
  intro he
  rcases mem_insert.mp he with rfl|he
  · simp [link]
  rcases mem_insert.mp he with rfl|he
  · simp [link]
  rcases mem_union.mp he with h|h <;> obtain ⟨i,hi,rfl⟩ := mem_map.mp h
  · exact fun hd => G.not_isDiag_of_mem_edgeFinset hi ((Sym2.isDiag_map Function.Embedding.inl.injective).mp hd)
  · exact fun hd => H.not_isDiag_of_mem_edgeFinset hi ((Sym2.isDiag_map Function.Embedding.inr.injective).mp hd)

lemma act_l (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    activity G H z w q x y c (left e) = z e := by
  have h : left e ∈ G.edgeFinset.map (left (W := W)) := mem_map.mpr ⟨e,he,rfl⟩
  rw [activity, if_pos h]
  induction e using Sym2.ind; rfl

lemma act_r (e : Sym2 W) (he : e ∈ H.edgeFinset) :
    activity G H z w q x y c (right e) = w e := by
  have h : right e ∈ H.edgeFinset.map (right (V := V)) := mem_map.mpr ⟨e,he,rfl⟩
  have hn : right e ∉ G.edgeFinset.map (left (W := W)) :=
    fun hm => disjoint_left.mp (disjoint_maps G.edgeFinset H.edgeFinset) hm h
  rw [activity, if_neg hn, if_pos h]
  induction e using Sym2.ind; rfl

lemma act_link (u : V × W) :
    activity G H z w q x y c (link u) = if u = c then q*x else q*y := by
  have hn := no_links G.edgeFinset H.edgeFinset u
  rw [halves,mem_union,not_or] at hn
  simp only [activity, if_neg hn.1, if_neg hn.2,link_inj]

lemma act_pos (hz : ∀ e ∈ G.edgeSet, 0 < z e) (hw : ∀ e ∈ H.edgeSet, 0 < w e)
    (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) :
    ∀ e ∈ (network G H c d).edgeSet, 0 < activity G H z w q x y c e := by
  intro e _
  by_cases he : e ∈ G.edgeFinset.map (left (W := W))
  · obtain ⟨i,hi,rfl⟩ := mem_map.mp he
    rw [act_l _ _ _ _ _ _ _ _ _ hi]
    exact hz _ (SimpleGraph.mem_edgeFinset.mp hi)
  by_cases hf : e ∈ H.edgeFinset.map (right (V := V))
  · obtain ⟨i,hi,rfl⟩ := mem_map.mp hf
    rw [act_r _ _ _ _ _ _ _ _ _ hi]
    exact hw _ (SimpleGraph.mem_edgeFinset.mp hi)
  rw [activity,if_neg he,if_neg hf]
  split <;> positivity

def linkFactor (m : Mode) (r s : ℝ) : ℝ :=
  match m with
  | .zero => 1
  | .fst => r
  | .snd => s
  | .both => r*s

variable {A : Conf V} {B : Conf W}

lemma prod_halves (ha : A ⊆ G.edgeFinset) (hb : B ⊆ H.edgeFinset) :
    ∏ e ∈ halves A B, activity G H z w q x y c e = (∏ e ∈ A, z e) * ∏ e ∈ B, w e := by
  rw [halves,prod_union (disjoint_maps A B),prod_map,prod_map]
  exact congrArg₂ (· * ·) (prod_congr rfl (fun e h => act_l G H z w q x y c e (ha h)))
    (prod_congr rfl (fun e h => act_r G H z w q x y c e (hb h)))

lemma prod_join (m : Mode) (hcd : c ≠ d) (ha : A ⊆ G.edgeFinset) (hb : B ⊆ H.edgeFinset) :
    (∏ e ∈ join m A B c d, activity G H z w q x y c e) =
      q^slots m * linkFactor m x y * ((∏ e ∈ A, z e) * ∏ e ∈ B, w e) := by
  have hdc : link d ∉ insert (link c) (halves A B) := by simp [no_links,hcd.symm]
  cases m <;> simp only [join,full,slots,prod_insert hdc,prod_insert (no_links _ _ _),
    prod_halves G H z w q x y c ha hb,act_link,ite_true,if_neg hcd.symm,linkFactor] <;> ring

lemma wt_join (m : Mode) (hcd : c ≠ d) (ha : A ⊆ G.edgeFinset) (hb : B ⊆ H.edgeFinset) :
    weight q (activity G H z w q x y c) (join m A B c d) =
      weight q z A * weight q w B * linkFactor m x y *
      (1 - (1-q)*active m * hit c.1 d.1 A * hit c.2 d.2 B) := by
  unfold weight
  rw [prod_join G H z w q x y c d m hcd ha hb]
  calc
    _ = (q^componentCount (join m A B c d) * q^slots m) * linkFactor m x y *
        ((∏ e ∈ A, z e) * ∏ e ∈ B, w e) := by ring
    _ = _ := by rw [q_join]; ring

lemma sum_halves (F : Conf (V ⊕ W) → ℝ) :
    (∑ T ∈ (halves G.edgeFinset H.edgeFinset).powerset, F T) =
      ∑ A ∈ G.edgeFinset.powerset, ∑ B ∈ H.edgeFinset.powerset, F (halves A B) := by
  rw [halves,sum_union_ps _ _ (disjoint_maps _ _),sum_map_ps]
  exact sum_congr rfl (fun _ _ => sum_map_ps _ _ _)

lemma sum_join (hcd : c ≠ d) (F : Conf (V ⊕ W) → ℝ) :
    (∑ T ∈ (network G H c d).edgeFinset.powerset, F T) =
      ∑ A ∈ G.edgeFinset.powerset, ∑ B ∈ H.edgeFinset.powerset,
        (F (join .zero A B c d) + F (join .fst A B c d) +
         (F (join .snd A B c d) + F (join .both A B c d))) := by
  have hdc : link d ∉ insert (link c) (halves G.edgeFinset H.edgeFinset) := by
    simp [no_links,hcd.symm]
  rw [edges,full,sum_powerset_insert hdc,sum_powerset_insert (no_links _ _ _),
    sum_powerset_insert (no_links _ _ _)]
  simp only [sum_halves, sum_add_distrib,join,full]

end RC.Bridge
