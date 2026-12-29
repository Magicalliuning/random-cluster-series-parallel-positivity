import MirrorState
import Mathlib.Data.Finset.Preimage
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Mirror

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (z : Sym2 V → ℝ) (q t : ℝ) (c d : V)

def twin : SimpleGraph (V ⊕ V) := spanningGraph (full G.edgeFinset G.edgeFinset c d)

def activities (e : Sym2 (V ⊕ V)) : ℝ :=
  if e ∈ halves G.edgeFinset G.edgeFinset then z (e.map (Sum.elim id id)) else q*t

lemma edge_twin : (twin G c d).edgeFinset = full G.edgeFinset G.edgeFinset c d := by
  ext e
  rw [SimpleGraph.mem_edgeFinset,twin,spanningGraph,SimpleGraph.edgeSet_fromEdgeSet,
      Set.mem_sdiff,mem_coe,Sym2.mem_diagSet]
  refine and_iff_left_of_imp ?_
  intro he
  rcases mem_insert.mp he with rfl|he
  · simp [link]
  rcases mem_insert.mp he with rfl|he
  · simp [link]
  rcases mem_union.mp he with h|h <;> obtain ⟨i,hi,rfl⟩ := mem_map.mp h
  · exact fun hd => G.not_isDiag_of_mem_edgeFinset hi ((Sym2.isDiag_map Function.Embedding.inl.injective).mp hd)
  · exact fun hd => G.not_isDiag_of_mem_edgeFinset hi ((Sym2.isDiag_map Function.Embedding.inr.injective).mp hd)

lemma z_left (e : Sym2 V) (he : e ∈ G.edgeFinset) : activities G z q t (left e) = z e := by
  have hl : left e ∈ halves G.edgeFinset G.edgeFinset := mem_union_left _ (mem_map.mpr ⟨e,he,rfl⟩)
  rw [activities, if_pos hl]
  induction e using Sym2.ind; rfl

lemma z_right (e : Sym2 V) (he : e ∈ G.edgeFinset) : activities G z q t (right e) = z e := by
  have hl : right e ∈ halves G.edgeFinset G.edgeFinset := mem_union_right _ (mem_map.mpr ⟨e,he,rfl⟩)
  rw [activities, if_pos hl]
  induction e using Sym2.ind; rfl

lemma z_link (x : V) : activities G z q t (link x) = q*t := by
  rw [activities, if_neg (no_links _ _ _)]

lemma z_pos (hz : ∀ e ∈ G.edgeSet, 0 < z e) (hq : 0 < q) (ht : 0 < t) :
    ∀ e ∈ (twin G c d).edgeSet, 0 < activities G z q t e := by
  intro e _
  by_cases h : e ∈ halves G.edgeFinset G.edgeFinset
  · rcases mem_union.mp h with he|he <;> obtain ⟨i,hi,rfl⟩ := mem_map.mp he
    · rw [z_left _ _ _ _ _ hi]; exact hz i (SimpleGraph.mem_edgeFinset.mp hi)
    · rw [z_right _ _ _ _ _ hi]; exact hz i (SimpleGraph.mem_edgeFinset.mp hi)
  · rw [activities, if_neg h]; exact mul_pos hq ht

lemma prod_halves {A B : Conf V} (ha : A ⊆ G.edgeFinset) (hb : B ⊆ G.edgeFinset) :
    ∏ e ∈ halves A B, activities G z q t e = (∏ e ∈ A, z e) * ∏ e ∈ B, z e := by
  rw [halves,prod_union (disjoint_maps A B),prod_map,prod_map]
  exact congrArg₂ (· * ·) (prod_congr rfl (fun e h => z_left _ _ _ _ e (ha h)))
    (prod_congr rfl (fun e h => z_right _ _ _ _ e (hb h)))

lemma prod_join (m : Mode) (hcd : c ≠ d) {A B : Conf V}
    (ha : A ⊆ G.edgeFinset) (hb : B ⊆ G.edgeFinset) :
    (∏ e ∈ join m A B c d, activities G z q t e) =
      (q*t)^slots m * ((∏ e ∈ A, z e) * ∏ e ∈ B, z e) := by
  have hdc : link d ∉ insert (link c) (halves A B) := by simp [no_links,hcd.symm]
  cases m <;> simp only [join,full,slots,prod_insert hdc,prod_insert (no_links _ _ _),
    prod_halves _ _ _ _ ha hb,z_link,pow_zero,pow_one,one_mul]
  ring

lemma wt_join (m : Mode) (hcd : c ≠ d) {A B : Conf V}
    (ha : A ⊆ G.edgeFinset) (hb : B ⊆ G.edgeFinset) :
    weight q (activities G z q t) (join m A B c d) =
      weight q z A * weight q z B * t^slots m *
      (1 - (1-q)*active m * hit c d A * hit c d B) := by
  unfold weight
  rw [prod_join _ _ _ _ _ _ m hcd ha hb,mul_pow]
  calc
    _ = (q^componentCount (join m A B c d) * q^slots m) * t^slots m *
        ((∏ e ∈ A, z e) * ∏ e ∈ B, z e) := by ring
    _ = _ := by rw [q_join]; ring

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
lemma sum_union_ps (P Q : Finset α) (hd : Disjoint P Q) (F : Finset α → ℝ) :
    (∑ T ∈ (P ∪ Q).powerset, F T) = ∑ R ∈ P.powerset, ∑ S ∈ Q.powerset, F (R ∪ S) := by
  induction P using Finset.induction_on generalizing F with
  | empty => simp
  | @insert e P he ih =>
    have heQ := (disjoint_insert_left.mp hd).1
    have hPQ := (disjoint_insert_left.mp hd).2
    rw [insert_union,sum_powerset_insert (by simp [he,heQ] : e ∉ P ∪ Q),
      sum_powerset_insert he,ih hPQ F]
    have h : (∑ T ∈ (P ∪ Q).powerset, F (insert e T)) =
        ∑ R ∈ P.powerset, ∑ S ∈ Q.powerset, F (insert e (R ∪ S)) := by
      exact ih hPQ (F := fun T => F (insert e T))
    rw [h]
    simp only [insert_union]

omit [DecidableEq α] [DecidableEq β] in
lemma sum_map_ps (P : Finset α) (f : α ↪ β) (F : Finset β → ℝ) :
    (∑ T ∈ (P.map f).powerset, F T) = ∑ A ∈ P.powerset, F (A.map f) := by
  symm
  refine sum_bij (fun A _ => A.map f) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro A ha
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp ha))
  · intro A _ B _ heq; exact map_inj.mp heq
  · intro T hT
    obtain ⟨A,ha,rfl⟩ := subset_map_iff.mp (mem_powerset.mp hT)
    exact ⟨A,mem_powerset.mpr ha,rfl⟩
end

lemma sum_halves (F : Conf (V ⊕ V) → ℝ) :
    (∑ T ∈ (halves G.edgeFinset G.edgeFinset).powerset, F T) =
      ∑ A ∈ G.edgeFinset.powerset, ∑ B ∈ G.edgeFinset.powerset, F (halves A B) := by
  rw [halves,sum_union_ps _ _ (disjoint_maps _ _),sum_map_ps]
  exact sum_congr rfl (fun _ _ => sum_map_ps _ _ _)

lemma sum_join (hcd : c ≠ d) (F : Conf (V ⊕ V) → ℝ) :
    (∑ T ∈ (twin G c d).edgeFinset.powerset, F T) =
      ∑ A ∈ G.edgeFinset.powerset, ∑ B ∈ G.edgeFinset.powerset,
        (F (join .zero A B c d) + F (join .fst A B c d) +
         (F (join .snd A B c d) + F (join .both A B c d))) := by
  have hdc : link d ∉ insert (link c) (halves G.edgeFinset G.edgeFinset) := by
    simp [no_links,hcd.symm]
  rw [edge_twin,full,sum_powerset_insert hdc,sum_powerset_insert (no_links _ _ _),
    sum_powerset_insert (no_links _ _ _)]
  simp only [sum_halves, sum_add_distrib,join,full]
end RC.Mirror
