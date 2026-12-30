import HubBoxTie
import HubBoxPenalty
import HubSingleTest
import HubJointWitness

/-!
Both copies are varied with the same activities. The common link
activity is varied independently of the copies. The cluster weight
never moves and all nonedges are free auxiliary coordinates.
-/

noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Symmetric
open RC.Hub RC.Hub.Single
open RC.Mirror
open RC.Box
variable {V : Type*} [Fintype V]

def pairing (H : SimpleGraph V) (c d : V) (i j : Index (V ⊕ V)) : Prop :=
  (∃ e ∈ H.edgeFinset, i = some (left e) ∧ j = some (right e)) ∨
    (i = some (link c) ∧ j = some (link d))

def admissible (H : SimpleGraph V) (a : Quad V) (q s : ℝ)
    (p : Index (V ⊕ V) → ℝ) : Prop :=
  let G := twin H (a 2) (a 3)
  let b := twinMarks a
  SliceCritical (pairing H (a 2) (a 3)) none q (states G) leftExp rightExp
    (signed (b 0) (b 1) (b 2) (b 3) s) p

def eval (H : SimpleGraph V) (a : Quad V) (q : ℝ) (p : Index (V ⊕ V) → ℝ) : RC.Mirror.Law :=
  let b := twinMarks a
  RC.Mirror.law (twin H (a 2) (a 3)) (RC.Box.activities p) q (b 0) (b 1) (b 2) (b 3)

lemma tied_start (H : SimpleGraph V) (w : Sym2 V → ℝ) (q t : ℝ) (a : Quad V) :
    Tied (pairing H (a 2) (a 3))
      (encode q (RC.Mirror.activities H w q t)) := by
  intro i j h
  rcases h with ⟨e,he,rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [encode,z_left _ _ _ _ _ he,z_right _ _ _ _ _ he]
  simp only [encode,z_link]

lemma tied_representation (H : SimpleGraph V) (a : Quad V) (q : ℝ)
    (p : Index (V ⊕ V) → ℝ) (hq : 0 < q) (hp : Inside p)
    (ht : Tied (pairing H (a 2) (a 3)) p) :
    ∃ w : Sym2 V → ℝ, ∃ t : ℝ, 0 < t ∧ (∀ e ∈ H.edgeSet, 0 < w e) ∧
      ∀ e ∈ (twin H (a 2) (a 3)).edgeSet,
        RC.Box.activities p e = RC.Mirror.activities H w q t e := by
  let z := RC.Box.activities p
  let w := fun e : Sym2 V => z (left e)
  let t := z (link (a 2))/q
  have htq : q*t = z (link (a 2)) := mul_div_cancel₀ _ hq.ne'
  refine ⟨w,t,div_pos (activities_pos hp _) hq,fun e _ => activities_pos hp _,?_⟩
  have hval {i j : Sym2 (V ⊕ V)} (h : pairing H (a 2) (a 3) (some i) (some j)) :
      z i = z j := by
    simp only [z,RC.Box.activities,ht _ _ h]
  intro e he
  have hf := SimpleGraph.mem_edgeFinset.mpr he
  rw [edge_twin] at hf
  rcases mem_insert.mp hf with rfl|hf
  · rw [z_link,htq]
    exact (hval (Or.inr ⟨rfl,rfl⟩)).symm
  rcases mem_insert.mp hf with rfl|hf
  · rw [z_link,htq]
  rcases mem_union.mp hf with hl|hr
  · obtain ⟨f,hmem,hfe⟩ := mem_map.mp hl
    subst e
    rw [z_left H w q t f hmem]
  obtain ⟨f,hmem,hfe⟩ := mem_map.mp hr
  subst e
  rw [z_right H w q t f hmem]
  exact (hval (Or.inl ⟨f,hmem,rfl,rfl⟩)).symm

lemma law_eq_on (G : SimpleGraph V) (z w : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (h : ∀ e ∈ G.edgeSet, z e = w e) :
    RC.Mirror.law G z q (a 0) (a 1) (a 2) (a 3) =
    RC.Mirror.law G w q (a 0) (a 1) (a 2) (a 3) := by
  have he (A : Finset (Sym2 V)) (hA : A ∈ G.edgeFinset.powerset) :
      OMA.S_random_cluster_connectivity_positive_correlation.weight q z A =
      OMA.S_random_cluster_connectivity_positive_correlation.weight q w A := by
    unfold OMA.S_random_cluster_connectivity_positive_correlation.weight
    congr 1
    exact prod_congr rfl fun e he => h e (SimpleGraph.mem_edgeFinset.mp (mem_powerset.mp hA he))
  unfold RC.Mirror.law
  congr 1
  all_goals
    refine sum_congr rfl fun A hA => ?_
    rw [he A hA]

theorem balanced_at (H : SimpleGraph V) (a : Quad V) (q : ℝ)
    (p : Index (V ⊕ V) → ℝ) (hq : 0 < q) (ha : Function.Injective a)
    (hp : Inside p) (ht : Tied (pairing H (a 2) (a 3)) p) :
    (eval H a q p).P = (eval H a q p).S := by
  obtain ⟨w,t,_,_,hw⟩ := tied_representation H a q p hq hp ht
  unfold eval
  have hm := law_eq_on (twin H (a 2) (a 3)) _ _ q (twinMarks a) hw
  rw [hm]
  have h := mirror_law H w q (a 0) (a 1) (a 2) (a 3) t (ha.ne (by decide))
  change (RC.Mirror.law _ _ _ (Sum.inl (a 0)) (Sum.inl (a 1)) (Sum.inr (a 0)) (Sum.inr (a 1))).P =
    (RC.Mirror.law _ _ _ (Sum.inl (a 0)) (Sum.inl (a 1)) (Sum.inr (a 0)) (Sum.inr (a 1))).S
  rw [h]
  simp only [RC.Mirror.Law.double]
  ring

theorem symmetric_minimum (H : SimpleGraph V) (a : Quad V) (q s : ℝ)
    (z : Sym2 (V ⊕ V) → ℝ) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ (twin H (a 2) (a 3)).edgeSet, 0 < z e)
    (hr : Tied (pairing H (a 2) (a 3)) (encode q z))
    (hn : let b := twinMarks a
          allowance (RC.Mirror.law (twin H (a 2) (a 3)) z q (b 0) (b 1) (b 2) (b 3)) s < 0) :
    ∃ p, admissible H a q s p ∧ allowance (eval H a q p) s < 0 := by
  let G := twin H (a 2) (a 3)
  let b := twinMarks a
  let f := signed (b 0) (b 1) (b 2) (b 3) s
  have hi := encode_inside hq hq' z
  have hx : total (states G) leftExp rightExp f (encode q z) < 0 := by
    rw [signed_exact G (b 0) (b 1) (b 2) (b 3) s hi z (fun e he => recover q (hz e he))]
    exact mul_neg_of_pos_of_neg (multiplier_pos hi) hn
  have hpos : ∀ r ∈ states G, ∀ i, 0 < leftExp r i ∧ 0 < rightExp r i := by
    intro r _ i
    cases i <;> simp [leftExp,rightExp]
  obtain ⟨p,hp,hle⟩ := select_slice (pairing H (a 2) (a 3)) none q
    (states G) leftExp rightExp f hpos hi rfl hr hx
  have hb := hle.trans_lt hx
  rw [signed_exact G (b 0) (b 1) (b 2) (b 3) s hp.1 (RC.Box.activities p) (fun _ _ => rfl),hp.2.1] at hb
  exact ⟨p,hp,neg_of_mul_neg_right hb (multiplier_pos hp.1).le⟩

end RC.Symmetric
