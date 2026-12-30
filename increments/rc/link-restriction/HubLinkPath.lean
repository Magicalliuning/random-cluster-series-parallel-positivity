import HubTieTest

/-!
Changing only the two joining edges preserves all paired-coordinate
equalities. The path is explicit, including the damping factors on
auxiliary nonedges.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Symmetric
open RC.Hub RC.Hub.Single RC.Mirror RC.Box
variable {V : Type*}

def links (a : Quad V) : Finset (Sym2 (V ⊕ V)) := {link (a 2),link (a 3)}

def tangent (a : Quad V) : Index (V ⊕ V) → ℝ
  | none => 0
  | some e => if e ∈ links a then 1 else 0

def move (a : Quad V) (p : Index (V ⊕ V) → ℝ) (r : ℝ) := path p (tangent a) r

lemma flow_odds {x : ℝ} (hx : 0 < x ∧ x < 1) (d r : ℝ) :
    flow x d r / (1-flow x d r) = x/(1-x) * Real.exp (d*r) := by
  have h₁ := sub_pos.mpr hx.2
  have h₂ := add_pos h₁ (mul_pos hx.1 (Real.exp_pos (d*r)))
  have h₃ : 0 < 1-flow x d r := sub_pos.mpr (flow_bounds hx d r).2
  apply (div_eq_iff h₃.ne').mpr
  unfold flow
  field_simp
  ring

lemma left_off (a : Quad V) (e : Sym2 V) : left e ∉ links a := by
  induction e using Sym2.ind
  simp [links,link]

lemma right_off (a : Quad V) (e : Sym2 V) : right e ∉ links a := by
  induction e using Sym2.ind
  simp [links,link]

lemma move_off {a : Quad V} {e : Sym2 (V ⊕ V)} (he : e ∉ links a)
    (p : Index (V ⊕ V) → ℝ) (r : ℝ) : move a p r (some e) = p (some e) := by
  simp [move,path,tangent,he,flow]

lemma move_none (a : Quad V) (p : Index (V ⊕ V) → ℝ) (r : ℝ) : move a p r none = p none := by
  simp [move,path,tangent,flow]

lemma move_inside (a : Quad V) {p : Index (V ⊕ V) → ℝ} (hp : Inside p) (r : ℝ) :
    Inside (move a p r) := fun i => flow_bounds (hp i) _ _

lemma move_activity {a : Quad V} {e : Sym2 (V ⊕ V)} (he : e ∈ links a)
    {p : Index (V ⊕ V) → ℝ} (hp : Inside p) (r : ℝ) :
    RC.Box.activities (move a p r) e = RC.Box.activities p e * Real.exp r := by
  simp only [RC.Box.activities,move,path,tangent,if_pos he,flow_odds (hp _),one_mul]

lemma prob_factor {x z : ℝ} (hx : 0 < x ∧ x < 1) (hz : x/(1-x) = z) :
    x*(1-x)^3 = z/(1+z)^4 := by
  subst z
  have h := sub_pos.mpr hx.2
  have h1 : 1+x/(1-x) = 1/(1-x) := by field_simp;ring
  rw [h1]
  field_simp

variable [Fintype V]

lemma tangent_tied (H : SimpleGraph V) (a : Quad V) :
    Tied (pairing H (a 2) (a 3)) (tangent a) := by
  intro i j h
  rcases h with ⟨e,_,rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [tangent,if_neg (left_off a e),if_neg (right_off a e)]
  simp [links,tangent]

def damping (a : Quad V) (p : Index (V ⊕ V) → ℝ) :=
  p none * (1-p none) *
    ∏ e ∈ univ \ links a, p (some e)*(1-p (some e))^3

lemma damping_pos (a : Quad V) {p : Index (V ⊕ V) → ℝ} (hp : Inside p) :
    0 < damping a p := by
  refine mul_pos (mul_pos (hp _).1 (sub_pos.mpr (hp _).2)) ?_
  exact prod_pos fun e _ => mul_pos (hp _).1 (pow_pos (sub_pos.mpr (hp _).2) _)

lemma damping_formula {a : Quad V} (ha : Function.Injective a)
    {p : Index (V ⊕ V) → ℝ} (hp : Inside p) (r z : ℝ)
    (hz : ∀ e ∈ links a, RC.Box.activities (move a p r) e = z) :
    multiplier (move a p r) = damping a p * (z/(1+z)^4)^2 := by
  let f := fun e : Sym2 (V ⊕ V) => move a p r (some e)*(1-move a p r (some e))^3
  have hi := move_inside a hp r
  have he : ∏ e ∈ links a, f e = (z/(1+z)^4)^2 := by
    have hf : ∏ e ∈ links a, f e = ∏ _e ∈ links a, z/(1+z)^4 :=
      prod_congr rfl fun e he => prob_factor (hi (some e)) (hz e he)
    have hne : link (a 2) ≠ link (a 3) := fun h => ha.ne (by decide) (link_inj.mp h)
    rw [hf,prod_const,links,card_insert_of_notMem (by simpa using hne),card_singleton]
  have hf : ∏ e ∈ univ \ links a, f e =
      ∏ e ∈ univ \ links a, p (some e)*(1-p (some e))^3 := by
    refine prod_congr rfl fun e h => ?_
    dsimp only [f]
    rw [move_off (mem_sdiff.mp h).2]
  change move a p r none * (1-move a p r none) * (∏ e, f e) = _
  rw [move_none,← prod_sdiff (f := f) (subset_univ (links a)),hf,he,damping]
  ring

lemma links_member (H : SimpleGraph V) (a : Quad V) (e : Sym2 (V ⊕ V)) (he : e ∈ links a) :
    e ∈ (twin H (a 2) (a 3)).edgeSet := by
  rw [← SimpleGraph.mem_edgeFinset,edge_twin]
  rcases mem_insert.mp he with h|h
  · rw [h];exact mem_insert_of_mem (mem_insert_self _ _)
  rw [mem_singleton.mp h]
  exact mem_insert_self _ _

lemma agrees (H : SimpleGraph V) (a : Quad V) (q t : ℝ)
    (w : Sym2 V → ℝ) {p : Index (V ⊕ V) → ℝ} (hp : Inside p)
    (hw : ∀ e ∈ (twin H (a 2) (a 3)).edgeSet,
        RC.Box.activities p e = RC.Mirror.activities H w q t e) (r : ℝ) :
    (∀ e ∈ links a, RC.Box.activities (move a p r) e = q*(t*Real.exp r)) ∧
    (∀ e ∈ (twin H (a 2) (a 3)).edgeSet, RC.Box.activities (move a p r) e =
      RC.Mirror.activities H w q (t*Real.exp r) e) := by
  have hh : ∀ e ∈ links a, RC.Box.activities (move a p r) e = q*(t*Real.exp r) := by
    intro e he
    rw [move_activity he hp,hw e (links_member H a _ he)]
    rcases mem_insert.mp he with he|he
    · rw [he,z_link,mul_assoc]
    rw [mem_singleton.mp he,z_link,mul_assoc]
  refine ⟨hh,?_⟩
  intro e he
  have hh' := SimpleGraph.mem_edgeFinset.mpr he
  rw [edge_twin] at hh'
  rcases mem_insert.mp hh' with h|h
  · subst e;rw [hh _ (by simp [links]),z_link]
  rcases mem_insert.mp h with h'|h'
  · subst e;rw [hh _ (by simp [links]),z_link]
  rcases mem_union.mp h' with hleft|hright
  · obtain ⟨f,hf,hfe⟩ := mem_map.mp hleft
    subst e
    rw [RC.Box.activities,move_off (left_off _ _)]
    change RC.Box.activities p (left f) = _
    rw [hw _ he,z_left H w q t f hf,z_left H w q _ f hf]
  obtain ⟨f,hf,hfe⟩ := mem_map.mp hright
  subst e
  rw [RC.Box.activities,move_off (right_off _ _)]
  change RC.Box.activities p (right f) = _
  rw [hw _ he,z_right H w q t f hf,z_right H w q _ f hf]

end RC.Symmetric
