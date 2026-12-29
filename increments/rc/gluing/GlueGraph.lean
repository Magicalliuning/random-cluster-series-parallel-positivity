import GlueBoundary
import GlueTable

/-! A cut may pass through arbitrarily many vertices. The two edge
sets are disjoint. The marked vertices may be added to both bags. -/
noncomputable section
open Finset Real
open scoped Classical
namespace RC.Glue
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

structure Cut (G : SimpleGraph V) where
  P : Cfg V
  Q : Cfg V
  disjoint : Disjoint P Q
  whole : P ∪ Q = G.edgeFinset
  L : Finset V
  R : Finset V
  left : Inside L P
  right : Inside R Q

def Cut.D (C : Cut G) : Finset V := C.L ∩ C.R

omit [Fintype V] in
def Visible (D : Finset V) (F : Test V) : Prop :=
  ∀ A B, (∀ x ∈ D, ∀ y ∈ D, CE x y A ↔ CE x y B) → (F A ↔ F B)

omit [Fintype V] in
theorem visible_test {a b : V} {D : Finset V} (ha : a ∈ D) (hb : b ∈ D) :
    Visible D (CE a b) := fun _ _ h => h _ ha _ hb

omit [Fintype V] in
theorem Visible.filter {D : Finset V} {P Q : Test V} (hp : Visible D P) (hq : Visible D Q)
    (f : Prop → Prop → Prop) : Visible D (fun A => f (P A) (Q A)) := by
  intro A B h
  exact iff_of_eq (congrArg₂ f (propext (hp _ _ h)) (propext (hq _ _ h)))

abbrev Local (A : Cfg V) := ↥A.powerset
abbrev State (D : Finset V) (A : Cfg V) := ↥(A.powerset.image (clip D))

def state (D : Finset V) (A : Cfg V) (x : Local A) : State D A :=
  ⟨clip D x.val,mem_image_of_mem _ x.property⟩

def piece (A : Cfg V) : Family (Local A) (Sym2 V) where
  useEdge x := inc x.val
  gain x := -(CC x.val : ℝ)

def wholePiece (G : SimpleGraph V) (F : Test V) : Family (↥(keep G F)) (Sym2 V) where
  useEdge x := inc x.val
  gain x := -(CC x.val : ℝ)

namespace Cut
variable (C : Cut G) (F : Test V)

def pass (x : State C.D C.P) (y : State C.D C.Q) := F (x.val ∪ y.val)

def portal : Family (Cells (C.pass F)) (Sym2 V) where
  useEdge _ := 0
  gain z := correction z.val.1.val z.val.2.val

def leftPart (w : ↥(keep G F)) : Local C.P :=
  ⟨w.val ∩ C.P,mem_powerset.mpr inter_subset_right⟩

def rightPart (w : ↥(keep G F)) : Local C.Q :=
  ⟨w.val ∩ C.Q,mem_powerset.mpr inter_subset_right⟩

lemma assemble (w : ↥(keep G F)) :
    (C.leftPart F w).val ∪ (C.rightPart F w).val = w.val := by
  have h := mem_powerset.mp (mem_filter.mp w.property).1
  rw [← C.whole] at h
  change w.val ∩ C.P ∪ w.val ∩ C.Q = w.val
  rw [← inter_union_distrib_left, inter_eq_left.mpr h]

lemma valid_pair (hf : Visible C.D F) (x : Local C.P) (y : Local C.Q) :
    F (x.val ∪ y.val) ↔ C.pass F (state C.D C.P x) (state C.D C.Q y) :=
  hf _ _ (boundary_formula (C.left.weaken (Subset.refl _) (mem_powerset.mp x.property))
    (C.right.weaken (Subset.refl _) (mem_powerset.mp y.property))).2

theorem frame (hf : Visible C.D F) :
    Frame (C.leftPart F) (C.rightPart F) (state C.D C.P) (state C.D C.Q) (C.pass F) := by
  constructor
  · intro w
    apply (C.valid_pair F hf _ _).mp
    rw [C.assemble]
    exact (mem_filter.mp w.property).2
  · intro w z hl hr
    apply Subtype.ext
    rw [← C.assemble F w,← C.assemble F z,hl,hr]
  · intro x y h
    have hx := mem_powerset.mp x.property
    have hy := mem_powerset.mp y.property
    have hk := union_subset_union hx hy
    rw [C.whole] at hk
    refine ⟨⟨x.val ∪ y.val,mem_filter.mpr ⟨mem_powerset.mpr hk,
      (C.valid_pair F hf x y).mpr h⟩⟩,?_,?_⟩
    · apply Subtype.ext
      change (x.val ∪ y.val) ∩ C.P = x.val
      have hd : Disjoint y.val C.P := C.disjoint.symm.mono_left hy
      rw [inter_comm,inter_union_distrib_left,inter_eq_right.mpr hx,
        disjoint_iff_inter_eq_empty.mp hd.symm,union_empty]
    · apply Subtype.ext
      change (x.val ∪ y.val) ∩ C.Q = y.val
      have hd : Disjoint x.val C.Q := C.disjoint.mono_left hx
      rw [inter_comm,inter_union_distrib_left,inter_eq_right.mpr hy,
        disjoint_iff_inter_eq_empty.mp hd.symm,empty_union]

theorem reconstruct (hf : Visible C.D F) :
    tableFamily (C.frame F hf) (piece C.P) (piece C.Q) (C.portal F) = wholePiece G F := by
  have hu : (fun w : ↥(keep G F) =>
        (0 : Sym2 V → ℝ) + inc (C.leftPart F w).val + inc (C.rightPart F w).val) =
      (fun w => inc w.val) := by
    funext w
    have hd := C.disjoint.mono (mem_powerset.mp (C.leftPart F w).property)
      (mem_powerset.mp (C.rightPart F w).property)
    rw [zero_add,← C.assemble F w]
    exact (sum_union hd).symm
  have hg : (fun w : ↥(keep G F) =>
        correction (clip C.D (C.leftPart F w).val) (clip C.D (C.rightPart F w).val) +
          -(CC (C.leftPart F w).val : ℝ) + -(CC (C.rightPart F w).val : ℝ)) =
      (fun w => -(CC w.val : ℝ)) := by
    funext w
    rw [← C.assemble F w]
    exact (correction_exact (C.left.weaken (Subset.refl _) (mem_powerset.mp (C.leftPart F w).property))
      (C.right.weaken (Subset.refl _) (mem_powerset.mp (C.rightPart F w).property))).symm
  exact congrArg₂ (@Family.mk _ _) hu hg

def plan :=
  table (state C.D C.P) (state C.D C.Q) (C.pass F) (piece C.P) (piece C.Q) (C.portal F)

theorem exact_plan (hf : Visible C.D F) : (C.plan F).Exact (wholePiece G F) (C.frame F hf).root := by
  rw [← C.reconstruct F hf]
  exact table_exact (C.frame F hf) _ _ _

end Cut
end RC.Glue
