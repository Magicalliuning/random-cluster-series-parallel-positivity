import GluePlan

/-!
A joint boundary table connects two otherwise separate pieces. Its law
is allowed to be correlated. The proof uses shared-observation gluing
twice, with the joint table as the root.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace RC.Glue

variable {W X Y S T E : Type*}

abbrev Cells (ok : S → T → Prop) := {z : S × T // ok z.1 z.2}

structure Frame (l : W → X) (r : W → Y) (s : X → S) (t : Y → T) (ok : S → T → Prop) : Prop where
  legal : ∀ w, ok (s (l w)) (t (r w))
  inj : ∀ a b, l a = l b → r a = r b → a = b
  onto : ∀ x y, ok (s x) (t y) → ∃ w, l w = x ∧ r w = y

def first {ok : S → T → Prop} (z : Cells ok) : S := z.val.1
def second {ok : S → T → Prop} (z : Cells ok) : T := z.val.2

variable {l : W → X} {r : W → Y} {s : X → S} {t : Y → T} {ok : S → T → Prop}

def Frame.root (D : Frame l r s t ok) (w : W) : Cells ok :=
  ⟨(s (l w),t (r w)),D.legal w⟩

abbrev LeftView (ok : S → T → Prop) (s : X → S) := {z : Cells ok × X // first z.1 = s z.2}

def viewRoot (z : LeftView ok s) : Cells ok := z.val.1
def viewLeaf (z : LeftView ok s) : X := z.val.2
def Frame.view (D : Frame l r s t ok) (w : W) : LeftView ok s := ⟨(D.root w,l w),rfl⟩

lemma view_pull (ok : S → T → Prop) (s : X → S) :
    Pull (viewRoot (ok:=ok) (s:=s)) viewLeaf (first ∘ id) (id ∘ s) := by
  refine ⟨fun z => z.property,fun _ _ h k => Subtype.ext (Prod.ext h k),?_⟩
  exact fun i x he => ⟨⟨(i,x),he⟩,rfl,rfl⟩

lemma Frame.next_pull (D : Frame l r s t ok) :
    Pull D.view r (second ∘ (id ∘ viewRoot)) (id ∘ t) := by
  refine ⟨fun _ => rfl,fun a b he hr => D.inj a b (congrArg viewLeaf he) hr,?_⟩
  rintro ⟨⟨z,x⟩,hx⟩ y hy
  change first z = s x at hx
  change second z = t y at hy
  have hxy : ok (s x) (t y) := by rw [← hx,← hy]; exact z.property
  obtain ⟨w,hl,hr⟩ := D.onto x y hxy
  refine ⟨w,Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) hl),hr⟩
  · exact (congrArg s hl).trans hx.symm
  · exact (congrArg t hr).trans hy.symm

variable [Fintype X] [Fintype Y] [Fintype S] [Fintype T]

def table (s : X → S) (t : Y → T) (ok : S → T → Prop)
    (L : Family X E) (R : Family Y E) (C : Family (Cells ok) E) :
    Plan (((Cells ok → ℝ) × (X → ℝ)) × (Y → ℝ)) (Cells ok) E :=
  ((Plan.leaf C id).attach (Plan.leaf L s) first id).attach (Plan.leaf R t) second id

def tableFamily (D : Frame l r s t ok) (L : Family X E) (R : Family Y E)
    (C : Family (Cells ok) E) : Family W E where
  useEdge w := C.useEdge (D.root w) + L.useEdge (l w) + R.useEdge (r w)
  gain w := C.gain (D.root w) + L.gain (l w) + R.gain (r w)

theorem table_exact [Fintype W] (D : Frame l r s t ok) (L : Family X E) (R : Family Y E)
    (C : Family (Cells ok) E) :
    (table s t ok L R C).Exact (tableFamily D L R C) D.root := by
  have a := (Plan.exact_leaf C id).attach (Plan.exact_leaf L s)
    viewRoot viewLeaf first id (view_pull ok s)
  exact a.attach (Plan.exact_leaf R t) D.view r second id D.next_pull

@[simp] lemma push_id {A : Type*} [Fintype A] (p : A → ℝ) : push id p = p := by
  funext a
  simp [push]

/-- The three laws are local, local, and joint on allowed pairs.
Only their two boundary marginals have to match. -/
theorem table_ok (L : Family X E) (R : Family Y E)
    (C : Family (Cells ok) E) (s : X → S) (t : Y → T)
    (u : X → ℝ) (v : Y → ℝ) (m : Cells ok → ℝ) :
    (table s t ok L R C).ok ((m,u),v) ↔
      m ∈ stdSimplex ℝ (Cells ok) ∧ u ∈ stdSimplex ℝ X ∧ v ∈ stdSimplex ℝ Y ∧
      push first m = push s u ∧ push second m = push t v := by
  simp only [table,Plan.attach,Plan.leaf,push_id]
  tauto

theorem table_entropy (L : Family X E) (R : Family Y E)
    (C : Family (Cells ok) E) (s : X → S) (t : Y → T)
    (u : X → ℝ) (v : Y → ℝ) (m : Cells ok → ℝ) :
    (table s t ok L R C).ent ((m,u),v) =
      entropy u + entropy v + entropy m - entropy (push first m) - entropy (push second m) := by
  simp only [table,Plan.attach,Plan.leaf,push_id]
  ring

theorem table_uses (L : Family X E) (R : Family Y E)
    (C : Family (Cells ok) E) (s : X → S) (t : Y → T)
    (u : X → ℝ) (v : Y → ℝ) (m : Cells ok → ℝ) :
    (table s t ok L R C).uses ((m,u),v) = C.useMean m + L.useMean u + R.useMean v := rfl

theorem table_gain (L : Family X E) (R : Family Y E)
    (C : Family (Cells ok) E) (s : X → S) (t : Y → T)
    (u : X → ℝ) (v : Y → ℝ) (m : Cells ok → ℝ) :
    (table s t ok L R C).gain ((m,u),v) = C.gainMean m + L.gainMean u + R.gainMean v := rfl

def parallel {I J : Type*} (P : Plan I S E) (Q : Plan J T E) : Plan (I × J) S E :=
  P.attach Q (fun _ => ()) (fun _ => ())

theorem parallel_exact {I J : Type*} {P : Plan I S E} {Q : Plan J T E}
    {A : Family X E} {B : Family Y E}
    (hP : P.Exact A s) (hQ : Q.Exact B t) :
    (parallel P Q).Exact (combine A B Prod.fst Prod.snd) (s ∘ Prod.fst) := by
  apply hP.attach hQ
  exact ⟨fun _ => rfl,fun _ _ h k => Prod.ext h k,fun x y _ => ⟨(x,y),rfl,rfl⟩⟩

end RC.Glue
