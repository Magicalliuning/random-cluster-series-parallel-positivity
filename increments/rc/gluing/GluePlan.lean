import GlueEntropy

/-!
An exact description for composition. A plan carries a boundary law,
all edge-use means, an additive gain, and an attainable entropy. A law
can be replaced with a plan of at least its entropy at the same costs.
In the other direction the entropy printed by a valid plan is attained.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace RC.Glue

structure Plan (I S E : Type*) where
  ok : I → Prop
  state : I → S → ℝ
  uses : I → E → ℝ
  gain : I → ℝ
  ent : I → ℝ

variable {I J S T U E W X Y : Type*}

namespace Plan

def Exact [Fintype W] (P : Plan I S E) (A : Family W E) (s : W → S) : Prop :=
  (∀ p ∈ stdSimplex ℝ W, ∃ i, P.ok i ∧ P.state i = push s p ∧ P.uses i = A.useMean p ∧
    P.gain i = A.gainMean p ∧ entropy p ≤ P.ent i) ∧
  (∀ i, P.ok i → ∃ p ∈ stdSimplex ℝ W, P.state i = push s p ∧ P.uses i = A.useMean p ∧
    P.gain i = A.gainMean p ∧ entropy p = P.ent i)

def leaf [Fintype X] (A : Family X E) (s : X → S) : Plan (X → ℝ) S E where
  ok p := p ∈ stdSimplex ℝ X
  state := push s
  uses := A.useMean
  gain := A.gainMean
  ent := entropy

lemma exact_leaf [Fintype X] (A : Family X E) (s : X → S) :
    (leaf A s).Exact A s :=
  ⟨fun p h => ⟨p,h,rfl,rfl,rfl,le_rfl⟩,fun p h => ⟨p,h,rfl,rfl,rfl,rfl⟩⟩

def Moves (P : Plan I S E) (Q : Plan J T E) : Prop :=
  ∀ i, P.ok i → ∃ j, Q.ok j ∧ P.uses i = Q.uses j ∧ P.gain i ≤ Q.gain j ∧ P.ent i ≤ Q.ent j

/-- Keep the full output law when the plan is part of a larger system. -/
def Preserves (P : Plan I S E) (Q : Plan J S E) : Prop :=
  ∀ i, P.ok i → ∃ j, Q.ok j ∧ P.state i = Q.state j ∧ P.uses i = Q.uses j ∧
    P.gain i ≤ Q.gain j ∧ P.ent i ≤ Q.ent j

theorem transfer_iff [Fintype X] [Fintype Y]
    {P : Plan I S E} {Q : Plan J T E} {A : Family X E} {B : Family Y E} {s : X → S} {t : Y → T}
    (hP : P.Exact A s) (hQ : Q.Exact B t) :
    A.Transfer B ↔ P.Moves Q := by
  constructor
  · intro tr i hi
    obtain ⟨p,hp,_,hp₁,hp₂,hp₃⟩ := hP.2 i hi
    obtain ⟨r,hr,h₁,h₂,h₃⟩ := tr p hp
    obtain ⟨j,hj,_,hr₁,hr₂,hr₃⟩ := hQ.1 r hr
    refine ⟨j,hj,hp₁.trans (h₁.trans hr₁.symm),?_,?_⟩
    · rwa [hp₂,hr₂]
    · rw [← hp₃]
      exact h₃.trans hr₃
  · intro tr p hp
    obtain ⟨i,hi,_,hp₁,hp₂,hp₃⟩ := hP.1 p hp
    obtain ⟨j,hj,h₁,h₂,h₃⟩ := tr i hi
    obtain ⟨r,hr,_,hr₁,hr₂,hr₃⟩ := hQ.2 j hj
    refine ⟨r,hr,hp₁.symm.trans (h₁.trans hr₁),?_,?_⟩
    · rwa [← hp₂,← hr₂]
    · rw [hr₃]
      exact hp₃.trans h₃

def attach [Fintype S] [Fintype T] [Fintype U] (P : Plan I S E) (Q : Plan J T E)
    (f : S → U) (g : T → U) : Plan (I × J) S E where
  ok z := P.ok z.1 ∧ Q.ok z.2 ∧ push f (P.state z.1) = push g (Q.state z.2)
  state z := P.state z.1
  uses z := P.uses z.1 + Q.uses z.2
  gain z := P.gain z.1 + Q.gain z.2
  ent z := P.ent z.1 + Q.ent z.2 - entropy (push f (P.state z.1))

/-- Boundary-preserving comparisons compose over any common interface. -/
theorem Preserves.attach [Fintype S] [Fintype T] [Fintype U]
    {I' J' : Type*} {P : Plan I S E} {P' : Plan I' S E}
    {Q : Plan J T E} {Q' : Plan J' T E}
    (a : P.Preserves P') (b : Q.Preserves Q') (f : S → U) (g : T → U) :
    (P.attach Q f g).Preserves (P'.attach Q' f g) := by
  rintro ⟨i,j⟩ ⟨hi,hj,h⟩
  obtain ⟨i',hi',hs,hu,hg,hh⟩ := a i hi
  obtain ⟨j',hj',ht,hv,hk,hm⟩ := b j hj
  refine ⟨(i',j'),⟨hi',hj',?_⟩,hs,congrArg₂ (· + ·) hu hv,add_le_add hg hk,?_⟩
  · change push f (P'.state i') = push g (Q'.state j')
    rw [← hs,← ht]
    exact h
  · simp only [Plan.attach,hs]
    exact sub_le_sub (add_le_add hh hm) le_rfl
end Plan

def combine (A : Family X E) (B : Family Y E) (l : W → X) (r : W → Y) : Family W E where
  useEdge w := A.useEdge (l w) + B.useEdge (r w)
  gain w := A.gain (l w) + B.gain (r w)

variable [Fintype X] [Fintype Y] [Fintype W]

lemma uses_combine (A : Family X E) (B : Family Y E) (l : W → X) (r : W → Y) (p : W → ℝ) :
    (combine A B l r).useMean p = A.useMean (push l p) + B.useMean (push r p) := by
  funext e
  simp only [Family.useMean,combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Pi.add_apply,mul_add,sum_add_distrib]
  rw [integrate l p (fun x => A.useEdge x e),integrate r p (fun y => B.useEdge y e)]

lemma gain_combine (A : Family X E) (B : Family Y E) (l : W → X) (r : W → Y) (p : W → ℝ) :
    (combine A B l r).gainMean p = A.gainMean (push l p) + B.gainMean (push r p) := by
  simp only [Family.gainMean,combine,mul_add,sum_add_distrib,integrate]

/-- A two-way gluing theorem, including the entropy term for the merge.
The left block remains available for successive attachments. -/
theorem Plan.Exact.attach [Fintype S] [Fintype T] [Fintype U]
    {P : Plan I S E} {Q : Plan J T E} {A : Family X E} {B : Family Y E} {s : X → S} {t : Y → T}
    (hP : P.Exact A s) (hQ : Q.Exact B t)
    (l : W → X) (r : W → Y) (f : S → U) (g : T → U)
    (D : Pull l r (f ∘ s) (g ∘ t)) :
    (P.attach Q f g).Exact (combine A B l r) (s ∘ l) := by
  constructor
  · intro p hp
    obtain ⟨i,hi,hs,hu,hg,hh⟩ := hP.1 _ (law_push l hp)
    obtain ⟨j,hj,ht,hv,hk,hm⟩ := hQ.1 _ (law_push r hp)
    refine ⟨(i,j),⟨hi,hj,?_⟩,?_,?_,?_,?_⟩
    · simp only [hs,ht,successive]
      simpa only [successive,Function.comp_assoc] using D.matching p
    · exact hs.trans (successive _ _ _)
    · simp only [Plan.attach,hu,hv,uses_combine]
    · simp only [Plan.attach,hg,hk,gain_combine]
    · simp only [Plan.attach,hs,successive]
      have hb := D.entropy_bound hp
      simp only [successive] at hb
      exact hb.trans (sub_le_sub (add_le_add hh hm) le_rfl)
  · rintro ⟨i,j⟩ ⟨hi,hj,h⟩
    obtain ⟨u,hu,hs,hx,hg,hh⟩ := hP.2 i hi
    obtain ⟨v,hv,ht,hy,hk,hm⟩ := hQ.2 j hj
    have h' : push (f ∘ s) u = push (g ∘ t) v := by
      rw [← successive,← successive,← hs,← ht]
      exact h
    refine ⟨_,D.law hu hv h',?_,?_,?_,?_⟩
    · rw [← successive,D.left hu h']
      exact hs
    · simp only [Plan.attach,uses_combine,D.left hu h',D.right hv h',hx,hy]
    · simp only [Plan.attach,gain_combine,D.left hu h',D.right hv h',hg,hk]
    · simp only [Plan.attach,D.entropy_bind hu hv h',hs,successive,hh,hm]
end RC.Glue
