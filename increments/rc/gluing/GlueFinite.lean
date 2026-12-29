import Graph

/-! Finite gluing over a shared observation. No independence, full
support, or choice of a prior on the shared state is assumed. -/

noncomputable section
open Finset Real
open scoped Classical
namespace RC.Glue

variable {W X Y S : Type*} [Fintype W] [Fintype X] [Fintype Y] [Fintype S]

def push (f : X → S) (p : X → ℝ) (s : S) : ℝ :=
  ∑ x, if f x = s then p x else 0

lemma integrate (f : X → S) (p : X → ℝ) (a : S → ℝ) :
    ∑ s, push f p s * a s = ∑ x, p x * a (f x) := by
  simp only [push,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

lemma mass_push (f : X → S) (p : X → ℝ) : ∑ s, push f p s = ∑ x, p x := by
  simpa only [mul_one] using integrate f p (fun _ => 1)

lemma push_test {f : X → S} {p : X → ℝ} {r : S → ℝ}
    (h : ∀ a : S → ℝ, ∑ x, p x * a (f x) = ∑ s, r s * a s) :
    push f p = r := by
  funext s
  have hs := h (fun t => if t = s then 1 else 0)
  simpa [mul_ite,push] using hs

lemma successive (f : X → S) (g : S → Y) (p : X → ℝ) :
    push g (push f p) = push (g ∘ f) p := by
  apply push_test
  intro a
  rw [integrate,integrate]
  rfl

omit [Fintype S] in
lemma dominates (f : X → S) {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (x : X) :
    p x ≤ push f p (f x) := by
  let u := fun y => if f y = f x then p y else 0
  have hu (y) (_ : y ∈ univ) : 0 ≤ u y := by unfold u; split <;> simp [hp]
  simpa only [u,if_true,push] using single_le_sum hu (mem_univ x)

lemma law_push (f : X → S) {p : X → ℝ} (hp : p ∈ stdSimplex ℝ X) :
    push f p ∈ stdSimplex ℝ S := by
  constructor
  · intro s
    refine sum_nonneg fun x _ => ?_
    split <;> first | exact hp.1 _ | exact le_rfl
  · exact (mass_push f p).trans hp.2

/-- W is the space of all compatible pairs, with exactly one witness
per pair. Keeping W abstract avoids changing the sample space of a graph. -/
structure Pull (l : W → X) (r : W → Y) (f : X → S) (g : Y → S) : Prop where
  agree : ∀ w, f (l w) = g (r w)
  inj : ∀ a b, l a = l b → r a = r b → a = b
  onto : ∀ x y, f x = g y → ∃ w, l w = x ∧ r w = y

variable {l : W → X} {r : W → Y} {f : X → S} {g : Y → S}

omit [Fintype W] [Fintype X] [Fintype Y] [Fintype S] in
lemma Pull.swap (D : Pull l r f g) : Pull r l g f := by
  refine ⟨fun w => (D.agree w).symm,fun a b h₁ h₂ => D.inj a b h₂ h₁,?_⟩
  intro y x he
  obtain ⟨w,hx,hy⟩ := D.onto x y he.symm
  exact ⟨w,hy,hx⟩

omit [Fintype S] in
lemma Pull.grid (D : Pull l r f g) (A : X → Y → ℝ) :
    ∑ w, A (l w) (r w) =
      ∑ x, ∑ y, if f x = g y then A x y else 0 := by
  let U := univ.filter fun z : X × Y => f z.1 = g z.2
  calc
    _ = ∑ z ∈ U, A z.1 z.2 := by
      refine sum_bij (fun w _ => (l w,r w)) ?_ ?_ ?_ (fun _ _ => rfl)
      · exact fun w _ => mem_filter.mpr ⟨mem_univ _, D.agree w⟩
      · intro a _ b _ h
        exact D.inj a b (Prod.mk.inj h).1 (Prod.mk.inj h).2
      · intro z hz
        obtain ⟨w,hx,hy⟩ := D.onto z.1 z.2 (mem_filter.mp hz).2
        exact ⟨w,mem_univ w,Prod.ext hx hy⟩
    _ = _ := by rw [show U = _ from rfl,sum_filter,Fintype.sum_prod_type]

def bind (l : W → X) (r : W → Y) (f : X → S) (u : X → ℝ) (v : Y → ℝ) (w : W) :=
  u (l w) * v (r w) / push f u (f (l w))

omit [Fintype S] in
lemma Pull.left (D : Pull l r f g) {u : X → ℝ} {v : Y → ℝ}
    (hu : u ∈ stdSimplex ℝ X) (h : push f u = push g v) :
    push l (bind l r f u v) = u := by
  apply push_test
  intro a
  unfold bind
  rw [D.grid (fun x y => u x * v y / push f u (f x) * a x)]
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = u x * push g v (f x) / push f u (f x) * a x := by
      simp only [push,mul_sum,div_eq_mul_inv,sum_mul]
      refine sum_congr rfl fun y _ => ?_
      by_cases he : f x = g y
      · rw [if_pos he,if_pos he.symm]
      · rw [if_neg he,if_neg (Ne.symm he)]
        simp
    _ = _ := by
      rw [← h]
      rcases (hu.1 x).eq_or_lt with hx|hx
      · simp [← hx]
      · have hs := hx.trans_le (dominates f hu.1 x)
        rw [mul_div_cancel_right₀ _ hs.ne']

omit [Fintype S] in
lemma Pull.right (D : Pull l r f g) {u : X → ℝ} {v : Y → ℝ}
    (hv : v ∈ stdSimplex ℝ Y) (h : push f u = push g v) :
    push r (bind l r f u v) = v := by
  have he : bind l r f u v = bind r l g v u := by
    funext w
    simp only [bind,h,D.agree,mul_comm]
  rw [he]
  exact D.swap.left hv h.symm

lemma Pull.law (D : Pull l r f g) {u : X → ℝ} {v : Y → ℝ}
    (hu : u ∈ stdSimplex ℝ X) (hv : v ∈ stdSimplex ℝ Y) (h : push f u = push g v) :
    bind l r f u v ∈ stdSimplex ℝ W := by
  constructor
  · intro w
    exact div_nonneg (mul_nonneg (hu.1 _) (hv.1 _)) ((law_push f hu).1 _)
  · rw [← mass_push l,D.left hu h]
    exact hu.2

lemma Pull.matching (D : Pull l r f g) (p : W → ℝ) :
    push f (push l p) = push g (push r p) := by
  rw [successive,successive,show f ∘ l = g ∘ r from funext D.agree]

end RC.Glue
