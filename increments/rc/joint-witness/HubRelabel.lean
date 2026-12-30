import HubSupport

noncomputable section
open Finset
open scoped Classical
namespace RC.Hub.Joint
open RC.Hub.Support
variable {V W : Type*} [Fintype V] [Fintype W]

lemma relabel (e : V ≃ W) (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (hq : 0 < q) :
    (baseLaw (E.image (Sym2.map e)) (z ∘ Sym2.map e.symm) q (e ∘ a)).cov =
      (baseLaw E z q a).cov := by
  have h := shifted_cov e e.injective E (z ∘ Sym2.map e.symm) q a
  have he : (z ∘ Sym2.map e.symm) ∘ Sym2.map e = z := by
    funext i
    induction i using Sym2.ind
    simp
  rw [he,Fintype.card_congr e] at h
  exact mul_left_cancel₀ (by positivity : (q^Fintype.card W)^2 ≠ 0) h

lemma relabel_to (e : V ≃ W) (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (hq : 0 < q) (L : Ed W)
    (hL : ∀ f, f ∈ L ↔ ∃ g ∈ E, Sym2.map e g = f)
    (d : DecidableEq W) :
    (@baseLaw W _ d L (z ∘ Sym2.map e.symm) q (e ∘ a)).cov = (baseLaw E z q a).cov := by
  have hh := relabel e E z q a hq
  have he : ∀ inst : DecidableEq (Sym2 W),
      @Finset.image (Sym2 V) (Sym2 W) inst (Sym2.map e) E = L := by
    intro inst
    ext f
    simp only [mem_image,hL]
  rw [he _] at hh
  have eqd (d₁ d₂ : DecidableEq W) :
      @baseLaw W _ d₁ L (z ∘ Sym2.map e.symm) q (e ∘ a) =
      @baseLaw W _ d₂ L (z ∘ Sym2.map e.symm) q (e ∘ a) := by
    rw [Subsingleton.elim d₁ d₂]
  exact (congrArg Law.cov (eqd d _)).trans hh

end RC.Hub.Joint
