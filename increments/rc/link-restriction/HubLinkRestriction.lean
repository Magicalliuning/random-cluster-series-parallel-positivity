import HubLinkScalar
import HubLinkPath

/-!
Passing from stationarity of the finite signed sum to a scalar
equation on the two identical links. Auxiliary nonedges never change.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Symmetric
open RC.Hub RC.Hub.Single RC.Mirror RC.Box
variable {V : Type*} [Fintype V]

def weighted (H : SimpleGraph V) (a : Quad V) (s : ℝ) (p : Index (V ⊕ V) → ℝ) :=
  let G := twin H (a 2) (a 3)
  let b := twinMarks a
  total (states G) leftExp rightExp (signed (b 0) (b 1) (b 2) (b 3) s) p

lemma formula (H : SimpleGraph V) (a : Quad V) (q s t : ℝ)
    (w : Sym2 V → ℝ) {p : Index (V ⊕ V) → ℝ}
    (ha : Function.Injective a)
    (hp : Inside p) (hf : p none = q)
    (hw : ∀ e ∈ (twin H (a 2) (a 3)).edgeSet,
       RC.Box.activities p e = RC.Mirror.activities H w q t e) (r : ℝ) :
    (1-q) * weighted H a s (move a p r) =
      (damping a p * q^2) * objective (RC.Mirror.law H w q (a 0) (a 1) (a 2) (a 3))
        q s (t*Real.exp r) := by
  let G := twin H (a 2) (a 3)
  let b := twinMarks a
  let u := RC.Mirror.law H w q (a 0) (a 1) (a 2) (a 3)
  let x := t*Real.exp r
  obtain ⟨hx,he⟩ := agrees H a q t w hp hw r
  have hval : weighted H a s (move a p r) =
      multiplier (move a p r) * allowance (u.double q x) s := by
    have hd := signed_exact G (b 0) (b 1) (b 2) (b 3) s (move_inside a hp r)
      (RC.Mirror.activities H w q x) he
    rw [move_none,hf] at hd
    change _ = multiplier _ * allowance (RC.Mirror.law (twin H (a 2) (a 3))
      (RC.Mirror.activities H w q x) q (Sum.inl (a 0)) (Sum.inl (a 1))
        (Sum.inr (a 0)) (Sum.inr (a 1))) s at hd
    rw [mirror_law H w q _ _ _ _ _ (ha.ne (by decide))] at hd
    exact hd
  rw [hval,damping_formula ha hp r (q*x) hx,mul_left_comm (1-q),objective_identity]
  change _ = damping a p * q^2 * objective u q s x
  rw [objective,div_pow,← pow_mul]
  ring

lemma zero_along {H : SimpleGraph V} {a : Quad V} {q s : ℝ} {p : Index (V ⊕ V) → ℝ}
    (h : admissible H a q s p) :
    HasDerivAt (fun r => weighted H a s (move a p r)) 0 0 := by
  let G := twin H (a 2) (a 3)
  let b := twinMarks a
  have ht := h.2.2.2 _ rfl (tangent_tied H a)
  have hd := path_deriv (states G) leftExp rightExp (signed (b 0) (b 1) (b 2) (b 3) s)
    h.1 (tangent a) 0
  rw [path_zero] at hd
  exact hd.congr_deriv ht.1

lemma scalar_zero {H : SimpleGraph V} {a : Quad V} {q s t : ℝ} {p : Index (V ⊕ V) → ℝ}
    (ha : Function.Injective a) (hq : 0 < q) (ht : 0 < t)
    (h : admissible H a q s p)
    (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ (twin H (a 2) (a 3)).edgeSet,
       RC.Box.activities p e = RC.Mirror.activities H w q t e) :
    HasDerivAt (objective (RC.Mirror.law H w q (a 0) (a 1) (a 2) (a 3)) q s) 0 t := by
  let u := RC.Mirror.law H w q (a 0) (a 1) (a 2) (a 3)
  have heq : (fun r => (1-q)*weighted H a s (move a p r)) =
      (fun r => damping a p * q^2 * objective u q s (t*Real.exp r)) :=
    funext (formula H a q s t w ha h.1 h.2.1 hw)
  have hid := (zero_along h).const_mul (1-q)
  rw [heq,mul_zero] at hid
  have htime : HasDerivAt (fun r => t*Real.exp r) t 0 := by
    simpa only [Real.exp_zero,mul_one] using (Real.hasDerivAt_exp (0:ℝ)).const_mul t
  have hx := link_derivative u q s t hq ht
  have hz := (hx.comp_of_eq (0:ℝ) htime (by simp)).const_mul (damping a p*q^2)
  have hh := hz.unique hid
  have hd := mul_pos (damping_pos a h.1) (pow_pos hq 2)
  exact hx.congr_deriv ((mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hd.ne')).resolve_right ht.ne')

theorem link_strict {H : SimpleGraph V} {a : Quad V} {q s : ℝ} {p : Index (V ⊕ V) → ℝ}
    (hq : 0 < q) (hq' : q < 1) (hs : 0 ≤ s)
    (hc : Candidate H a q s p) (hn : allowance (eval H a q p) s < 0) :
    2 < RC.Box.activities p (link (a 2)) ∧ 2 < RC.Box.activities p (link (a 3)) := by
  have ha := hc.1.distinct
  have h := hc.2.2.2.2.1
  obtain ⟨w,t,ht,_,hw⟩ := tied_representation H a q p hq h.1 h.2.2.1
  have hz := scalar_zero ha hq ht h w hw
  let u := RC.Mirror.law H w q (a 0) (a 1) (a 2) (a 3)
  have he : eval H a q p = u.double q t :=
    (law_eq_on _ _ _ _ (twinMarks a) hw).trans
      (mirror_law H w q _ _ _ _ t (ha.ne (by decide)))
  rw [he] at hn
  have ho := (link_barrier hq hq' hs ht hn hz).1
  rw [hw _ (links_member H a _ (by simp [links])),hw _ (links_member H a _ (by simp [links])),
    z_link,z_link]
  exact ⟨ho,ho⟩

end RC.Symmetric
