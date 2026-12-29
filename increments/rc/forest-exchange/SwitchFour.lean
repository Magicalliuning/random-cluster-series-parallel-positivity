import SwitchFlow
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open Finset
open scoped Classical
namespace RC.Switch
variable {V : Type*} {k l : ℕ} [Finite V]

lemma vol_permute (F : Edges V) (P Z : Ports V k) (σ : Equiv.Perm (Fin k)) :
    vol F P (Z ∘ σ) = (Equiv.Perm.sign σ : ℤ) * vol F P Z := by
  by_cases hp : Completes F P
  · simp only [vol,if_pos hp]
    exact Matrix.det_permute' σ (response F P Z)
  · simp [vol,hp]

lemma vol_swap2 (F : Edges V) (Z : Ports V 2) (x y : Port V) :
    vol F ![y,x] Z = -vol F ![x,y] Z := by
  have he : ![y,x] = ![x,y] ∘ Equiv.swap (0:Fin 2) 1 := by
    ext i <;> fin_cases i <;> rfl
  rw [vol_comm,he,vol_permute,Equiv.Perm.sign_swap (by decide),vol_comm F Z]
  simp

lemma vol_swap4 (F : Edges V) (Z : Ports V 4) (x y u v : Port V) :
    vol F ![y,x,u,v] Z = -vol F ![x,y,u,v] Z := by
  have he : ![y,x,u,v] = ![x,y,u,v] ∘ Equiv.swap (0:Fin 4) 1 := by
    ext i <;> fin_cases i <;> rfl
  rw [vol_comm,he,vol_permute,Equiv.Perm.sign_swap (by decide),vol_comm F Z]
  simp

lemma pair_swap2 (H : Edges V) (Z : Ports V 2) (P W : Ports V l) (x y : Port V) :
    pairing H ![y,x] Z P W = -pairing H ![x,y] Z P W := by
  unfold pairing
  simp only [vol_swap2 (x := x) (y := y),neg_mul,sum_neg_distrib]

lemma pair_swap4 (H : Edges V) (P Q : Ports V k) (Z : Ports V 4) (x y u v : Port V) :
    pairing H P Q ![y,x,u,v] Z = -pairing H P Q ![x,y,u,v] Z := by
  unfold pairing
  simp only [vol_swap4 (x := x) (y := y),mul_neg,sum_neg_distrib]

set_option maxHeartbeats 900000 in
lemma e04 (H : Edges V) (z x y u v a b c : Port V) :
    pairing H ![] ![] ![z,a,b,c] ![x,y,u,v] =
      pairing H ![x] ![z] ![a,b,c] ![y,u,v] -
      pairing H ![y] ![z] ![a,b,c] ![x,u,v] +
      pairing H ![u] ![z] ![a,b,c] ![x,y,v] -
      pairing H ![v] ![z] ![a,b,c] ![x,y,u] := by
  have ht := exchange_identity H (![] : Ports V 0) ![z] ![a,b,c] ![x,y,u,v]
  have h₀ : rest ![z] 0 = ![] := Subsingleton.elim _ _
  have h₁ : rest ![x,y,u,v] 0 = ![y,u,v] := by funext i;fin_cases i <;> rfl
  have h₂ : rest ![x,y,u,v] 1 = ![x,u,v] := by funext i;fin_cases i <;> rfl
  have h₃ : rest ![x,y,u,v] 2 = ![x,y,v] := by funext i;fin_cases i <;> rfl
  have h₄ : rest ![x,y,u,v] 3 = ![x,y,u] := by funext i;fin_cases i <;> rfl
  rw [Fin.sum_univ_one,Fin.sum_univ_four] at ht
  change (-1:ℤ)^0 * pairing H ![] (rest ![z] 0) ![z,a,b,c] ![x,y,u,v] =
    (-1:ℤ)^0 * pairing H ![x] ![z] ![a,b,c] (rest ![x,y,u,v] 0) +
    (-1:ℤ)^1 * pairing H ![y] ![z] ![a,b,c] (rest ![x,y,u,v] 1) +
    (-1:ℤ)^2 * pairing H ![u] ![z] ![a,b,c] (rest ![x,y,u,v] 2) +
    (-1:ℤ)^3 * pairing H ![v] ![z] ![a,b,c] (rest ![x,y,u,v] 3) at ht
  rw [h₀,h₁,h₂,h₃,h₄] at ht
  linarith only [ht]

lemma e13 (H : Edges V) (z x y u v a b c : Port V) :
    pairing H ![z] ![y] ![x,u,v] ![a,b,c] -
    pairing H ![z] ![x] ![y,u,v] ![a,b,c] =
      pairing H ![a,z] ![x,y] ![u,v] ![b,c] -
      pairing H ![b,z] ![x,y] ![u,v] ![a,c] +
      pairing H ![c,z] ![x,y] ![u,v] ![a,b] := by
  have ht := exchange_identity H ![z] ![x,y] ![u,v] ![a,b,c]
  have h₀ : rest ![x,y] 0 = ![y] := by funext i; fin_cases i; rfl
  have h₁ : rest ![x,y] 1 = ![x] := by funext i; fin_cases i; rfl
  have h₂ : rest ![a,b,c] 0 = ![b,c] := by funext i;fin_cases i <;> rfl
  have h₃ : rest ![a,b,c] 1 = ![a,c] := by funext i;fin_cases i <;> rfl
  have h₄ : rest ![a,b,c] 2 = ![a,b] := by funext i;fin_cases i <;> rfl
  rw [Fin.sum_univ_two, Fin.sum_univ_three] at ht
  change (-1:ℤ)^0 * pairing H ![z] (rest ![x,y] 0) ![x,u,v] ![a,b,c] +
    (-1:ℤ)^1 * pairing H ![z] (rest ![x,y] 1) ![y,u,v] ![a,b,c] =
    (-1:ℤ)^0 * pairing H ![a,z] ![x,y] ![u,v] (rest ![a,b,c] 0) +
    (-1:ℤ)^1 * pairing H ![b,z] ![x,y] ![u,v] (rest ![a,b,c] 1) +
    (-1:ℤ)^2 * pairing H ![c,z] ![x,y] ![u,v] (rest ![a,b,c] 2) at ht
  rw [h₀,h₁,h₂,h₃,h₄] at ht
  linarith only [ht]

set_option maxHeartbeats 800000 in
theorem four_identity (H : Edges V) (x y u v : Port V) :
    pairing H ![] ![] ![x,y,u,v] ![x,y,u,v] +
    pairing H ![x,y] ![x,y] ![u,v] ![u,v] =
    pairing H ![x] ![x] ![y,u,v] ![y,u,v] +
    pairing H ![y] ![y] ![x,u,v] ![x,u,v] -
    pairing H ![x] ![y] ![x,u,v] ![y,u,v] -
    pairing H ![y] ![x] ![y,u,v] ![x,u,v] +
    pairing H ![u,v] ![x,y] ![u,v] ![x,y] := by
  have a := e04 H x x y u v y u v
  have b := e04 H y x y u v x u v
  have c := e13 H x x y u v y u v
  have d := e13 H y x y u v x u v
  have e := e13 H u x y u v x y v
  have f := e13 H v x y u v x y u
  rw [pair_swap4 H _ _ _ x y] at b
  rw [pair_swap2 H _ _ _ x y,pair_swap2 H _ _ _ x u,pair_swap2 H _ _ _ x v] at c
  rw [pair_swap2 H _ _ _ y u,pair_swap2 H _ _ _ y v] at d
  rw [pair_swap2 H _ _ _ u v] at e
  linarith only [a,b,c,d,e,f]

end RC.Switch
