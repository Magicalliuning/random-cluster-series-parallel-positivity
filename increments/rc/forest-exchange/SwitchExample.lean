import SwitchCount

/-! A nonnegative coefficient for which every low-degree monochromatic
remainder is negative. The seven-vertex graph is below the nullity
threshold in R2.H1. This does not refute any random-cluster inequality. -/
open Finset
namespace RC.Switch.Example
def es : List (Port (Fin 7)) :=
  [(0,6),(1,6),(2,5),(3,5),(0,4),(1,4),(2,4),(3,4),(5,6)]

def H : Edges (Fin 7) := (es.map edge).toFinset

def avoid (v : Fin 7) (e : Sym2 (Fin 7)) : Bool := decide (v ∉ e)

lemma distinct : (es.map edge).Nodup := by decide +kernel

theorem shape :
    H.card = 2 * Nat.card (Fin 7) - 5 ∧
    s((0 : Fin 7),1) ∉ H ∧ s((2 : Fin 7),3) ∉ H ∧
    (∀ u v, s(u,v) ∈ H → u ≠ v) ∧
    ∀ v : Fin 7, (H.filter fun e => v ∈ e).card =
      if v.val < 4 then 2 else if v = 4 then 4 else 3 := by
  rw [Nat.card_fin]
  decide +kernel

set_option maxHeartbeats 1400000 in
theorem total : coeff H (0,1) (2,3) = 0 := by
  rw [H,coeff_count _ distinct]
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem all_negative (v : Fin 7) (hv : v ≠ 4) :
    restricted H (0,1) (2,3) (avoid v) = -4 := by
  rw [H,restricted_eq _ distinct]
  revert v
  decide +kernel

open scoped Classical in
theorem every_split (v : Fin 7) (hv : v ≠ 4) :
    (∑ F ∈ H.powerset with ∀ e ∈ F, v ∉ e,
      raw (0,1) (2,3) F (H \ F)) = -4 := by
  simpa [restricted,avoid,sum_filter] using all_negative v hv
end RC.Switch.Example
