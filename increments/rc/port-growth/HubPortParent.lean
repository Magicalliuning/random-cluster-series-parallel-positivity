import Original
import Mathlib

/-!
The exact open part of the finite-link reduction by Liuning Peng,
Left to Solve #399736. The definition is copied from the merged
reduction at Git blob 57f230b3efd396cef89fd55c118f93279a0a6ae4.
No parent conclusion is imported as a theorem.
-/
namespace OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation

def H2 : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 → ∃ g : ℕ, ∀ N : ℕ, ∃ T : ℕ, N < T ∧
  let t : ℝ := T
  let read := fun (W : Type) (_ : Fintype W) (F : SimpleGraph W) (i j k l : W) =>
    let M := partitionSum F q (fun _ => q * t)
    let X := connectivityEvent i j
    let Y := connectivityEvent k l
    let Z := M (fun _ => True)
    let P := M X
    let S := M Y
    let L := M (fun u => X u ∧ Y u)
    let A := M (fun u => ¬Y u ∧ Y (insert s(i,j) u)) * Z
    (A, A + (1-q) * (P*S - L*Z), P, S)
  ∀ (m : ℕ) (B : SimpleGraph (Fin m)),
  (∀ v, Nat.card {u // B.Adj v u} = 3) →
  (∃ b : Fin m → Bool, ∀ u v, B.Adj u v → b u ≠ b v) →
  (∀ v (p : B.Walk v v), p.IsCycle → g ≤ p.length) →
  ∀ r : ℝ, 1 < r → ∃ n : ℕ, 0 < n ∧
  ∀ (I V : Type) [Fintype I] [fv : Fintype V] (G : SimpleGraph V)
    (i : V → I) (v : V → Fin m) (a b c d : V),
  Fintype.card I = 2^n →
  a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
  (Function.Bijective (fun x => (i x, v x))) →
  (∀ x y, i x = i y → (G.Adj x y ↔ B.Adj (v x) (v y))) →
  (∀ x y, G.Adj x y → i x ≠ i y → v x = v y) →
  (∀ x y w, G.Adj x y → G.Adj x w → i x ≠ i y → i x ≠ i w → y = w) →
  (∀ x y, x ∈ ({a,b,c,d} : Finset V) → G.Adj x y → i x = i y) →
  (∃ A : Finset (Fin m), A.card ≤ 4 ∧ ∀ x y, G.Adj x y → i x ≠ i y → v x ∈ A) →
  (∃ f : V → Bool, ∀ x y, G.Adj x y → f x ≠ f y) →
  i a = i b → i c = i d → i a ≠ i c → v a = v c → v b = v d →
  let x := read V fv G a b c d
  x.2.2.1 = x.2.2.2 → x.2.1 ≤ r^(Fintype.card I) * x.1

end OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1
