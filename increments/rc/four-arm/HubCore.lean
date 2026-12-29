import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
namespace RC.Hub
abbrev T := ℕ × ℕ × ℕ × ℕ
abbrev Q := List T
def bits : ℕ := 30
def perms : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [0, 2, 1, 3, 4, 5, 8, 11, 6, 9, 12, 7, 10, 13, 14], [0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14], [0, 2, 1, 3, 4, 9, 6, 12, 8, 5, 11, 10, 7, 13, 14], [0, 5, 9, 3, 13, 1, 6, 7, 8, 2, 11, 10, 12, 4, 14], [0, 5, 9, 3, 13, 2, 8, 11, 6, 1, 7, 12, 10, 4, 14], [0, 9, 5, 3, 13, 1, 8, 10, 6, 2, 12, 7, 11, 4, 14], [0, 9, 5, 3, 13, 2, 6, 12, 8, 1, 10, 11, 7, 4, 14]]
def idx : List ℕ := [24184,5359,9642,43,10,14235,1020,105,2214,21264,203,495,3596,2,0]
def turn (p : List ℕ) (i : ℕ) : ℕ := p[i]?.getD 0
def slot (i : ℕ) : ℕ := idx[i]?.getD 0
def ix (p : List ℕ) (i : ℕ) : ℕ := slot (turn p i)
def limit := 483685
def width := 30231
def chunk (p : List ℕ) (q : Q) (n : ℕ) : ℕ :=
  q.foldr (fun (h,i,j,w) x =>
    let k := h + 5*(ix p i + ix p j)
    if k / width = n then x + (w <<< (bits*(k%width))) else x) 0
def val (p : List ℕ) (q : Q) : ℕ :=
  (List.range 8).foldr (fun n x => (x <<< (bits*width)) + chunk p q n) 0
def bound (q : Q) : ℕ := q.foldr (fun (_,_,_,w) x => x+w) 0
def mask : ℕ := (((1 <<< (bits * limit)) - 1)/((1 <<< bits)-1)) <<< (bits-1)

def row (p : List ℕ) (a : T) := a.1 + 5 * (ix p a.2.1 + ix p a.2.2.1)
def weight (a : T) := a.2.2.2
def deg (a : T) := a.1
def pwr (p : List ℕ) (a : T) := weight a <<< (bits * row p a)

def seed (t : ℝ) (z : ℕ → ℝ) (p : List ℕ) (a : T) : ℝ :=
  (weight a : ℝ) * t^(deg a) * z (turn p a.2.1) * z (turn p a.2.2.1)
def eval (t : ℝ) (z : ℕ → ℝ) (p : List ℕ) (q : Q) :=
  q.foldr (fun a x => x + seed t z p a) 0

def cap (q : Q) : ℕ := q.foldr (fun a x => max (deg a) x) 0
def pick (a : Bool) (v : Q × Q × Q) : Q :=
  if a then v.2.1 else v.2.2

abbrev Bundle := List (Q × Q × Q)
def expand (a : Bool) (U : Bundle) (p : List ℕ) : ℕ :=
  U.foldr (fun i x => x + val p i.1 * val p (pick a i)) 0
def size (a : Bool) (U : Bundle) : ℕ :=
  U.foldr (fun i x => x + bound i.1 * bound (pick a i)) 0
def big (a : Bool) (U : Bundle) : ℕ :=
  perms.foldr (fun p x => x + expand a U p) 0
def side (t : ℝ) (z : ℕ → ℝ) (a : Bool) (U : Bundle) (p : List ℕ) :=
  U.foldr (fun i x => x + eval t z p i.1 * eval t z p (pick a i)) 0
def total (t : ℝ) (z : ℕ → ℝ) (a : Bool) (U : Bundle) :=
  perms.foldr (fun p x => x + side t z a U p) 0

end RC.Hub
