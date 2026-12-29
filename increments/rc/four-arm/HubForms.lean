import HubData

/-!
Four-terminal laws. The variables z 0,...,z 14 are unnormalized masses
of the partitions in lexicographic restricted growth order:
0000 0001 0010 0011 0012 0100 0101 0102 0110 0111 0112 0120 0121 0122 0123.
wIJ uses a bitmask written in decimal, with bit i corresponding to mark i.
All w tables test 01 and 23. x tables test 01 and 02, with the indicated
pair identified when a pair subscript occurs. y0 tests 02 and 03.
Identification has reduced weight multiplier q^(number of extra cycles).

The polarization and the four-arm coefficient follow Lijia Liu,
Connectivity below one: four-arm additions and a forest boundary determinant,
Section 1, equation (1), https://zenodo.org/records/25419275.
-/

noncomputable section
namespace RC.Hub

structure Law where
  D : ℝ
  U : ℝ
  V : ℝ
  W : ℝ
  J : ℝ

def Law.cov (x : Law) := x.D*x.W - x.U*x.V
def Law.upper (q : ℝ) (x : Law) := x.J*(x.D+x.U+x.V+x.W) - (1-q)*x.cov
def Law.fstLower (x : Law) := x.cov - (x.W+x.U)*x.J
def Law.sndLower (x : Law) := x.cov - (x.W+x.V)*x.J
def phi (x y : Law) := x.D*y.W + y.D*x.W - x.U*y.V - y.U*x.V

def permute (p : List ℕ) (z : ℕ → ℝ) (i : ℕ) := z (turn p i)

def w00 (_q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨(((z 6 + z 7) + (z 8 + z 10)) + ((z 11 + z 12) + z 14)),
   ((z 1 + z 2) + z 4),
   ((z 5 + z 9) + z 13),
   (z 0 + z 3),
   (z 6 + z 8)⟩

def w03 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨0,
   (((z 7 + z 10) + z 11) + (z 12 + z 14)) + q * ((z 1 + z 2) + z 4),
   0,
   (((z 5 + z 6) + z 8) + (z 9 + z 13)) + q * (z 0 + z 3),
   0⟩

def w05 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨(z 12 + z 14) + q * (z 6 + z 7),
   (z 4 + z 10) + q * z 1,
   (z 11 + z 13) + q * z 5,
   ((z 2 + z 3) + (z 8 + z 9)) + q * z 0,
   z 12 + q * z 6⟩

def w06 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨(z 11 + z 14) + q * (z 8 + z 10),
   (z 4 + z 7) + q * z 1,
   (z 12 + z 13) + q * z 9,
   ((z 2 + z 3) + (z 5 + z 6)) + q * z 0,
   z 11 + q * z 8⟩

def w07 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨0,
   z 14 + q * ((z 4 + z 7) + z 10) + q^2 * z 1,
   0,
   ((z 11 + z 12) + z 13) + q * (((z 2 + z 3) + z 5) + ((z 6 + z 8) + z 9)) + q^2 * z 0,
   0⟩

def w09 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨(z 10 + z 14) + q * (z 8 + z 11),
   (z 4 + z 12) + q * z 2,
   (z 7 + z 13) + q * z 5,
   ((z 1 + z 3) + (z 6 + z 9)) + q * z 0,
   z 10 + q * z 8⟩

def w10 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨(z 7 + z 14) + q * (z 6 + z 12),
   (z 4 + z 11) + q * z 2,
   (z 10 + z 13) + q * z 9,
   ((z 1 + z 3) + (z 5 + z 8)) + q * z 0,
   z 7 + q * z 6⟩

def w11 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨0,
   z 14 + q * ((z 4 + z 11) + z 12) + q^2 * z 2,
   0,
   ((z 7 + z 10) + z 13) + q * (((z 1 + z 3) + z 5) + ((z 6 + z 8) + z 9)) + q^2 * z 0,
   0⟩

def w12 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨0,
   0,
   (((z 7 + z 10) + z 11) + (z 12 + z 14)) + q * ((z 5 + z 9) + z 13),
   (((z 1 + z 2) + z 4) + (z 6 + z 8)) + q * (z 0 + z 3),
   0⟩

def w13 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨0,
   0,
   z 14 + q * ((z 7 + z 11) + z 13) + q^2 * z 5,
   ((z 4 + z 10) + z 12) + q * (((z 1 + z 2) + z 3) + ((z 6 + z 8) + z 9)) + q^2 * z 0,
   0⟩

def w14 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨0,
   0,
   z 14 + q * ((z 10 + z 12) + z 13) + q^2 * z 9,
   ((z 4 + z 7) + z 11) + q * (((z 1 + z 2) + z 3) + ((z 5 + z 6) + z 8)) + q^2 * z 0,
   0⟩

def w15 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨0,
   0,
   0,
   z 14 + q * (((z 4 + z 7) + z 10) + ((z 11 + z 12) + z 13)) + q^2 * (((z 1 + z 2) + (z 3 + z 5)) + ((z 6 + z 8) + z 9)) + q^3 * z 0,
   0⟩

def x03 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨(z 10 + z 14) + q * (z 8 + z 11),
   (z 4 + z 12) + q * z 2,
   (z 7 + z 13) + q * z 5,
   ((z 1 + z 3) + (z 6 + z 9)) + q * z 0,
   z 10 + q * z 8⟩

def x13 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨((z 10 + z 13) + z 14) + q * (z 9 + z 12),
   (z 4 + z 11) + q * z 2,
   z 7 + q * z 6,
   ((z 1 + z 3) + (z 5 + z 8)) + q * z 0,
   (z 10 + z 13) + q * z 9⟩

def x23 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨((z 10 + z 12) + z 14) + q * (z 9 + z 13),
   z 4 + q * z 3,
   (z 7 + z 11) + q * z 5,
   ((z 1 + z 2) + (z 6 + z 8)) + q * z 0,
   (z 10 + z 12) + q * z 9⟩

def x0 (_q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨(((z 8 + z 9) + (z 10 + z 11)) + ((z 12 + z 13) + z 14)),
   ((z 2 + z 3) + z 4),
   ((z 5 + z 6) + z 7),
   (z 0 + z 1),
   ((z 8 + z 9) + z 10)⟩

def y0 (_q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨(((z 3 + z 4) + (z 9 + z 10)) + ((z 12 + z 13) + z 14)),
   ((z 1 + z 6) + z 7),
   ((z 2 + z 8) + z 11),
   (z 0 + z 5),
   ((z 3 + z 9) + z 13)⟩

def fourArm (q : ℝ) (z : ℕ → ℝ) : ℝ :=
  phi (w00 q z) (w15 q z) +
  phi (w00 q z) (w14 q z) +
  phi (w00 q z) (w13 q z) +
  phi (w03 q z) (w12 q z) +
  phi (w00 q z) (w11 q z) +
  phi (w05 q z) (w10 q z) +
  phi (w06 q z) (w09 q z) +
  phi (w07 q z) (w00 q z)

def Admissible (q : ℝ) (z : ℕ → ℝ) : Prop :=
  0 ≤ Law.upper q (x03 q z) ∧
  0 ≤ Law.fstLower (x03 q z) ∧
  0 ≤ Law.sndLower (x13 q z) ∧
  0 ≤ Law.upper q (x23 q z) ∧
  0 ≤ Law.fstLower (x23 q z) ∧
  0 ≤ Law.upper q (x0 q z) ∧
  0 ≤ Law.fstLower (x0 q z) ∧
  0 ≤ Law.sndLower (x0 q z) ∧
  0 ≤ Law.cov (w00 q z) ∧
  0 ≤ Law.upper q (y0 q z)

end RC.Hub
