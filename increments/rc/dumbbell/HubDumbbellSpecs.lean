import HubDumbbellReflect

/-!
Symbolic `LawSpec` algebra connecting the 20 four-terminal laws (`w00..w15`,
`w03_12`, `w05_10`, `w06_09`, `x03`, `x13`, `x23`, `x0`, `y0`), all 512 dumbbell
laws (`opLaw0`, `opLaw1`), all 22 base nonnegative atoms (10 `Admissible` + 12 `Hub`
seeds), permutation (`permQ`), `q`-shift (`shiftQ`), and homogenization (`homQ`)
to the `eval7` reflection layer.
-/

noncomputable section
open Finset
namespace RC.Hub

/-! ### Part 1: `Q` combinators (`append`, `shiftQ`, `scaleQ`, `permQ`, `homQ`) -/

lemma eval7_nil (t : ℝ) (z : ℕ → ℝ) : eval7 t z [] = 0 := rfl

lemma eval7_cons (t : ℝ) (z : ℕ → ℝ) (a : T) (p : Q) :
    eval7 t z (a :: p) = eval7 t z p + seed7 t z a := rfl

lemma eval7_append (t : ℝ) (z : ℕ → ℝ) (p r : Q) :
    eval7 t z (p ++ r) = eval7 t z p + eval7 t z r := by
  induction p with
  | nil => simp [eval7]
  | cons a p ih =>
    simp only [List.cons_append, eval7_cons, ih]
    ring

def shiftQ (k : ℕ) (p : Q) : Q :=
  p.map fun (h, i, j, w) => (h + k, i, j, w)

lemma eval7_shiftQ (t : ℝ) (z : ℕ → ℝ) (k : ℕ) (p : Q) :
    eval7 t z (shiftQ k p) = t ^ k * eval7 t z p := by
  induction p with
  | nil => simp [shiftQ, eval7]
  | cons a p ih =>
    obtain ⟨h, i, j, w⟩ := a
    simp only [shiftQ, List.map_cons, eval7_cons] at ih ⊢
    rw [ih]
    unfold seed7 deg weight
    rw [pow_add]
    ring

def scaleQ (c : ℕ) (p : Q) : Q :=
  p.map fun (h, i, j, w) => (h, i, j, c * w)

lemma eval7_scaleQ (t : ℝ) (z : ℕ → ℝ) (c : ℕ) (p : Q) :
    eval7 t z (scaleQ c p) = (c : ℝ) * eval7 t z p := by
  induction p with
  | nil => simp [scaleQ, eval7]
  | cons a p ih =>
    obtain ⟨h, i, j, w⟩ := a
    simp only [scaleQ, List.map_cons, eval7_cons] at ih ⊢
    rw [ih]
    unfold seed7 deg weight
    push_cast
    ring

def permQ (pm : List ℕ) (p : Q) : Q :=
  p.map fun (h, i, j, w) => (h, turn pm i, turn pm j, w)

lemma eval7_permQ (t : ℝ) (z : ℕ → ℝ) (pm : List ℕ) (p : Q) :
    eval7 t z (permQ pm p) = eval7 t (permute pm z) p := by
  induction p with
  | nil => simp [permQ, eval7]
  | cons a p ih =>
    obtain ⟨h, i, j, w⟩ := a
    simp only [permQ, List.map_cons, eval7_cons] at ih ⊢
    rw [ih]
    rfl

def homTerm (d : ℕ) (a : T) : Q :=
  (List.range (d - a.1 + 1)).map fun h =>
    (a.1 + h, a.2.1, a.2.2.1, a.2.2.2 * Nat.choose (d - a.1) h)

def homQ (d : ℕ) (p : Q) : Q :=
  p.flatMap (homTerm d)

lemma eval7_homTerm {t : ℝ} (ht : 0 ≤ t) (z : ℕ → ℝ) (d : ℕ) (a : T) (ha : a.1 ≤ d) :
    eval7 t z (homTerm d a) = (1 + t) ^ d * seed7 (t / (1 + t)) z a := by
  obtain ⟨k, i, j, w⟩ := a
  have h1t : (1 : ℝ) + t ≠ 0 := by linarith
  have hsum : ∀ m : ℕ, eval7 t z ((List.range m).map fun h => (k + h, i, j, w * Nat.choose (d - k) h)) =
      (w : ℝ) * t ^ k * z i * z j * (∑ h ∈ range m, (Nat.choose (d - k) h : ℝ) * t ^ h) := by
    intro m
    induction m with
    | zero => simp [eval7]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, eval7_append, ih,
        eval7_cons, eval7_nil, zero_add, sum_range_succ]
      unfold seed7 deg weight
      push_cast
      rw [pow_add]
      ring
  unfold homTerm
  rw [hsum (d - k + 1)]
  have hbin : (∑ h ∈ range (d - k + 1), (Nat.choose (d - k) h : ℝ) * t ^ h) = (1 + t) ^ (d - k) := by
    rw [add_comm (1 : ℝ) t, add_pow]
    refine sum_congr rfl fun h _ => ?_
    simp [mul_comm]
  rw [hbin]
  unfold seed7 deg weight
  rw [div_pow]
  have hpow : (1 + t) ^ d = (1 + t) ^ k * (1 + t) ^ (d - k) := by
    rw [← pow_add, Nat.add_sub_of_le ha]
  rw [hpow]
  dsimp only
  have hdiv : (1 + t) ^ k * (t ^ k / (1 + t) ^ k) = t ^ k :=
    mul_div_cancel₀ _ (pow_ne_zero k h1t)
  calc (w : ℝ) * t ^ k * z i * z j * (1 + t) ^ (d - k)
      = (w : ℝ) * ((1 + t) ^ k * (t ^ k / (1 + t) ^ k)) * z i * z j * (1 + t) ^ (d - k) := by rw [hdiv]
    _ = (1 + t) ^ k * (1 + t) ^ (d - k) * ((w : ℝ) * (t ^ k / (1 + t) ^ k) * z i * z j) := by ring

lemma eval7_homQ {t : ℝ} (ht : 0 ≤ t) (z : ℕ → ℝ) (d : ℕ) (p : Q)
    (hp : p.all (fun a => decide (a.1 ≤ d)) = true) :
    eval7 t z (homQ d p) = (1 + t) ^ d * eval7 (t / (1 + t)) z p := by
  induction p with
  | nil => simp [homQ, eval7]
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    change eval7 t z (homTerm d a ++ homQ d p) = (1 + t) ^ d * (eval7 (t / (1 + t)) z p + seed7 (t / (1 + t)) z a)
    rw [eval7_append, eval7_homTerm ht z d a hp.1, ih hp.2]
    ring

/-! ### Part 2: `LinSpec` and `LawSpec` -/

abbrev LinSpec := List (ℕ × ℕ)

def evalLin (L : LinSpec) (q : ℝ) (z : ℕ → ℝ) : ℝ :=
  L.foldr (fun (k, i) x => x + q ^ k * z i) 0

lemma evalLin_append (A B : LinSpec) (q : ℝ) (z : ℕ → ℝ) :
    evalLin (A ++ B) q z = evalLin A q z + evalLin B q z := by
  induction A with
  | nil => simp [evalLin]
  | cons a A ih =>
    simp only [List.cons_append, evalLin, List.foldr_cons] at ih ⊢
    rw [ih]; ring

def shiftLin (k : ℕ) (L : LinSpec) : LinSpec :=
  L.map fun (h, i) => (h + k, i)

lemma evalLin_shift (k : ℕ) (L : LinSpec) (q : ℝ) (z : ℕ → ℝ) :
    evalLin (shiftLin k L) q z = q ^ k * evalLin L q z := by
  induction L with
  | nil => simp [shiftLin, evalLin]
  | cons a L ih =>
    obtain ⟨h, i⟩ := a
    simp only [shiftLin, List.map_cons, evalLin, List.foldr_cons] at ih ⊢
    rw [ih, pow_add]; ring

def mulLin (A B : LinSpec) : Q :=
  A.flatMap fun (k1, i1) => B.map fun (k2, i2) => (k1 + k2, i1, i2, 1)

private lemma eval7_mulLin_row (k1 i1 : ℕ) (B : LinSpec) (q : ℝ) (z : ℕ → ℝ) :
    eval7 q z (B.map fun (k2, i2) => (k1 + k2, i1, i2, 1)) =
      (q ^ k1 * z i1) * evalLin B q z := by
  induction B with
  | nil => simp [evalLin, eval7]
  | cons b B ihB =>
    obtain ⟨k2, i2⟩ := b
    simp only [List.map_cons, eval7_cons, evalLin, List.foldr_cons] at ihB ⊢
    rw [ihB]
    unfold seed7 deg weight
    rw [pow_add]
    norm_num
    ring

lemma eval7_mulLin (A B : LinSpec) (q : ℝ) (z : ℕ → ℝ) :
    eval7 q z (mulLin A B) = evalLin A q z * evalLin B q z := by
  induction A with
  | nil => simp [mulLin, evalLin, eval7]
  | cons a A ih =>
    obtain ⟨k1, i1⟩ := a
    change eval7 q z ((B.map fun (k2, i2) => (k1 + k2, i1, i2, 1)) ++ mulLin A B) =
      (evalLin A q z + q ^ k1 * z i1) * evalLin B q z
    rw [eval7_append, eval7_mulLin_row, ih]
    ring

structure LawSpec where
  D : LinSpec
  U : LinSpec
  V : LinSpec
  W : LinSpec
  J : LinSpec

def evalLawSpec (S : LawSpec) (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨evalLin S.D q z, evalLin S.U q z, evalLin S.V q z, evalLin S.W q z, evalLin S.J q z⟩

def LawSpec.shift (k : ℕ) (S : LawSpec) : LawSpec :=
  ⟨shiftLin k S.D, shiftLin k S.U, shiftLin k S.V, shiftLin k S.W, shiftLin k S.J⟩

lemma evalLawSpec_shift (k : ℕ) (S : LawSpec) (q : ℝ) (z : ℕ → ℝ) :
    evalLawSpec (S.shift k) q z = (evalLawSpec S q z).scale (q ^ k) := by
  simp only [evalLawSpec, LawSpec.shift, Law.scale, evalLin_shift]

def phiSpec (S₁ S₂ : LawSpec) : Q × Q :=
  (mulLin S₁.D S₂.W ++ mulLin S₂.D S₁.W,
   mulLin S₁.U S₂.V ++ mulLin S₂.U S₁.V)

lemma eval7_phiSpec (S₁ S₂ : LawSpec) (q : ℝ) (z : ℕ → ℝ) :
    eval7 q z (phiSpec S₁ S₂).1 - eval7 q z (phiSpec S₁ S₂).2 =
      phi (evalLawSpec S₁ q z) (evalLawSpec S₂ q z) := by
  simp only [phiSpec, eval7_append, eval7_mulLin, phi, evalLawSpec]
  ring

def covSpec (S : LawSpec) : Q × Q :=
  (mulLin S.D S.W, mulLin S.U S.V)

lemma eval7_covSpec (S : LawSpec) (q : ℝ) (z : ℕ → ℝ) :
    eval7 q z (covSpec S).1 - eval7 q z (covSpec S).2 = (evalLawSpec S q z).cov := by
  simp only [covSpec, eval7_mulLin, Law.cov, evalLawSpec]

def upperSpec (S : LawSpec) : Q × Q :=
  let Zs := S.D ++ S.U ++ S.V ++ S.W
  (mulLin S.J Zs ++ mulLin S.U S.V ++ shiftQ 1 (mulLin S.D S.W),
   mulLin S.D S.W ++ shiftQ 1 (mulLin S.U S.V))

lemma eval7_upperSpec (S : LawSpec) (q : ℝ) (z : ℕ → ℝ) :
    eval7 q z (upperSpec S).1 - eval7 q z (upperSpec S).2 = (evalLawSpec S q z).upper q := by
  simp only [upperSpec, eval7_append, eval7_shiftQ, eval7_mulLin, evalLin_append,
    Law.upper, Law.cov, evalLawSpec, pow_one]
  ring

def fstLowerSpec (S : LawSpec) : Q × Q :=
  (mulLin S.D S.W, mulLin S.U S.V ++ mulLin (S.W ++ S.U) S.J)

lemma eval7_fstLowerSpec (S : LawSpec) (q : ℝ) (z : ℕ → ℝ) :
    eval7 q z (fstLowerSpec S).1 - eval7 q z (fstLowerSpec S).2 = (evalLawSpec S q z).fstLower := by
  simp only [fstLowerSpec, eval7_append, eval7_mulLin, evalLin_append,
    Law.fstLower, Law.cov, evalLawSpec]
  ring

def sndLowerSpec (S : LawSpec) : Q × Q :=
  (mulLin S.D S.W, mulLin S.U S.V ++ mulLin (S.W ++ S.V) S.J)

lemma eval7_sndLowerSpec (S : LawSpec) (q : ℝ) (z : ℕ → ℝ) :
    eval7 q z (sndLowerSpec S).1 - eval7 q z (sndLowerSpec S).2 = (evalLawSpec S q z).sndLower := by
  simp only [sndLowerSpec, eval7_append, eval7_mulLin, evalLin_append,
    Law.sndLower, Law.cov, evalLawSpec]
  ring

def addSpec (A B : Q × Q) : Q × Q := (A.1 ++ B.1, A.2 ++ B.2)

lemma eval7_addSpec (A B : Q × Q) (q : ℝ) (z : ℕ → ℝ) :
    eval7 q z (addSpec A B).1 - eval7 q z (addSpec A B).2 =
      (eval7 q z A.1 - eval7 q z A.2) + (eval7 q z B.1 - eval7 q z B.2) := by
  simp only [addSpec, eval7_append]; ring

/-! ### Part 3: The 20 base `LawSpec`s -/

def w00Spec : LawSpec :=
  ⟨[(0,6),(0,7),(0,8),(0,10),(0,11),(0,12),(0,14)],
   [(0,1),(0,2),(0,4)], [(0,5),(0,9),(0,13)], [(0,0),(0,3)], [(0,6),(0,8)]⟩

def w03Spec : LawSpec :=
  ⟨[], [(0,7),(0,10),(0,11),(0,12),(0,14),(1,1),(1,2),(1,4)], [],
   [(0,5),(0,6),(0,8),(0,9),(0,13),(1,0),(1,3)], []⟩

def w05Spec : LawSpec :=
  ⟨[(0,12),(0,14),(1,6),(1,7)], [(0,4),(0,10),(1,1)], [(0,11),(0,13),(1,5)],
   [(0,2),(0,3),(0,8),(0,9),(1,0)], [(0,12),(1,6)]⟩

def w06Spec : LawSpec :=
  ⟨[(0,11),(0,14),(1,8),(1,10)], [(0,4),(0,7),(1,1)], [(0,12),(0,13),(1,9)],
   [(0,2),(0,3),(0,5),(0,6),(1,0)], [(0,11),(1,8)]⟩

def w07Spec : LawSpec :=
  ⟨[], [(0,14),(1,4),(1,7),(1,10),(2,1)], [],
   [(0,11),(0,12),(0,13),(1,2),(1,3),(1,5),(1,6),(1,8),(1,9),(2,0)], []⟩

def w09Spec : LawSpec :=
  ⟨[(0,10),(0,14),(1,8),(1,11)], [(0,4),(0,12),(1,2)], [(0,7),(0,13),(1,5)],
   [(0,1),(0,3),(0,6),(0,9),(1,0)], [(0,10),(1,8)]⟩

def w10Spec : LawSpec :=
  ⟨[(0,7),(0,14),(1,6),(1,12)], [(0,4),(0,11),(1,2)], [(0,10),(0,13),(1,9)],
   [(0,1),(0,3),(0,5),(0,8),(1,0)], [(0,7),(1,6)]⟩

def w11Spec : LawSpec :=
  ⟨[], [(0,14),(1,4),(1,11),(1,12),(2,2)], [],
   [(0,7),(0,10),(0,13),(1,1),(1,3),(1,5),(1,6),(1,8),(1,9),(2,0)], []⟩

def w12Spec : LawSpec :=
  ⟨[], [], [(0,7),(0,10),(0,11),(0,12),(0,14),(1,5),(1,9),(1,13)],
   [(0,1),(0,2),(0,4),(0,6),(0,8),(1,0),(1,3)], []⟩

def w13Spec : LawSpec :=
  ⟨[], [], [(0,14),(1,7),(1,11),(1,13),(2,5)],
   [(0,4),(0,10),(0,12),(1,1),(1,2),(1,3),(1,6),(1,8),(1,9),(2,0)], []⟩

def w14Spec : LawSpec :=
  ⟨[], [], [(0,14),(1,10),(1,12),(1,13),(2,9)],
   [(0,4),(0,7),(0,11),(1,1),(1,2),(1,3),(1,5),(1,6),(1,8),(2,0)], []⟩

def w15Spec : LawSpec :=
  ⟨[], [], [],
   [(0,14),(1,4),(1,7),(1,10),(1,11),(1,12),(1,13),(2,1),(2,2),(2,3),(2,5),(2,6),(2,8),(2,9),(3,0)], []⟩

def w03_12Spec : LawSpec :=
  ⟨[], [], [],
   [(0,7),(0,10),(0,11),(0,12),(0,14),(1,1),(1,2),(1,4),(1,5),(1,6),(1,8),(1,9),(1,13),(2,0),(2,3)], []⟩

def w05_10Spec : LawSpec :=
  ⟨[(0,14),(1,7),(1,12),(2,6)], [], [],
   [(0,4),(0,10),(0,11),(0,13),(1,1),(1,2),(1,3),(1,5),(1,8),(1,9),(2,0)],
   [(0,14),(1,7),(1,12),(2,6)]⟩

def w06_09Spec : LawSpec :=
  ⟨[(0,14),(1,10),(1,11),(2,8)], [], [],
   [(0,4),(0,7),(0,12),(0,13),(1,1),(1,2),(1,3),(1,5),(1,6),(1,9),(2,0)],
   [(0,14),(1,10),(1,11),(2,8)]⟩

def x03Spec : LawSpec :=
  ⟨[(0,10),(0,14),(1,8),(1,11)], [(0,4),(0,12),(1,2)], [(0,7),(0,13),(1,5)],
   [(0,1),(0,3),(0,6),(0,9),(1,0)], [(0,10),(1,8)]⟩

def x13Spec : LawSpec :=
  ⟨[(0,10),(0,13),(0,14),(1,9),(1,12)], [(0,4),(0,11),(1,2)], [(0,7),(1,6)],
   [(0,1),(0,3),(0,5),(0,8),(1,0)], [(0,10),(0,13),(1,9)]⟩

def x23Spec : LawSpec :=
  ⟨[(0,10),(0,12),(0,14),(1,9),(1,13)], [(0,4),(1,3)], [(0,7),(0,11),(1,5)],
   [(0,1),(0,2),(0,6),(0,8),(1,0)], [(0,10),(0,12),(1,9)]⟩

def x0Spec : LawSpec :=
  ⟨[(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14)],
   [(0,2),(0,3),(0,4)], [(0,5),(0,6),(0,7)], [(0,0),(0,1)], [(0,8),(0,9),(0,10)]⟩

def y0Spec : LawSpec :=
  ⟨[(0,3),(0,4),(0,9),(0,10),(0,12),(0,13),(0,14)],
   [(0,1),(0,6),(0,7)], [(0,2),(0,8),(0,11)], [(0,0),(0,5)], [(0,3),(0,9),(0,13)]⟩

lemma eval_w00Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec w00Spec q z = w00 q z := by
  apply law_ext <;> simp [evalLawSpec, w00Spec, w00, evalLin] <;> ring
lemma eval_w03Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec w03Spec q z = w03 q z := by
  apply law_ext <;> simp [evalLawSpec, w03Spec, w03, evalLin] <;> ring
lemma eval_w05Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec w05Spec q z = w05 q z := by
  apply law_ext <;> simp [evalLawSpec, w05Spec, w05, evalLin] <;> ring
lemma eval_w06Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec w06Spec q z = w06 q z := by
  apply law_ext <;> simp [evalLawSpec, w06Spec, w06, evalLin] <;> ring
lemma eval_w07Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec w07Spec q z = w07 q z := by
  apply law_ext <;> simp [evalLawSpec, w07Spec, w07, evalLin] <;> ring
lemma eval_w09Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec w09Spec q z = w09 q z := by
  apply law_ext <;> simp [evalLawSpec, w09Spec, w09, evalLin] <;> ring
lemma eval_w10Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec w10Spec q z = w10 q z := by
  apply law_ext <;> simp [evalLawSpec, w10Spec, w10, evalLin] <;> ring
lemma eval_w11Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec w11Spec q z = w11 q z := by
  apply law_ext <;> simp [evalLawSpec, w11Spec, w11, evalLin] <;> ring
lemma eval_w12Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec w12Spec q z = w12 q z := by
  apply law_ext <;> simp [evalLawSpec, w12Spec, w12, evalLin] <;> ring
lemma eval_w13Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec w13Spec q z = w13 q z := by
  apply law_ext <;> simp [evalLawSpec, w13Spec, w13, evalLin] <;> ring
lemma eval_w14Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec w14Spec q z = w14 q z := by
  apply law_ext <;> simp [evalLawSpec, w14Spec, w14, evalLin] <;> ring
lemma eval_w15Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec w15Spec q z = w15 q z := by
  apply law_ext <;> simp [evalLawSpec, w15Spec, w15, evalLin]
  ring
lemma eval_w03_12Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec w03_12Spec q z = w03_12 q z := by
  apply law_ext <;> simp [evalLawSpec, w03_12Spec, w03_12, evalLin]
  ring
lemma eval_w05_10Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec w05_10Spec q z = w05_10 q z := by
  apply law_ext <;> simp [evalLawSpec, w05_10Spec, w05_10, evalLin] <;> ring
lemma eval_w06_09Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec w06_09Spec q z = w06_09 q z := by
  apply law_ext <;> simp [evalLawSpec, w06_09Spec, w06_09, evalLin] <;> ring
lemma eval_x03Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec x03Spec q z = x03 q z := by
  apply law_ext <;> simp [evalLawSpec, x03Spec, x03, evalLin] <;> ring
lemma eval_x13Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec x13Spec q z = x13 q z := by
  apply law_ext <;> simp [evalLawSpec, x13Spec, x13, evalLin] <;> ring
lemma eval_x23Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec x23Spec q z = x23 q z := by
  apply law_ext <;> simp [evalLawSpec, x23Spec, x23, evalLin] <;> ring
lemma eval_x0Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec x0Spec q z = x0 q z := by
  apply law_ext <;> simp [evalLawSpec, x0Spec, x0, evalLin] <;> ring
lemma eval_y0Spec (q : ℝ) (z : ℕ → ℝ) : evalLawSpec y0Spec q z = y0 q z := by
  apply law_ext <;> simp [evalLawSpec, y0Spec, y0, evalLin] <;> ring

def bookSpec : ℕ → LawSpec
  | 3 => w03Spec
  | 5 => w05Spec
  | 6 => w06Spec
  | 7 => w07Spec
  | 9 => w09Spec
  | 10 => w10Spec
  | 11 => w11Spec
  | 12 => w12Spec
  | 13 => w13Spec
  | 14 => w14Spec
  | 15 => w15Spec
  | _ => w00Spec

lemma eval_bookSpec (m : ℕ) (q : ℝ) (z : ℕ → ℝ) : evalLawSpec (bookSpec m) q z = book q z m := by
  match m with
  | 3 => exact eval_w03Spec q z
  | 5 => exact eval_w05Spec q z
  | 6 => exact eval_w06Spec q z
  | 7 => exact eval_w07Spec q z
  | 9 => exact eval_w09Spec q z
  | 10 => exact eval_w10Spec q z
  | 11 => exact eval_w11Spec q z
  | 12 => exact eval_w12Spec q z
  | 13 => exact eval_w13Spec q z
  | 14 => exact eval_w14Spec q z
  | 15 => exact eval_w15Spec q z
  | 0 | 1 | 2 | 4 | 8 | _ + 16 => exact eval_w00Spec q z

def opLaw1Spec (m : ℕ) : LawSpec :=
  let mu := m &&& 15
  let mv := (m >>> 4) &&& 15
  (bookSpec (mu ||| mv)).shift (popcount4 (mu &&& mv))

def opLaw0Spec (m : ℕ) : LawSpec :=
  let mu := m &&& 15
  let mv := (m >>> 4) &&& 15
  let inter := popcount4 (mu &&& mv)
  if inter > 0 then
    (bookSpec (mu ||| mv)).shift (inter - 1)
  else if popcount4 mu ≤ 1 then
    bookSpec mv
  else if popcount4 mv ≤ 1 then
    bookSpec mu
  else if (mu == 3 && mv == 12) || (mu == 12 && mv == 3) then
    w03_12Spec
  else if (mu == 5 && mv == 10) || (mu == 10 && mv == 5) then
    w05_10Spec
  else
    w06_09Spec

lemma eval_opLaw1Spec (m : ℕ) (q : ℝ) (z : ℕ → ℝ) :
    evalLawSpec (opLaw1Spec m) q z = opLaw1 m q z := by
  unfold opLaw1Spec opLaw1
  rw [evalLawSpec_shift, eval_bookSpec]

lemma eval_opLaw0Spec (m : ℕ) (q : ℝ) (z : ℕ → ℝ) :
    evalLawSpec (opLaw0Spec m) q z = opLaw0 m q z := by
  unfold opLaw0Spec opLaw0
  dsimp only
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  split_ifs
  · rw [evalLawSpec_shift, eval_bookSpec]
  · exact eval_bookSpec _ q z
  · exact eval_bookSpec _ q z
  · exact eval_w03_12Spec q z
  · exact eval_w05_10Spec q z
  · exact eval_w06_09Spec q z

/-! ### Part 4: Fiber coefficient for a degree vector `d ∈ {0,1,2}^8` -/

def degPairsAux (d : List ℕ) : List (ℕ × ℕ) :=
  let rec go (idx : ℕ) : List ℕ → List (ℕ × ℕ)
    | [] => [(0, 0)]
    | x :: xs =>
      let rest := go (idx + 1) xs
      let bit := 1 <<< idx
      if x == 0 then rest
      else if x == 2 then rest.map fun (m1, m2) => (m1 ||| bit, m2 ||| bit)
      else (rest.map fun (m1, m2) => (m1 ||| bit, m2)) ++
           (rest.map fun (m1, m2) => (m1, m2 ||| bit))
  go 0 d

def fiberCoeff (d : List ℕ) (q : ℝ) (z : ℕ → ℝ) : ℝ :=
  (degPairsAux d).foldr (fun (m1, m2) acc => acc + phi (opLaw0 m1 q z) (opLaw1 m2 q z)) 0

def fiberSpec (d : List ℕ) : Q × Q :=
  (degPairsAux d).foldr (fun (m1, m2) acc => addSpec acc (phiSpec (opLaw0Spec m1) (opLaw1Spec m2))) ([], [])

lemma eval7_fiberSpec (d : List ℕ) (q : ℝ) (z : ℕ → ℝ) :
    eval7 q z (fiberSpec d).1 - eval7 q z (fiberSpec d).2 = fiberCoeff d q z := by
  unfold fiberSpec fiberCoeff
  induction degPairsAux d with
  | nil => simp [eval7]
  | cons p rest ih =>
    obtain ⟨m1, m2⟩ := p
    simp only [List.foldr_cons]
    rw [eval7_addSpec, ih, eval7_phiSpec, eval_opLaw0Spec, eval_opLaw1Spec]

/-! ### Part 5: All 22 base nonnegative atoms (10 `Admissible` + 12 `Hub` seeds) -/

def baseAtom (id : ℕ) (q : ℝ) (z : ℕ → ℝ) : ℝ :=
  match id with
  | 0  => Law.upper q (x03 q z)
  | 1  => Law.fstLower (x03 q z)
  | 2  => Law.sndLower (x13 q z)
  | 3  => Law.upper q (x23 q z)
  | 4  => Law.fstLower (x23 q z)
  | 5  => Law.upper q (x0 q z)
  | 6  => Law.fstLower (x0 q z)
  | 7  => Law.sndLower (x0 q z)
  | 8  => Law.cov (w00 q z)
  | 9  => Law.upper q (y0 q z)
  | 10 => phi (w00 q z) (w00 q z)
  | 11 => phi (w05 q z) (w05 q z)
  | 12 => phi (w00 q z) (w05 q z)
  | 13 => phi (w00 q z) (w13 q z)
  | 14 => phi (w05 q z) (w13 q z)
  | 15 => phi (w05 q z) (w09 q z) + phi (w00 q z) (w13 q z)
  | 16 => phi (w00 q z) (w03 q z)
  | 17 => phi (w00 q z) (w07 q z) + phi (w03 q z) (w05 q z)
  | 18 => phi (w00 q z) (w15 q z) + phi (w03 q z) (w13 q z) +
          phi (w05 q z) (w11 q z) + phi (w07 q z) (w09 q z)
  | 19 => phi (w05 q z) (w15 q z) + phi (w07 q z) (w13 q z)
  | 20 => fourArm q z
  | 21 => phi (w05 q z) (w06 q z)
  | _  => 0

def baseAtomSpec (id : ℕ) : Q × Q :=
  match id with
  | 0  => upperSpec x03Spec
  | 1  => fstLowerSpec x03Spec
  | 2  => sndLowerSpec x13Spec
  | 3  => upperSpec x23Spec
  | 4  => fstLowerSpec x23Spec
  | 5  => upperSpec x0Spec
  | 6  => fstLowerSpec x0Spec
  | 7  => sndLowerSpec x0Spec
  | 8  => covSpec w00Spec
  | 9  => upperSpec y0Spec
  | 10 => phiSpec w00Spec w00Spec
  | 11 => phiSpec w05Spec w05Spec
  | 12 => phiSpec w00Spec w05Spec
  | 13 => phiSpec w00Spec w13Spec
  | 14 => phiSpec w05Spec w13Spec
  | 15 => addSpec (phiSpec w05Spec w09Spec) (phiSpec w00Spec w13Spec)
  | 16 => phiSpec w00Spec w03Spec
  | 17 => addSpec (phiSpec w00Spec w07Spec) (phiSpec w03Spec w05Spec)
  | 18 => addSpec (addSpec (addSpec (phiSpec w00Spec w15Spec) (phiSpec w03Spec w13Spec))
            (phiSpec w05Spec w11Spec)) (phiSpec w07Spec w09Spec)
  | 19 => addSpec (phiSpec w05Spec w15Spec) (phiSpec w07Spec w13Spec)
  | 20 => addSpec (addSpec (addSpec (addSpec (addSpec (addSpec (addSpec
            (phiSpec w00Spec w15Spec) (phiSpec w00Spec w14Spec))
            (phiSpec w00Spec w13Spec)) (phiSpec w03Spec w12Spec))
            (phiSpec w00Spec w11Spec)) (phiSpec w05Spec w10Spec))
            (phiSpec w06Spec w09Spec)) (phiSpec w07Spec w00Spec)
  | 21 => phiSpec w05Spec w06Spec
  | _  => ([], [])

lemma eval7_baseAtomSpec (id : ℕ) (q : ℝ) (z : ℕ → ℝ) :
    eval7 q z (baseAtomSpec id).1 - eval7 q z (baseAtomSpec id).2 = baseAtom id q z := by
  match id with
  | 0  => simp [baseAtomSpec, baseAtom, eval7_upperSpec, eval_x03Spec]
  | 1  => simp [baseAtomSpec, baseAtom, eval7_fstLowerSpec, eval_x03Spec]
  | 2  => simp [baseAtomSpec, baseAtom, eval7_sndLowerSpec, eval_x13Spec]
  | 3  => simp [baseAtomSpec, baseAtom, eval7_upperSpec, eval_x23Spec]
  | 4  => simp [baseAtomSpec, baseAtom, eval7_fstLowerSpec, eval_x23Spec]
  | 5  => simp [baseAtomSpec, baseAtom, eval7_upperSpec, eval_x0Spec]
  | 6  => simp [baseAtomSpec, baseAtom, eval7_fstLowerSpec, eval_x0Spec]
  | 7  => simp [baseAtomSpec, baseAtom, eval7_sndLowerSpec, eval_x0Spec]
  | 8  => simp [baseAtomSpec, baseAtom, eval7_covSpec, eval_w00Spec]
  | 9  => simp [baseAtomSpec, baseAtom, eval7_upperSpec, eval_y0Spec]
  | 10 => simp [baseAtomSpec, baseAtom, eval7_phiSpec, eval_w00Spec]
  | 11 => simp [baseAtomSpec, baseAtom, eval7_phiSpec, eval_w05Spec]
  | 12 => simp [baseAtomSpec, baseAtom, eval7_phiSpec, eval_w00Spec, eval_w05Spec]
  | 13 => simp [baseAtomSpec, baseAtom, eval7_phiSpec, eval_w00Spec, eval_w13Spec]
  | 14 => simp [baseAtomSpec, baseAtom, eval7_phiSpec, eval_w05Spec, eval_w13Spec]
  | 15 => simp [baseAtomSpec, baseAtom, eval7_addSpec, eval7_phiSpec, eval_w05Spec, eval_w09Spec, eval_w00Spec, eval_w13Spec]
  | 16 => simp [baseAtomSpec, baseAtom, eval7_phiSpec, eval_w00Spec, eval_w03Spec]
  | 17 => simp [baseAtomSpec, baseAtom, eval7_addSpec, eval7_phiSpec, eval_w00Spec, eval_w07Spec, eval_w03Spec, eval_w05Spec]
  | 18 => simp [baseAtomSpec, baseAtom, eval7_addSpec, eval7_phiSpec, eval_w00Spec, eval_w15Spec, eval_w03Spec, eval_w13Spec, eval_w05Spec, eval_w11Spec, eval_w07Spec, eval_w09Spec]
  | 19 => simp [baseAtomSpec, baseAtom, eval7_addSpec, eval7_phiSpec, eval_w05Spec, eval_w15Spec, eval_w07Spec, eval_w13Spec]
  | 20 => simp [baseAtomSpec, baseAtom, fourArm, eval7_addSpec, eval7_phiSpec, eval_w00Spec, eval_w15Spec, eval_w14Spec, eval_w13Spec, eval_w03Spec, eval_w12Spec, eval_w11Spec, eval_w05Spec, eval_w10Spec, eval_w06Spec, eval_w09Spec, eval_w07Spec]
  | 21 => simp [baseAtomSpec, baseAtom, eval7_phiSpec, eval_w05Spec, eval_w06Spec]
  | _ + 22 => simp [baseAtomSpec, baseAtom, eval7]

lemma baseAtom_nonneg {q : ℝ} {z : ℕ → ℝ} (H : Eligible q z) (id : ℕ) :
    0 ≤ baseAtom id q z := by
  have hadm := H.base
  have hfac := faces H
  have hcos := costs H
  match id with
  | 0  => exact hadm.1
  | 1  => exact hadm.2.1
  | 2  => exact hadm.2.2.1
  | 3  => exact hadm.2.2.2.1
  | 4  => exact hadm.2.2.2.2.1
  | 5  => exact hadm.2.2.2.2.2.1
  | 6  => exact hadm.2.2.2.2.2.2.1
  | 7  => exact hadm.2.2.2.2.2.2.2.1
  | 8  => exact hadm.2.2.2.2.2.2.2.2.1
  | 9  => exact hadm.2.2.2.2.2.2.2.2.2
  | 10 =>
    have h := hfac.ca; change 0 ≤ phi (w00 q z) (w00 q z); unfold phi; unfold Law.cov at h; linarith
  | 11 =>
    have h := hfac.cg; change 0 ≤ phi (w05 q z) (w05 q z); unfold phi; unfold Law.cov at h; linarith
  | 12 => exact hfac.ag
  | 13 => exact hfac.atp
  | 14 => exact hfac.gt
  | 15 => exact hfac.mixed
  | 16 => exact hcos.own
  | 17 => exact hcos.two
  | 18 => exact hcos.three
  | 19 => exact hcos.both
  | 20 => exact fourArm_nonneg H.low H.high H.nn H.sep H.test
  | 21 => exact extra_w05_w06 H
  | _ + 22 => exact le_rfl

def getPerm (pi : ℕ) : List ℕ := perms[pi]?.getD id4

lemma getPerm_mem (pi : ℕ) : getPerm pi ∈ perms := by
  unfold getPerm
  cases h : perms[pi]? with
  | none => decide +kernel
  | some p => exact List.mem_of_getElem? h

lemma rotAtom_nonneg {q : ℝ} {z : ℕ → ℝ} (H : Eligible q z) (id pi : ℕ) :
    0 ≤ baseAtom id q (permute (getPerm pi) z) :=
  baseAtom_nonneg (H.rename (getPerm pi) (getPerm_mem pi)) id

end RC.Hub
