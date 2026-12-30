import HubDecode
import HubCopies
import HubAll

/-!
Reflection engines and exact symbolic algebra for the 2-vertex dumbbell crossing
theorem `phi(0123, 0123) ≥ 0` on any `Eligible` four-terminal background.

Provides:
1. A compact 20-bit dense degree-2 polynomial checker (`limit2 = 1575`, `bits20 = 20`)
   verifying all degree-2 polynomial identities and inequalities (`zero`, `raw_pos`,
   `op_peel`, orbit canonicalization, and `extra_w05_w06`) in exact `Nat` arithmetic.
2. A 36-bit stride-7 degree-4 polynomial checker (`limit7 = 677159`, `bits36 = 36`)
   reusing `HubDecode.unpack_eval` to verify all 47 homogenized Bernstein/LP
   `form_certs` in exact `Nat` arithmetic with zero custom axioms.
3. Exact definitions of the 3 disjoint-pair laws (`w03_12`, `w05_10`, `w06_09`)
   and the exact collapse of all 512 dumbbell laws (`opLaw0`, `opLaw1`) into the
   12 `book` laws plus the 3 disjoint-pair laws.
4. `extra_w05_w06`: `0 ≤ phi (w05 q z) (w06 q z)` from `Eligible q z`.
-/

noncomputable section
open Finset
namespace RC.Hub

/-! ### Part 1: Compact 20-bit dense degree-2 reflection engine -/

def bits20 : ℕ := 20
def limit2 : ℕ := 10 * 225  -- 2250 slots: h ∈ [0,9], a,b ∈ [0,14], slot = h + 10*(15*min a b + max a b)
def mask20 : ℕ := (((1 <<< (20 * limit2)) - 1) / ((1 <<< 20) - 1)) <<< 19

def row2 (a : T) : ℕ :=
  a.1 + 10 * (15 * min a.2.1 a.2.2.1 + max a.2.1 a.2.2.1)

def val2 (q : Q) : ℕ :=
  q.foldr (fun a x => x + (weight a <<< (bits20 * row2 a))) 0

def bound2 (q : Q) : ℕ :=
  q.foldr (fun a x => x + weight a) 0

def idxOk (q : Q) : Bool :=
  q.all (fun a => a.2.1 < 15 && a.2.2.1 < 15)

def degOk6 (q : Q) : Bool :=
  q.all (fun a => a.1 ≤ 9)

def seed7 (t : ℝ) (z : ℕ → ℝ) (a : T) : ℝ :=
  (weight a : ℝ) * t ^ (deg a) * z a.2.1 * z a.2.2.1

def eval7 (t : ℝ) (z : ℕ → ℝ) (q : Q) : ℝ :=
  q.foldr (fun a x => x + seed7 t z a) 0

def moment2 (t : ℝ) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  t ^ (i % 10) * z ((i / 10) / 15) * z ((i / 10) % 15)

lemma moment2_nn {t : ℝ} {z : ℕ → ℝ} (ht : 0 ≤ t) (hz : ∀ i, 0 ≤ z i) (i : ℕ) :
    0 ≤ moment2 t z i :=
  mul_nonneg (mul_nonneg (pow_nonneg ht _) (hz _)) (hz _)

lemma row2_lt (a : T) (hd : a.1 ≤ 9) (h1 : a.2.1 < 15) (h2 : a.2.2.1 < 15) :
    row2 a < limit2 := by
  unfold row2 limit2
  have hm1 : min a.2.1 a.2.2.1 < 15 := lt_of_le_of_lt (min_le_left _ _) h1
  have hm2 : max a.2.1 a.2.2.1 < 15 := max_lt h1 h2
  omega

lemma seed7_eq_moment2 (t : ℝ) (z : ℕ → ℝ) (a : T)
    (hd : a.1 ≤ 9) (h1 : a.2.1 < 15) (h2 : a.2.2.1 < 15) :
    (weight a : ℝ) * moment2 t z (row2 a) = seed7 t z a := by
  unfold moment2 row2 seed7 deg
  have hm1 : min a.2.1 a.2.2.1 < 15 := lt_of_le_of_lt (min_le_left _ _) h1
  have hm2 : max a.2.1 a.2.2.1 < 15 := max_lt h1 h2
  have hmod : (a.1 + 10 * (15 * min a.2.1 a.2.2.1 + max a.2.1 a.2.2.1)) % 10 = a.1 := by omega
  have hdiv : (a.1 + 10 * (15 * min a.2.1 a.2.2.1 + max a.2.1 a.2.2.1)) / 10 =
      15 * min a.2.1 a.2.2.1 + max a.2.1 a.2.2.1 := by omega
  have hdiv15 : (15 * min a.2.1 a.2.2.1 + max a.2.1 a.2.2.1) / 15 = min a.2.1 a.2.2.1 := by omega
  have hmod15 : (15 * min a.2.1 a.2.2.1 + max a.2.1 a.2.2.1) % 15 = max a.2.1 a.2.2.1 := by omega
  rw [hmod, hdiv, hdiv15, hmod15]
  have hswap : z (min a.2.1 a.2.2.1) * z (max a.2.1 a.2.2.1) = z a.2.1 * z a.2.2.1 :=
    swap_prod z a.2.1 a.2.2.1
  calc (weight a : ℝ) * (t ^ a.1 * z (min a.2.1 a.2.2.1) * z (max a.2.1 a.2.2.1))
      = (weight a : ℝ) * t ^ a.1 * (z (min a.2.1 a.2.2.1) * z (max a.2.1 a.2.2.1)) := by ring
    _ = (weight a : ℝ) * t ^ a.1 * (z a.2.1 * z a.2.2.1) := by rw [hswap]
    _ = (weight a : ℝ) * t ^ a.1 * z a.2.1 * z a.2.2.1 := by ring

lemma lane_compare_gen {n k : ℕ} (a b : ℕ → ℕ)
    (ha : ∀ i < n, a i < 2 ^ k) (hb : ∀ i < n, b i < 2 ^ k) :
    let B : ℕ := 2 ^ (k + 1)
    let O := 2 ^ k * ((B ^ n - 1) / (B - 1))
    let P := fun f : ℕ → ℕ => ∑ i ∈ range n, f i * B ^ i
    O &&& (O + P a - P b) = O → ∀ i < n, b i ≤ a i := by
  intro B O P h i hi
  have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
  have h1B : 1 < B := by
    unfold B
    have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let c := fun j => 2 ^ k + a j - b j
  have hc : ∀ j < n, c j < 2 ^ (k + 1) := by
    intro j hj
    specialize ha j hj
    unfold c
    omega
  have ho : O = P (fun _ => 2 ^ k) := by
    unfold O P; rw [rep_sum _ _ h1B, mul_sum]
  have hp : O + P a - P b = P c := by
    suffices O + P a = P c + P b by omega
    rw [ho]
    unfold P
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [← add_mul, ← add_mul]
    specialize hb j (mem_range.mp hj)
    apply congrArg (· * B ^ j)
    change 2 ^ k + a j = c j + b j
    unfold c
    omega
  have he := congrArg (fun z : ℕ => z.testBit ((k + 1) * i + k)) h
  change (O &&& (O + P a - P b)).testBit _ = O.testBit _ at he
  rw [hp, ho, Nat.testBit_and] at he
  unfold P B at he
  have hkm : k < k + 1 := by omega
  have hpow_lt : 2 ^ k < 2 ^ (k + 1) := by omega
  rw [chunk_bit _ hc hi hkm,
    chunk_bit _ (fun _ _ => hpow_lt) hi hkm,
    Nat.testBit_two_pow_self, Bool.true_and] at he
  by_contra hn
  have ht : c i < 2 ^ k := by unfold c; omega
  rw [Nat.testBit_lt_two_pow ht] at he
  contradiction

def Realized2 (L : ℕ) (t : ℝ) (z : ℕ → ℝ) (u b : ℕ) (s : ℝ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i < L, f i ≤ b) ∧
    u = ∑ i ∈ range L, f i * (2 ^ bits20) ^ i ∧
    s = ∑ i ∈ range L, (f i : ℝ) * moment2 t z i

lemma empty_realized2 (L : ℕ) (t : ℝ) (z : ℕ → ℝ) : Realized2 L t z 0 0 0 :=
  ⟨fun _ => 0, fun _ _ => le_rfl, by simp, by simp⟩

lemma Realized2.add {L : ℕ} {t : ℝ} {z : ℕ → ℝ} {u v b d : ℕ} {r s : ℝ}
    (h : Realized2 L t z u b r) (h' : Realized2 L t z v d s) :
    Realized2 L t z (u + v) (b + d) (r + s) := by
  obtain ⟨f, hf, h₁, h₂⟩ := h
  obtain ⟨g, hg, h₃, h₄⟩ := h'
  exact ⟨fun i => f i + g i, fun i hi => Nat.add_le_add (hf i hi) (hg i hi),
    by simp only [h₁, h₃, add_mul, sum_add_distrib],
    by simp only [h₂, h₄, Nat.cast_add, add_mul, sum_add_distrib]⟩

lemma val2_realized {L : ℕ} (hL : limit2 ≤ L) (t : ℝ) (z : ℕ → ℝ) (q : Q)
    (hd : degOk6 q = true) (hi : idxOk q = true) :
    Realized2 L t z (val2 q) (bound2 q) (eval7 t z q) := by
  induction q with
  | nil => exact empty_realized2 L t z
  | cons a rest ih =>
    simp only [degOk6, idxOk, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hd hi
    have hrest := ih hd.2 hi.2
    have hrow : row2 a < L := lt_of_lt_of_le (row2_lt a hd.1 hi.1.1 hi.1.2) hL
    have hatom : Realized2 L t z (weight a <<< (bits20 * row2 a)) (weight a) (seed7 t z a) := by
      refine ⟨fun i => if row2 a = i then weight a else 0, fun i _ => by dsimp only; split <;> omega, ?_, ?_⟩
      · simp only [ite_mul, zero_mul, sum_ite_eq, if_pos (mem_range.mpr hrow),
          Nat.shiftLeft_eq, pow_mul]
      · simp only [apply_ite (Nat.cast : ℕ → ℝ), ite_mul, Nat.cast_zero, zero_mul, sum_ite_eq,
          if_pos (mem_range.mpr hrow)]
        exact (seed7_eq_moment2 t z a hd.1 hi.1.1 hi.1.2).symm
    exact hrest.add hatom

private lemma comparison2_aux {L m : ℕ} (hmdef : m = 2 ^ 19 * (((2 ^ 20) ^ L - 1) / (2 ^ 20 - 1)))
    {t : ℝ} {z : ℕ → ℝ} {u v b d : ℕ} {r s : ℝ}
    (hr : Realized2 L t z u b r) (hs : Realized2 L t z v d s)
    (hb1 : b < 2 ^ 19) (hb2 : d < 2 ^ 19)
    (hm : (m + u - v) &&& m = m) (ht : 0 ≤ t) (hz : ∀ i, 0 ≤ z i) :
    s ≤ r := by
  obtain ⟨f, hf, h₁, h₂⟩ := hr
  obtain ⟨g, hg, h₃, h₄⟩ := hs
  have hm' : m &&& (m + u - v) = m := (Nat.and_comm ..).trans hm
  rw [hmdef, h₁, h₃] at hm'
  have h := lane_compare_gen (k := 19) f g
    (fun i hi => lt_of_le_of_lt (hf i hi) hb1)
    (fun i hi => lt_of_le_of_lt (hg i hi) hb2) hm'
  rw [h₂, h₄]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (h i (mem_range.mp hi))) (moment2_nn ht hz i)

private lemma poly2_eq_aux {L m : ℕ} (hmdef : m = 2 ^ 19 * (((2 ^ 20) ^ L - 1) / (2 ^ 20 - 1)))
    {t : ℝ} {z : ℕ → ℝ} {u v b d : ℕ} {r s : ℝ}
    (hr : Realized2 L t z u b r) (hs : Realized2 L t z v d s)
    (hb1 : b < 2 ^ 19) (hb2 : d < 2 ^ 19) (heq : u = v) :
    r = s := by
  obtain ⟨f, hf, h₁, h₂⟩ := hr
  obtain ⟨g, hg, h₃, h₄⟩ := hs
  have hfg : ∀ i < L, f i = g i := by
    have h1 : m &&& (m + u - v) = m := by rw [heq, Nat.add_sub_cancel, Nat.and_self]
    have h2 : m &&& (m + v - u) = m := by rw [heq, Nat.add_sub_cancel, Nat.and_self]
    rw [hmdef, h₁, h₃] at h1 h2
    have hle := lane_compare_gen (k := 19) f g
      (fun i hi => lt_of_le_of_lt (hf i hi) hb1)
      (fun i hi => lt_of_le_of_lt (hg i hi) hb2) h1
    have hge := lane_compare_gen (k := 19) g f
      (fun i hi => lt_of_le_of_lt (hg i hi) hb2)
      (fun i hi => lt_of_le_of_lt (hf i hi) hb1) h2
    intro i hi; exact le_antisymm (hge i hi) (hle i hi)
  rw [h₂, h₄]
  refine sum_congr rfl fun i hi => ?_
  rw [hfg i (mem_range.mp hi)]

lemma mask20_form :
    mask20 = 2 ^ 19 * (((2 ^ 20) ^ limit2 - 1) / (2 ^ 20 - 1)) := by
  have h (n : ℕ) :
      ((((1 : ℕ) <<< (20 * n)) - 1) / ((1 <<< 20) - 1)) <<< 19 =
        2 ^ 19 * (((2 ^ 20) ^ n - 1) / (2 ^ 20 - 1)) := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, pow_mul, mul_comm]
  exact h limit2

theorem comparison2 {t : ℝ} {z : ℕ → ℝ} {p q : Q}
    (hdp : degOk6 p = true) (hip : idxOk p = true)
    (hdq : degOk6 q = true) (hiq : idxOk q = true)
    (hb1 : bound2 p < 2 ^ 19) (hb2 : bound2 q < 2 ^ 19)
    (hm : (mask20 + val2 p - val2 q) &&& mask20 = mask20)
    (ht : 0 ≤ t) (hz : ∀ i, 0 ≤ z i) :
    eval7 t z q ≤ eval7 t z p :=
  comparison2_aux mask20_form (val2_realized le_rfl t z p hdp hip)
    (val2_realized le_rfl t z q hdq hiq) hb1 hb2 hm ht hz

theorem poly2_eq_of_val2 {t : ℝ} {z : ℕ → ℝ} {p q : Q}
    (hdp : degOk6 p = true) (hip : idxOk p = true)
    (hdq : degOk6 q = true) (hiq : idxOk q = true)
    (hb1 : bound2 p < 2 ^ 19) (hb2 : bound2 q < 2 ^ 19)
    (heq : val2 p = val2 q) :
    eval7 t z p = eval7 t z q :=
  poly2_eq_aux mask20_form (val2_realized le_rfl t z p hdp hip)
    (val2_realized le_rfl t z q hdq hiq) hb1 hb2 heq

/-! ### Part 2: 36-bit stride-7 degree-4 reflection engine (for the 47 homogenized form_certs) -/

def bits36 : ℕ := 36
def limit7 : ℕ := 7 * 96737  -- 677159
def width7 : ℕ := 33859      -- 10 * 33859 = 338590 > 6 + 7 * (2 * 24184) = 338582
def mask36 : ℕ := (((1 <<< (36 * limit7)) - 1) / ((1 <<< 36) - 1)) <<< 35

lemma mask36_form :
    mask36 = 2 ^ 35 * (((2 ^ 36) ^ limit7 - 1) / (2 ^ 36 - 1)) := by
  have h (n : ℕ) :
      ((((1 : ℕ) <<< (36 * n)) - 1) / ((1 <<< 36) - 1)) <<< 35 =
        2 ^ 35 * (((2 ^ 36) ^ n - 1) / (2 ^ 36 - 1)) := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, pow_mul, mul_comm]
  exact h limit7

def row7 (a : T) : ℕ := a.1 + 7 * (slot a.2.1 + slot a.2.2.1)

def chunk7 (q : Q) (n : ℕ) : ℕ :=
  q.foldr (fun (h, i, j, w) x =>
    let k := h + 7 * (slot i + slot j)
    if k / width7 = n then x + (w <<< (bits36 * (k % width7))) else x) 0

def val7 (q : Q) : ℕ :=
  (List.range 10).foldr (fun n x => (x <<< (bits36 * width7)) + chunk7 q n) 0

def moment7 (t : ℝ) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  t ^ (i % 7) * unpack z (i / 7)

lemma moment7_nn {t : ℝ} {z : ℕ → ℝ} (ht : 0 ≤ t) (hz : ∀ i, 0 ≤ z i) (i : ℕ) :
    0 ≤ moment7 t z i := by
  unfold moment7 unpack
  dsimp only
  exact mul_nonneg (pow_nonneg ht _)
    (mul_nonneg (mul_nonneg (mul_nonneg (hz _) (hz _)) (hz _)) (hz _))

lemma row7_valid (a : T) (ha : deg a ≤ 6) : row7 a / width7 < 10 := by
  have h1 := slot_valid a.2.1
  have h2 := slot_valid a.2.2.1
  unfold row7 width7; unfold deg at ha; omega

lemma sum_chunk7 (q : Q) :
    val7 q = ∑ i ∈ range 10, chunk7 q i * ((2 ^ bits36) ^ width7) ^ i := by
  rw [← fold_digits]
  unfold val7
  have hh : (fun n x : ℕ => (x <<< (bits36 * width7)) + chunk7 q n) =
      (fun n x : ℕ => chunk7 q n + x * (2 ^ bits36) ^ width7) := by
    funext n x
    rw [Nat.shiftLeft_eq, pow_mul, add_comm]
  rw [hh]

lemma val7_cons (a : T) (q : Q) (ha : deg a ≤ 6) :
    val7 (a :: q) = val7 q + weight a * (2 ^ bits36) ^ row7 a := by
  rw [sum_chunk7, sum_chunk7]
  have hc (i : ℕ) : chunk7 (a :: q) i =
      chunk7 q i + if row7 a / width7 = i
      then weight a * (2 ^ bits36) ^ (row7 a % width7) else 0 := by
    obtain ⟨d, j, k, u⟩ := a
    change (if (d + 7 * (slot j + slot k)) / width7 = i then
      chunk7 q i + (u <<< (bits36 * ((d + 7 * (slot j + slot k)) % width7))) else chunk7 q i) = _
    simp only [row7, weight, Nat.shiftLeft_eq, pow_mul]
    split <;> rename_i h <;> simp only [h, if_true, if_false, add_zero]
  simp only [hc, add_mul, sum_add_distrib, ite_mul, zero_mul]
  rw [sum_ite_eq, if_pos (mem_range.mpr (row7_valid a ha))]
  have hpow : ∀ (B W r : ℕ), B ^ (r % W) * (B ^ W) ^ (r / W) = B ^ r := fun B W r => by
    rw [← pow_mul, ← pow_add, add_comm, Nat.div_add_mod]
  rw [mul_assoc, hpow (2 ^ bits36) width7 (row7 a)]

lemma val7_nil : val7 [] = 0 := by
  rw [sum_chunk7]; simp [chunk7]

lemma two_rows7 (a b : T) (he : deg a + deg b ≤ 6) : row7 a + row7 b < limit7 := by
  have h1 := slot_valid a.2.1; have h2 := slot_valid a.2.2.1
  have h3 := slot_valid b.2.1; have h4 := slot_valid b.2.2.1
  unfold row7 limit7; unfold deg at he; omega

lemma two_seeds7 (a b : T) (ha1 : a.2.1 < 15) (ha2 : a.2.2.1 < 15)
    (hb1 : b.2.1 < 15) (hb2 : b.2.2.1 < 15) (he : deg a + deg b ≤ 6)
    (t : ℝ) (z : ℕ → ℝ) :
    ((weight a * weight b : ℕ) : ℝ) * moment7 t z (row7 a + row7 b) =
      seed7 t z a * seed7 t z b := by
  have hr : row7 a + row7 b = deg a + deg b +
      7 * (slot a.2.1 + slot a.2.2.1 + slot b.2.1 + slot b.2.2.1) := by
    unfold row7 deg; ring
  rw [moment7, hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : deg a + deg b < 7),
    show (deg a + deg b + 7 * (slot a.2.1 + slot a.2.2.1 + slot b.2.1 + slot b.2.2.1)) / 7 =
      slot a.2.1 + slot a.2.2.1 + slot b.2.1 + slot b.2.2.1 by omega,
    unpack_eval z _ _ _ _ ha1 ha2 hb1 hb2, Nat.cast_mul, pow_add]
  unfold seed7; ring

def Realized7 (L : ℕ) (t : ℝ) (z : ℕ → ℝ) (u b : ℕ) (s : ℝ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i < L, f i ≤ b) ∧
    u = ∑ i ∈ range L, f i * (2 ^ bits36) ^ i ∧
    s = ∑ i ∈ range L, (f i : ℝ) * moment7 t z i

lemma empty_realized7 (L : ℕ) (t : ℝ) (z : ℕ → ℝ) : Realized7 L t z 0 0 0 :=
  ⟨fun _ => 0, fun _ _ => le_rfl, by simp, by simp⟩

lemma Realized7.add {L : ℕ} {t : ℝ} {z : ℕ → ℝ} {u v b d : ℕ} {r s : ℝ}
    (h : Realized7 L t z u b r) (h' : Realized7 L t z v d s) :
    Realized7 L t z (u + v) (b + d) (r + s) := by
  obtain ⟨f, hf, h₁, h₂⟩ := h
  obtain ⟨g, hg, h₃, h₄⟩ := h'
  exact ⟨fun i => f i + g i, fun i hi => Nat.add_le_add (hf i hi) (hg i hi),
    by simp only [h₁, h₃, add_mul, sum_add_distrib],
    by simp only [h₂, h₄, Nat.cast_add, add_mul, sum_add_distrib]⟩

lemma atom_realized7 {L : ℕ} (hL : limit7 ≤ L) {t : ℝ} {z : ℕ → ℝ} (a b : T)
    (ha1 : a.2.1 < 15) (ha2 : a.2.2.1 < 15) (hb1 : b.2.1 < 15) (hb2 : b.2.2.1 < 15)
    (he : deg a + deg b ≤ 6) :
    Realized7 L t z ((weight a * (2 ^ bits36) ^ row7 a) * (weight b * (2 ^ bits36) ^ row7 b))
      (weight a * weight b) (seed7 t z a * seed7 t z b) := by
  let m := row7 a + row7 b
  have hm : m ∈ range L := mem_range.mpr (lt_of_lt_of_le (two_rows7 a b he) hL)
  refine ⟨fun i => if m = i then weight a * weight b else 0, fun i _ => by dsimp only; split <;> omega, ?_, ?_⟩
  · simp only [ite_mul, zero_mul, sum_ite_eq, if_pos hm]
    rw [show m = row7 a + row7 b from rfl, pow_add]; ac_rfl
  · simp only [apply_ite (Nat.cast : ℕ → ℝ), ite_mul, Nat.cast_zero, zero_mul, sum_ite_eq, if_pos hm]
    exact (two_seeds7 a b ha1 ha2 hb1 hb2 he t z).symm

lemma right_realized7 {L : ℕ} (hL : limit7 ≤ L) {t : ℝ} {z : ℕ → ℝ} (a : T) (q : Q)
    (ha1 : a.2.1 < 15) (ha2 : a.2.2.1 < 15) (hq : idxOk q = true) (h : deg a + cap q ≤ 6) :
    Realized7 L t z (weight a * (2 ^ bits36) ^ row7 a * val7 q) (weight a * bound q)
      (seed7 t z a * eval7 t z q) := by
  induction q with
  | nil =>
    rw [val7_nil]
    change Realized7 L t z (_ * 0) (_ * 0) (_ * 0)
    rw [mul_zero, mul_zero, mul_zero]
    exact empty_realized7 L t z
  | cons b rest ih =>
    simp only [idxOk, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hq
    change deg a + max (deg b) (cap rest) ≤ 6 at h
    have hb : deg b ≤ 6 := by omega
    change Realized7 L t z _ (weight a * (bound rest + weight b))
      (seed7 t z a * (eval7 t z rest + seed7 t z b))
    rw [val7_cons b rest hb, mul_add, mul_add, mul_add]
    exact (ih hq.2 (by omega)).add (atom_realized7 hL a b ha1 ha2 hq.1.1 hq.1.2 (by omega))

lemma pair_realized7 {L : ℕ} (hL : limit7 ≤ L) {t : ℝ} {z : ℕ → ℝ} (u v : Q)
    (hu : idxOk u = true) (hv : idxOk v = true) (h : cap u + cap v ≤ 6) :
    Realized7 L t z (val7 u * val7 v) (bound u * bound v) (eval7 t z u * eval7 t z v) := by
  induction u with
  | nil =>
    rw [val7_nil]
    change Realized7 L t z (0 * _) (0 * _) (0 * _)
    rw [zero_mul, zero_mul, zero_mul]
    exact empty_realized7 L t z
  | cons b rest ih =>
    simp only [idxOk, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hu
    change max (deg b) (cap rest) + cap v ≤ 6 at h
    change Realized7 L t z _ ((bound rest + weight b) * bound v)
      ((eval7 t z rest + seed7 t z b) * eval7 t z v)
    rw [val7_cons b rest (by omega), add_mul, add_mul, add_mul]
    exact (ih hu.2 (by omega)).add (right_realized7 hL b v hu.1.1 hu.1.2 hv (by omega))

def expand7 (a : Bool) (U : Bundle) : ℕ :=
  U.foldr (fun i x => x + val7 i.1 * val7 (pick a i)) 0

def side7 (t : ℝ) (z : ℕ → ℝ) (a : Bool) (U : Bundle) : ℝ :=
  U.foldr (fun i x => x + eval7 t z i.1 * eval7 t z (pick a i)) 0

def bundleOk7 (U : Bundle) : Bool :=
  U.all (fun i =>
    idxOk i.1 && idxOk i.2.1 && idxOk i.2.2 &&
    decide (cap i.1 + cap i.2.1 ≤ 6) && decide (cap i.1 + cap i.2.2 ≤ 6))

lemma fold_realized7 {L : ℕ} {t : ℝ} {z : ℕ → ℝ} {ι : Type} (ps : List ι)
    (v b : ι → ℕ) (s : ι → ℝ) (h : ∀ i ∈ ps, Realized7 L t z (v i) (b i) (s i)) :
    Realized7 L t z (ps.foldr (fun i j => j + v i) 0)
      (ps.foldr (fun i j => j + b i) 0) (ps.foldr (fun i j => j + s i) 0) := by
  induction ps with
  | nil => exact empty_realized7 L t z
  | cons i ps ih =>
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons]
    exact (ih (fun j hj => h j (List.mem_cons_of_mem _ hj))).add (h i (List.mem_cons_self ..))

lemma bundle_realized7 {L : ℕ} (hL : limit7 ≤ L) {t : ℝ} {z : ℕ → ℝ} (a : Bool) (U : Bundle)
    (h : bundleOk7 U = true) :
    Realized7 L t z (expand7 a U) (size a U) (side7 t z a U) := by
  unfold expand7 size side7
  refine fold_realized7 U
    (fun i => val7 i.1 * val7 (pick a i))
    (fun i => bound i.1 * bound (pick a i))
    (fun i => eval7 t z i.1 * eval7 t z (pick a i)) ?_
  intro i hi
  have hi' := List.all_eq_true.mp h i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi'
  rcases hi' with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  cases a
  · exact pair_realized7 hL i.1 i.2.2 h1 h3 h5
  · exact pair_realized7 hL i.1 i.2.1 h1 h2 h4

private lemma comparison7_aux {L m : ℕ} (hmdef : m = 2 ^ 35 * (((2 ^ 36) ^ L - 1) / (2 ^ 36 - 1)))
    {t : ℝ} {z : ℕ → ℝ} {u v b d : ℕ} {r s : ℝ}
    (hr : Realized7 L t z u b r) (hs : Realized7 L t z v d s)
    (hb1 : b < 2 ^ 35) (hb2 : d < 2 ^ 35)
    (hm : (m + u - v) &&& m = m) (ht : 0 ≤ t) (hz : ∀ i, 0 ≤ z i) :
    s ≤ r := by
  obtain ⟨f, hf, h₁, h₂⟩ := hr
  obtain ⟨g, hg, h₃, h₄⟩ := hs
  have hm' : m &&& (m + u - v) = m := (Nat.and_comm ..).trans hm
  rw [hmdef, h₁, h₃] at hm'
  have hbits : bits36 = 35 + 1 := rfl
  have h36 : (36 : ℕ) = 35 + 1 := rfl
  rw [hbits, h36] at hm'
  have h := lane_compare_gen (k := 35) f g
    (fun i hi => lt_of_le_of_lt (hf i hi) hb1)
    (fun i hi => lt_of_le_of_lt (hg i hi) hb2) hm'
  rw [h₂, h₄]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (h i (mem_range.mp hi))) (moment7_nn ht hz i)

theorem comparison7 {t : ℝ} {z : ℕ → ℝ} (U : Bundle)
    (hok : bundleOk7 U = true)
    (hb1 : size true U < 2 ^ 35) (hb2 : size false U < 2 ^ 35)
    (hm : (mask36 + expand7 true U - expand7 false U) &&& mask36 = mask36)
    (ht : 0 ≤ t) (hz : ∀ i, 0 ≤ z i) :
    side7 t z false U ≤ side7 t z true U :=
  comparison7_aux mask36_form (bundle_realized7 le_rfl true U hok)
    (bundle_realized7 le_rfl false U hok) hb1 hb2 hm ht hz

lemma eval7_nonneg {t : ℝ} {z : ℕ → ℝ} (ht : 0 ≤ t) (hz : ∀ i, 0 ≤ z i) (q : Q) :
    0 ≤ eval7 t z q := by
  induction q with
  | nil => exact le_rfl
  | cons a rest ih =>
    change 0 ≤ eval7 t z rest + seed7 t z a
    have ha : 0 ≤ seed7 t z a := by
      unfold seed7; exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht _)) (hz _)) (hz _)
    linarith

def hasSepTerm (q : Q) : Bool :=
  q.any (fun a => a.2.1 == 14 && a.2.2.1 == 14 && decide (0 < a.2.2.2))

lemma eval7_pos_of_sep {t : ℝ} {z : ℕ → ℝ} (ht : 0 < t) (hz : ∀ i, 0 ≤ z i) (h14 : 0 < z 14)
    (q : Q) (hs : hasSepTerm q = true) :
    0 < eval7 t z q := by
  induction q with
  | nil => simp [hasSepTerm] at hs
  | cons a rest ih =>
    simp only [hasSepTerm, List.any_cons, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hs
    change 0 < eval7 t z rest + seed7 t z a
    rcases hs with ⟨⟨h1, h2⟩, hw⟩ | hrest
    · have hr : 0 ≤ eval7 t z rest := eval7_nonneg ht.le hz rest
      have ha : 0 < seed7 t z a := by
        unfold seed7 weight; rw [h1, h2]
        exact mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hw) (pow_pos ht _)) h14) h14
      linarith
    · have ha : 0 ≤ seed7 t z a := by
        unfold seed7; exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.le _)) (hz _)) (hz _)
      linarith [ih hrest]

/-! ### Part 3: Extra lemma `phi (w05 q z) (w06 q z) ≥ 0` -/

theorem extra_w05_w06 {q : ℝ} {z : ℕ → ℝ} (H : Eligible q z) :
    0 ≤ phi (w05 q z) (w06 q z) := by
  let p1 : List ℕ := [0, 2, 1, 3, 4, 5, 8, 11, 6, 9, 12, 7, 10, 13, 14]
  let p3 : List ℕ := [0, 2, 1, 3, 4, 9, 6, 12, 8, 5, 11, 10, 7, 13, 14]
  have h1 : 0 ≤ Law.fstLower (x03 q (permute p1 z)) := (H.test p1 (by decide +kernel)).2.1
  have h3 : 0 ≤ Law.fstLower (x03 q (permute p3 z)) := (H.test p3 (by decide +kernel)).2.1
  have hz := H.nn
  have hid : phi (w05 q z) (w06 q z) =
      Law.fstLower (x03 q (permute p1 z)) + Law.fstLower (x03 q (permute p3 z)) +
      (z 2 * z 11 + z 2 * z 12 + z 3 * z 11 + z 3 * z 12 + z 4 * z 11 + z 4 * z 12 +
       z 5 * z 12 + z 6 * z 12 + z 7 * z 12 + z 8 * z 11 + z 9 * z 11 + z 10 * z 11 +
       q * z 0 * z 11 + q * z 0 * z 12 + q * z 1 * z 11 + q * z 1 * z 12 + q * z 2 * z 6 +
       q * z 2 * z 8 + q * z 3 * z 6 + q * z 3 * z 8 + q * z 4 * z 6 + q * z 4 * z 8 +
       q * z 5 * z 6 + q * z 6 * z 6 + q * z 6 * z 7 + q * z 8 * z 8 + q * z 8 * z 9 +
       q * z 8 * z 10 + q ^ 2 * z 0 * z 6 + q ^ 2 * z 0 * z 8 + q ^ 2 * z 1 * z 6 +
       q ^ 2 * z 1 * z 8) := by
    simp [phi, Law.fstLower, Law.cov, w05, w06, x03, permute, p1, p3, turn]
    ring
  rw [hid]
  have hq : 0 ≤ q := H.low.le
  have hrem : 0 ≤ z 2 * z 11 + z 2 * z 12 + z 3 * z 11 + z 3 * z 12 + z 4 * z 11 + z 4 * z 12 +
      z 5 * z 12 + z 6 * z 12 + z 7 * z 12 + z 8 * z 11 + z 9 * z 11 + z 10 * z 11 +
      q * z 0 * z 11 + q * z 0 * z 12 + q * z 1 * z 11 + q * z 1 * z 12 + q * z 2 * z 6 +
      q * z 2 * z 8 + q * z 3 * z 6 + q * z 3 * z 8 + q * z 4 * z 6 + q * z 4 * z 8 +
      q * z 5 * z 6 + q * z 6 * z 6 + q * z 6 * z 7 + q * z 8 * z 8 + q * z 8 * z 9 +
      q * z 8 * z 10 + q ^ 2 * z 0 * z 6 + q ^ 2 * z 0 * z 8 + q ^ 2 * z 1 * z 6 +
      q ^ 2 * z 1 * z 8 := by
    have h0 := hz 0; have h1' := hz 1; have h2 := hz 2; have h3' := hz 3; have h4 := hz 4
    have h5 := hz 5; have h6 := hz 6; have h7 := hz 7; have h8 := hz 8; have h9 := hz 9
    have h10 := hz 10; have h11 := hz 11; have h12 := hz 12
    positivity
  linarith

/-! ### Part 4: The 3 disjoint-pair laws and exact collapse of all 512 dumbbell laws -/

def w03_12 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨0, 0, 0,
   (((z 7 + z 10) + (z 11 + z 12)) + z 14) +
     q * ((((z 1 + z 2) + (z 4 + z 5)) + ((z 6 + z 8) + (z 9 + z 13)))) +
     q ^ 2 * (z 0 + z 3),
   0⟩

def w05_10 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨z 14 + q * (z 7 + z 12) + q ^ 2 * z 6,
   0, 0,
   ((z 4 + z 10) + (z 11 + z 13)) +
     q * (((z 1 + z 2) + (z 3 + z 5)) + (z 8 + z 9)) +
     q ^ 2 * z 0,
   z 14 + q * (z 7 + z 12) + q ^ 2 * z 6⟩

def w06_09 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨z 14 + q * (z 10 + z 11) + q ^ 2 * z 8,
   0, 0,
   ((z 4 + z 7) + (z 12 + z 13)) +
     q * (((z 1 + z 2) + (z 3 + z 5)) + (z 6 + z 9)) +
     q ^ 2 * z 0,
   z 14 + q * (z 10 + z 11) + q ^ 2 * z 8⟩

set_option maxHeartbeats 1700000 in
lemma row_w03_12 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(0, 1), (2, 3)] 0 1 2 3 = w03_12 q z := by
  apply law_ext
  · simp only [profile, indicator, fifteen, w03_12]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _; ring
  · simp only [profile, indicator, fifteen, w03_12]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _; ring
  · simp only [profile, indicator, fifteen, w03_12]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _; ring
  · simp only [profile, indicator, fifteen, w03_12]
    change 0 + q ^ 2 * z 0 + q ^ 1 * z 1 + q ^ 1 * z 2 + q ^ 2 * z 3 + q ^ 1 * z 4 +
      q ^ 1 * z 5 + q ^ 1 * z 6 + q ^ 0 * z 7 + q ^ 1 * z 8 + q ^ 1 * z 9 + q ^ 0 * z 10 +
      q ^ 0 * z 11 + q ^ 0 * z 12 + q ^ 1 * z 13 + q ^ 0 * z 14 = _; ring
  · simp only [profile, indicator, fifteen, w03_12]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _; ring

set_option maxHeartbeats 1700000 in
lemma row_w05_10 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(0, 2), (1, 3)] 0 1 2 3 = w05_10 q z := by
  apply law_ext
  · simp only [profile, indicator, fifteen, w05_10]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + q ^ 2 * z 6 + q ^ 1 * z 7 + 0 + 0 + 0 + 0 + q ^ 1 * z 12 + 0 + q ^ 0 * z 14 = _; ring
  · simp only [profile, indicator, fifteen, w05_10]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _; ring
  · simp only [profile, indicator, fifteen, w05_10]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _; ring
  · simp only [profile, indicator, fifteen, w05_10]
    change 0 + q ^ 2 * z 0 + q ^ 1 * z 1 + q ^ 1 * z 2 + q ^ 1 * z 3 + q ^ 0 * z 4 +
      q ^ 1 * z 5 + 0 + 0 + q ^ 1 * z 8 + q ^ 1 * z 9 + q ^ 0 * z 10 + q ^ 0 * z 11 + 0 +
      q ^ 0 * z 13 + 0 = _; ring
  · simp only [profile, indicator, fifteen, w05_10]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + q ^ 2 * z 6 + q ^ 1 * z 7 + 0 + 0 + 0 + 0 + q ^ 1 * z 12 + 0 + q ^ 0 * z 14 = _; ring

set_option maxHeartbeats 1700000 in
lemma row_w06_09 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(1, 2), (0, 3)] 0 1 2 3 = w06_09 q z := by
  apply law_ext
  · simp only [profile, indicator, fifteen, w06_09]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q ^ 2 * z 8 + 0 + q ^ 1 * z 10 + q ^ 1 * z 11 + 0 + 0 + q ^ 0 * z 14 = _; ring
  · simp only [profile, indicator, fifteen, w06_09]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _; ring
  · simp only [profile, indicator, fifteen, w06_09]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _; ring
  · simp only [profile, indicator, fifteen, w06_09]
    change 0 + q ^ 2 * z 0 + q ^ 1 * z 1 + q ^ 1 * z 2 + q ^ 1 * z 3 + q ^ 0 * z 4 +
      q ^ 1 * z 5 + q ^ 1 * z 6 + q ^ 0 * z 7 + 0 + q ^ 1 * z 9 + 0 + 0 + q ^ 0 * z 12 +
      q ^ 0 * z 13 + 0 = _; ring
  · simp only [profile, indicator, fifteen, w06_09]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q ^ 2 * z 8 + 0 + q ^ 1 * z 10 + q ^ 1 * z 11 + 0 + 0 + q ^ 0 * z 14 = _; ring

def popcount4 (m : ℕ) : ℕ :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1)

def opLaw1 (m : ℕ) (q : ℝ) (z : ℕ → ℝ) : Law :=
  let mu := m &&& 15
  let mv := (m >>> 4) &&& 15
  (book q z (mu ||| mv)).scale (q ^ popcount4 (mu &&& mv))

def opLaw0 (m : ℕ) (q : ℝ) (z : ℕ → ℝ) : Law :=
  let mu := m &&& 15
  let mv := (m >>> 4) &&& 15
  let inter := popcount4 (mu &&& mv)
  if inter > 0 then
    (book q z (mu ||| mv)).scale (q ^ (inter - 1))
  else if popcount4 mu ≤ 1 then
    book q z mv
  else if popcount4 mv ≤ 1 then
    book q z mu
  else if (mu = 3 ∧ mv = 12) ∨ (mu = 12 ∧ mv = 3) then
    w03_12 q z
  else if (mu = 5 ∧ mv = 10) ∨ (mu = 10 ∧ mv = 5) then
    w05_10 q z
  else
    w06_09 q z

end RC.Hub
