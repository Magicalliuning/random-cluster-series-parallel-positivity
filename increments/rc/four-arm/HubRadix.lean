import HubCore
/- The bit comparison and folded numeral proofs adapt @0thomas's R2,
#351913, lines 8747–8898, with 30-bit blocks instead of 40-bit blocks.
The application is to a degree-four certificate. -/
noncomputable section
open Finset
namespace RC.Hub

/-- The arithmetic checker stores bounded nonnegative coefficients in
blocks. The radix is a power of two, so whole blocks can be selected. -/
lemma fold_digits (n b : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldr (fun i r => f i + r*b) 0 = ∑ i ∈ range n, f i*b^i := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.foldr_cons,List.foldr_map,sum_range_succ']
    rw [ih (fun i => f (i+1)),sum_mul]
    simp only [pow_zero,mul_one,pow_succ,mul_assoc]
    exact add_comm _ _

lemma chunk_bit {n l : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2^l)
    {i j : ℕ} (hi : i < n) (hj : j < l) :
    (∑ k ∈ range n, f k*(2^l)^k).testBit (l*i+j) = (f i).testBit j := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ',pow_zero,mul_one,← mul_assoc]
    simp_rw [mul_comm _ (2^l : ℕ),mul_assoc]
    rw [← mul_sum,Nat.testBit_two_pow_mul_add _ (hf 0 (by omega))]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [show l*(i+1)+j = l*i+j+l by ring,if_neg (by omega),Nat.add_sub_cancel]
      exact ih (fun k => f (k+1)) (fun k hk => hf _ (by omega)) (by omega)

lemma rep_sum (b n : ℕ) (hb : 1 < b) :
    (b^n-1)/(b-1) = ∑ i ∈ range n, b^i := by
  have h : b^n = (∑ i ∈ range n, b^i)*(b-1)+1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,pow_succ,Nat.mul_sub_left_distrib (b^n) b 1,mul_one]
      have := Nat.mul_le_mul_left (b^n) hb.le
      omega
  rw [h,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]

lemma lane_compare {n : ℕ} (a b : ℕ → ℕ)
    (ha : ∀ i < n, a i < 2^29) (hb : ∀ i < n, b i < 2^29) :
    let B : ℕ := 2^30
    let O := 2^29*((B^n-1)/(B-1))
    let P := fun f : ℕ → ℕ => ∑ i ∈ range n, f i*B^i
    O &&& (O+P a-P b) = O → ∀ i < n, b i ≤ a i := by
  intro B O P h i hi
  let c := fun j => 2^29+a j-b j
  have hc : ∀ j < n, c j < 2^30 := by
    intro j hj
    specialize ha j hj
    unfold c
    omega
  have ho : O = P (fun _ => 2^29) := by
    unfold O P; rw [rep_sum _ _ (by decide),mul_sum]
  have hp : O+P a-P b = P c := by
    suffices O + P a = P c + P b by omega
    rw [ho]
    unfold P
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [← add_mul,← add_mul]
    specialize hb j (mem_range.mp hj)
    apply congrArg (· * B^j)
    change 2^29+a j=c j+b j
    unfold c
    omega
  have he := congrArg (fun z : ℕ => z.testBit (30*i+29)) h
  change (O &&& (O+P a-P b)).testBit _ = O.testBit _ at he
  rw [hp,ho,Nat.testBit_and] at he
  unfold P B at he
  rw [chunk_bit _ hc hi (by decide),
    chunk_bit _ (fun j (_ : j < n) => show (2:ℕ)^29 < 2^30 by decide) hi (by decide),
    show Nat.testBit (2^29) 29 = true by decide,Bool.true_and] at he
  by_contra hn
  have ht : c i < 2^29 := by unfold c; omega
  rw [Nat.testBit_lt_two_pow ht] at he
  contradiction



lemma digit_valid {L : List ℕ} {m : ℕ} (h : ∀ t ∈ L, t < m) (hm : 0 < m) (i : ℕ) :
    L[i]?.getD 0 < m := by
  cases he : L[i]? with
  | none => exact hm
  | some a => exact h a (List.mem_of_getElem? he)

lemma turn_valid (p : List ℕ) (hp : p ∈ perms) (i : ℕ) : turn p i < 15 := by
  have h : ∀ q ∈ perms, ∀ t ∈ q, t < 15 := by decide +kernel
  exact digit_valid (h p hp) (by decide) i

lemma slot_valid (i : ℕ) : slot i < 24185 := by
  exact digit_valid (L := idx) (m := 24185) (by decide +kernel) (by decide) i

lemma deg_le {a : T} {q : Q} (h : a ∈ q) : deg a ≤ cap q := by
  induction q with
  | nil => simp at h
  | cons b q ih =>
    change _ ≤ max (deg b) (cap q)
    rcases List.mem_cons.mp h with rfl|ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

lemma row_valid (p : List ℕ) (a : T) (ha : deg a ≤ 4) : row p a / width < 8 := by
  have h₁ := slot_valid (turn p a.2.1)
  have h₂ := slot_valid (turn p a.2.2.1)
  unfold row ix width
  unfold deg at ha
  omega

lemma sum_chunk (p : List ℕ) (q : Q) :
    val p q = ∑ i ∈ range 8, chunk p q i * ((2^bits)^width)^i := by
  rw [← fold_digits]
  unfold val
  have hh : (fun n x : ℕ => (x <<< (bits*width)) + chunk p q n) =
      (fun n x : ℕ => chunk p q n + x * (2^bits)^width) := by
    funext n x
    rw [Nat.shiftLeft_eq,pow_mul,add_comm]
  rw [hh]

lemma val_cons (p : List ℕ) (a : T) (q : Q) (ha : deg a ≤ 4) :
    val p (a::q) = val p q + weight a * (2^bits)^row p a := by
  rw [sum_chunk,sum_chunk]
  have hc (i : ℕ) : chunk p (a::q) i =
      chunk p q i + if row p a / width = i
      then weight a * (2^bits)^(row p a % width) else 0 := by
    obtain ⟨d,j,k,u⟩ := a
    change (if (d + 5*(ix p j + ix p k)) / width = i then
      chunk p q i + (u <<< (bits*((d+5*(ix p j + ix p k))%width))) else chunk p q i) = _
    simp only [row,weight,Nat.shiftLeft_eq,pow_mul]
    split <;> rename_i h <;> simp only [h,if_true,if_false,add_zero]
  simp only [hc,add_mul,sum_add_distrib,ite_mul,zero_mul]
  rw [sum_ite_eq,if_pos (mem_range.mpr (row_valid p a ha)),mul_assoc,
      ← pow_mul (2^bits : ℕ) width (row p a / width),← pow_add,Nat.mod_add_div]

lemma val_nil (p : List ℕ) : val p [] = 0 := by
  rw [sum_chunk]
  simp [chunk]

lemma mask_form :
    mask = 2^29 * (((2^30)^limit - 1) / (2^30 - 1)) := by
  have h (n : ℕ) :
      ((((1 : ℕ) <<< (30*n))-1)/((1 <<< 30)-1)) <<< 29 =
        2^29 * (((2^30)^n - 1)/(2^30 - 1)) := by
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,pow_mul,mul_comm]
  exact h limit

end RC.Hub
