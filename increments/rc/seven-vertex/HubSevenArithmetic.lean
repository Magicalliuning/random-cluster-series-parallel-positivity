import HubSevenBase
import HubSevenScan

/-!
Soundness of the bit-packed zero-tuple monotone-pruned DFS verifiers `check4` and `check3`
from `HubSevenKernel`, and completeness of the canonical-orbit covers from `HubSevenCover`.
-/

noncomputable section
open Finset
namespace RC.Hub.Seven
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub RC.Hub.Base

/-! ### Part 1: Bit-packed 16-bit lane arithmetic (`packPoly`) -/

def packPoly (f : ℕ → ℤ) : ℕ :=
  ∑ k ∈ Finset.range 15, (32768 + f k).toNat * (2 ^ 16) ^ k

lemma packPoly_zero : packPoly (fun _ => 0) = laneBias := by
  unfold packPoly laneBias
  decide +kernel

lemma packPoly_congr {f g : ℕ → ℤ} (h : ∀ k < 15, f k = g k) : packPoly f = packPoly g := by
  unfold packPoly
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h k (Finset.mem_range.mp hk)]

lemma packPoly_add_unit {f : ℕ → ℤ} {k₀ : ℕ} (hk₀ : k₀ < 15)
    (hf : ∀ k < 15, -32768 ≤ f k ∧ f k < 32768) :
    packPoly f + (1 <<< (16 * k₀)) = packPoly (Function.update f k₀ (f k₀ + 1)) := by
  have hsh : 1 <<< (16 * k₀) = (2 ^ 16) ^ k₀ := by
    rw [Nat.shiftLeft_eq, one_mul, pow_mul]
  rw [hsh]
  unfold packPoly
  have hm : k₀ ∈ Finset.range 15 := Finset.mem_range.mpr hk₀
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
  have herase :
      ∑ k ∈ (Finset.range 15).erase k₀, (32768 + Function.update f k₀ (f k₀ + 1) k).toNat * (2 ^ 16) ^ k =
      ∑ k ∈ (Finset.range 15).erase k₀, (32768 + f k).toNat * (2 ^ 16) ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [herase, Function.update_self]
  have h0 := (hf k₀ hk₀).1
  have hto : (32768 + (f k₀ + 1)).toNat = (32768 + f k₀).toNat + 1 := by omega
  rw [hto]
  ring

lemma packPoly_sub_unit {f : ℕ → ℤ} {k₀ : ℕ} (hk₀ : k₀ < 15)
    (hf : ∀ k < 15, -32768 ≤ f k ∧ f k < 32768) (hsub : -32768 ≤ f k₀ - 1) :
    packPoly f - (1 <<< (16 * k₀)) = packPoly (Function.update f k₀ (f k₀ - 1)) := by
  let g := Function.update f k₀ (f k₀ - 1)
  have hg : ∀ k < 15, -32768 ≤ g k ∧ g k < 32768 := by
    intro k hk
    by_cases h : k = k₀
    · subst h; simp only [g, Function.update_self]; have := (hf k hk).2; omega
    · simp only [g, Function.update_of_ne h]; exact hf k hk
  have hgu : Function.update g k₀ (g k₀ + 1) = f := by
    ext k
    by_cases h : k = k₀
    · subst h; simp [g]
    · simp [g, h]
  have hadd : packPoly g + (1 <<< (16 * k₀)) = packPoly f := by
    have := packPoly_add_unit hk₀ hg
    rwa [hgu] at this
  exact Nat.sub_eq_of_eq_add hadd.symm

private lemma radix_sum_lt {B : ℕ} (hB : 0 < B) (d : ℕ → ℕ) (hd : ∀ k, d k < B) (m : ℕ) :
    ∑ k ∈ Finset.range m, d k * B ^ k < B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hdm : d m ≤ B - 1 := Nat.le_sub_one_of_lt (hd m)
    have h1 : d m * B ^ m ≤ (B - 1) * B ^ m := Nat.mul_le_mul_right _ hdm
    have h2 : (B - 1) * B ^ m + B ^ m = B * B ^ m := by
      cases B with
      | zero => omega
      | succ B' => simp [Nat.add_mul]
    calc ∑ k ∈ Finset.range m, d k * B ^ k + d m * B ^ m
        < B ^ m + d m * B ^ m := Nat.add_lt_add_right ih _
      _ ≤ B ^ m + (B - 1) * B ^ m := Nat.add_le_add_left h1 _
      _ = B ^ m * B := by rw [add_comm, h2, mul_comm]

private lemma packPoly_div_mod {f : ℕ → ℤ} (hf : ∀ k < 15, -32768 ≤ f k ∧ f k < 32768)
    {k₀ : ℕ} (hk₀ : k₀ < 15) :
    (packPoly f / 2 ^ (16 * k₀)) % 2 ^ 16 = (32768 + f k₀).toNat := by
  let B : ℕ := 2 ^ 16
  let d : ℕ → ℕ := fun k => if k < 15 then (32768 + f k).toNat else 0
  have hd : ∀ k, d k < B := by
    intro k
    by_cases hk : k < 15
    · simp only [d, hk, ite_true, B]; have := hf k hk; omega
    · simp [d, hk, B]
  have hpk : packPoly f = ∑ k ∈ Finset.range 15, d k * B ^ k := by
    unfold packPoly
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [d, B, Finset.mem_range.mp hk]
  have hsplit : ∑ k ∈ Finset.range 15, d k * B ^ k =
      (∑ k ∈ Finset.range k₀, d k * B ^ k) +
      d k₀ * B ^ k₀ +
      (∑ k ∈ Finset.Ico (k₀ + 1) 15, d k * B ^ k) := by
    have h1 : Finset.range 15 = Finset.range (k₀ + 1) ∪ Finset.Ico (k₀ + 1) 15 := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (k₀ + 1)) (Finset.Ico (k₀ + 1) 15) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
  have hlow : ∑ k ∈ Finset.range k₀, d k * B ^ k < B ^ k₀ :=
    radix_sum_lt (by norm_num [B]) d hd k₀
  have hhi : ∃ Q, ∑ k ∈ Finset.Ico (k₀ + 1) 15, d k * B ^ k = Q * (B * B ^ k₀) := by
    refine ⟨∑ k ∈ Finset.Ico (k₀ + 1) 15, d k * B ^ (k - (k₀ + 1)), ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkge : k₀ + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hpow : B ^ (k - (k₀ + 1)) * (B * B ^ k₀) = B ^ k := by
      rw [mul_comm B (B ^ k₀), ← pow_succ, ← pow_add, Nat.sub_add_cancel hkge]
    rw [mul_assoc, hpow]
  obtain ⟨Q, hQ⟩ := hhi
  have hBpow : 2 ^ (16 * k₀) = B ^ k₀ := by rw [pow_mul]
  rw [hpk, hsplit, hQ, hBpow]
  have hBkpos : 0 < B ^ k₀ := pow_pos (by norm_num [B]) k₀
  have hsum : (∑ k ∈ Finset.range k₀, d k * B ^ k) + d k₀ * B ^ k₀ + Q * (B * B ^ k₀) =
      (∑ k ∈ Finset.range k₀, d k * B ^ k) + (d k₀ + Q * B) * B ^ k₀ := by ring
  rw [hsum, Nat.add_mul_div_right _ _ hBkpos, Nat.div_eq_of_lt hlow, zero_add]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd k₀)]
  simp [d, hk₀]

lemma packPoly_lane_nonneg {f : ℕ → ℤ} (hf : ∀ k < 15, -32768 ≤ f k ∧ f k < 32768)
    (hok : ((packPoly f &&& laneBias) == laneBias) = true) :
    ∀ k < 15, 0 ≤ f k := by
  have heq : packPoly f &&& laneBias = laneBias := beq_iff_eq.mp hok
  have hbias_bit : ∀ k ∈ List.range 15, laneBias.testBit (16 * k + 15) = true := by decide +kernel
  intro k hk
  have hb : laneBias.testBit (16 * k + 15) = true := hbias_bit k (List.mem_range.mpr hk)
  have hand := congrArg (fun x => x.testBit (16 * k + 15)) heq
  rw [Nat.testBit_and, hb, Bool.and_true] at hand
  have hdm := packPoly_div_mod hf hk
  have htb : (packPoly f).testBit (16 * k + 15) =
      ((packPoly f / 2 ^ (16 * k)) % 2 ^ 16).testBit 15 := by
    rw [Nat.testBit_mod_two_pow, show decide (15 < (16 : ℕ)) = true from rfl, Bool.true_and,
      Nat.testBit_div_two_pow, Nat.add_comm]
  rw [htb, hdm] at hand
  have hlt : (32768 + f k).toNat < 65536 := by have := hf k hk; omega
  have hge : 32768 ≤ (32768 + f k).toNat := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hand
    simp only [decide_eq_true_eq] at hand
    omega
  have := (hf k hk).1
  omega

/-! ### Part 2: `C_acc` bounds and monotone pruning -/

lemma C_acc_abs_le {n : ℕ} (a b c d : Fin n) (k : ℕ) (es : List (Fin n × Fin n))
    (A B : Ed (Fin n)) :
    |C_acc a b c d k es A B| ≤ (2 : ℤ) ^ es.length := by
  induction es generalizing A B with
  | nil =>
    simp only [C_acc, List.length_nil, pow_zero, splitSign]
    split_ifs <;> norm_num
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [C_acc, List.length_cons, pow_succ]
    calc |C_acc a b c d k rest (insert s(u, v) A) B + C_acc a b c d k rest A (insert s(u, v) B)|
        ≤ |C_acc a b c d k rest (insert s(u, v) A) B| + |C_acc a b c d k rest A (insert s(u, v) B)| :=
          abs_add_le _ _
      _ ≤ (2 : ℤ) ^ rest.length + (2 : ℤ) ^ rest.length := add_le_add (ih _ _) (ih _ _)
      _ = (2 : ℤ) ^ rest.length * 2 := by ring

lemma C_acc_eq_zero_of_gt {n : ℕ} (a b c d : Fin n) {k : ℕ} (hk : 2 * n < k)
    (es : List (Fin n × Fin n)) (A B : Ed (Fin n)) :
    C_acc a b c d k es A B = 0 := by
  induction es generalizing A B with
  | nil =>
    have hA := count_bound A
    have hB := count_bound B
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hA hB
    simp only [C_acc]
    rw [if_neg (by omega)]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [C_acc, ih, add_zero]

lemma C_acc_pruned {n : ℕ} (a b c d : Fin n) (k : ℕ) (es : List (Fin n × Fin n))
    (A B : Ed (Fin n)) (h : (CE a b A ∧ CE a b B) ∨ (CE c d A ∧ CE c d B)) :
    C_acc a b c d k es A B = 0 := by
  induction es generalizing A B with
  | nil =>
    simp only [C_acc, splitSign]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [C_acc]
    have hL : (CE a b (insert s(u, v) A) ∧ CE a b B) ∨ (CE c d (insert s(u, v) A) ∧ CE c d B) := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨inc_conn (Finset.subset_insert _ _) h1, h2⟩
      · exact Or.inr ⟨inc_conn (Finset.subset_insert _ _) h1, h2⟩
    have hR : (CE a b A ∧ CE a b (insert s(u, v) B)) ∨ (CE c d A ∧ CE c d (insert s(u, v) B)) := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, inc_conn (Finset.subset_insert _ _) h2⟩
      · exact Or.inr ⟨h1, inc_conn (Finset.subset_insert _ _) h2⟩
    rw [ih _ _ hL, ih _ _ hR, add_zero]

lemma merge_class (x y u v : ℕ) :
    (if x = v then u else x) = (if y = v then u else y) ↔
      x = y ∨ x = u ∧ y = v ∨ x = v ∧ y = u := by
  split <;> split <;> grind

end RC.Hub.Seven
