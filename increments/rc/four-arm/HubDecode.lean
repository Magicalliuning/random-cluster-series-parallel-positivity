import HubLookup
import HubRadix

/-!
An additive code for a degree-four monomial. Equality of codes permits
only permutations of the four indices. Repetitions are allowed.
-/

noncomputable section
open Finset
namespace RC.Hub

def unpack (z : ℕ → ℝ) (k : ℕ) :=
  let D := decode k
  z (D%16) * z (D/16%16) * z (D/256%16) * z (D/4096)

lemma sorted_eval (z : ℕ → ℝ) (a b c d : ℕ) (h₁ : a ≤ b) (h₂ : b ≤ c)
    (h₃ : c ≤ d) (h₄ : d < 15) :
    unpack z (slot a + slot b + slot c + slot d) = z a * z b * z c * z d := by
  unfold unpack
  rw [index_decode a b c d h₁ h₂ h₃ h₄]
  let u := a + 16*b + 256*c + 4096*d
  change z (u%16) * z (u/16%16) * z (u/256%16) * z (u/4096) = _
  rw [show u%16 = a by omega,show u/16%16 = b by omega,
    show u/256%16 = c by
      rw [show u/256 = c+16*d by omega,Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega),show u/4096 = d by omega]

lemma swap_sum (a b : ℕ) : slot (min a b) + slot (max a b) = slot a + slot b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,add_comm]

lemma swap_prod (z : ℕ → ℝ) (a b : ℕ) :
    z (min a b) * z (max a b) = z a * z b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,mul_comm]

theorem unpack_eval (z : ℕ → ℝ) (a b c d : ℕ) (ha : a < 15) (hb : b < 15)
    (hc : c < 15) (hd : d < 15) :
    unpack z (slot a + slot b + slot c + slot d) = z a * z b * z c * z d := by
  let A := min a b
  let B := max a b
  let C := min c d
  let D := max c d
  let U := min A C
  let W := max A C
  let J := min B D
  let K := max B D
  have hsum : slot U + slot (min W J) + slot (max W J) + slot K =
      slot a + slot b + slot c + slot d := by
    rw [add_assoc (slot U),swap_sum]
    calc
      _ = (slot U + slot W) + (slot J + slot K) := by ac_rfl
      _ = slot A + slot C + (slot B + slot D) := by rw [show slot U + slot W = _ from
          swap_sum A C,show slot J + slot K = _ from swap_sum B D]
      _ = slot a + slot b + (slot c + slot d) := by
        rw [← swap_sum a b,← swap_sum c d]
        change slot A + slot C + (slot B + slot D) = slot A + slot B + (slot C + slot D)
        ac_rfl
      _ = _ := by ac_rfl
  have hprod : z U * z (min W J) * z (max W J) * z K = z a * z b * z c * z d := by
    rw [mul_assoc (z U),swap_prod]
    calc
      _ = (z U * z W) * (z J * z K) := by ac_rfl
      _ = z A * z C * (z B * z D) := by rw [show z U * z W = _ from
          swap_prod z A C,show z J * z K = _ from swap_prod z B D]
      _ = z a * z b * (z c * z d) := by
        rw [← swap_prod z a b,← swap_prod z c d]
        change z A * z C * (z B * z D) = z A * z B * (z C * z D)
        ac_rfl
      _ = _ := by ac_rfl
  have h₁ : U ≤ min W J := by unfold U W J A B C D; omega
  have h₂ : min W J ≤ max W J := le_trans (min_le_left ..) (le_max_left ..)
  have h₃ : max W J ≤ K := by unfold W J K A B C D; omega
  have h₄ : K < 15 := by unfold K B D; omega
  rw [← hsum,sorted_eval _ _ _ _ _ h₁ h₂ h₃ h₄,hprod]

def moment (t : ℝ) (z : ℕ → ℝ) (i : ℕ) := t^(i%5) * unpack z (i/5)

lemma moment_nn {z : ℕ → ℝ} {t : ℝ} (hz : ∀ i, 0 ≤ z i) (ht : 0 ≤ t) (i : ℕ) :
    0 ≤ moment t z i := by
  unfold moment unpack
  dsimp only
  exact mul_nonneg (pow_nonneg ht _) (mul_nonneg (mul_nonneg (mul_nonneg (hz _) (hz _)) (hz _)) (hz _))

lemma two_rows (p : List ℕ) (a b : T) (he : deg a + deg b ≤ 4) :
    row p a + row p b < limit := by
  have bound (i : ℕ) : ix p i < 24185 := slot_valid _
  have h₁ := bound a.2.1
  have h₂ := bound a.2.2.1
  have h₃ := bound b.2.1
  have h₄ := bound b.2.2.1
  unfold row limit
  unfold deg at he
  omega

lemma two_seeds (p : List ℕ) (hp : p ∈ perms) (a b : T) (he : deg a + deg b ≤ 4)
    (t : ℝ) (z : ℕ → ℝ) :
    ((weight a * weight b : ℕ) : ℝ) * moment t z (row p a + row p b) =
      seed t z p a * seed t z p b := by
  let u := turn p a.2.1
  let v := turn p a.2.2.1
  let w := turn p b.2.1
  let x := turn p b.2.2.1
  have hr : row p a + row p b = deg a + deg b +
      5*(slot u + slot v + slot w + slot x) := by
    unfold row deg ix u v w x
    ring
  rw [moment,hr,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : deg a + deg b < 5),
    show (deg a + deg b + 5*(slot u + slot v + slot w + slot x))/5 =
       slot u + slot v + slot w + slot x by omega,
    unpack_eval _ _ _ _ _ (turn_valid p hp _) (turn_valid p hp _)
      (turn_valid p hp _) (turn_valid p hp _),Nat.cast_mul,pow_add]
  unfold seed
  ring
end RC.Hub
