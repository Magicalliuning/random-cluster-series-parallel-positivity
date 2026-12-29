import HubDecode

/-!
Soundness of the packed certificate. Each side of the comparison
carries a coefficient function, a uniform bound on each digit, and the
real evaluation of the same coefficients. No polynomial identity is
inferred from a floating point evaluation.
-/

noncomputable section
open Finset
namespace RC.Hub

def Realized (L : ℕ) (t : ℝ) (z : ℕ → ℝ) (u b : ℕ) (s : ℝ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i < L, f i ≤ b) ∧
    u = ∑ i ∈ range L, f i * (2^bits)^i ∧
    s = ∑ i ∈ range L, (f i : ℝ) * moment t z i

variable {L : ℕ} {t : ℝ} {z : ℕ → ℝ}

lemma empty_realized : Realized L t z 0 0 0 := by
  refine ⟨fun _ => 0,fun _ _ => le_rfl,?_,?_⟩ <;> simp

lemma Realized.add {u v b d : ℕ} {r s : ℝ}
    (h : Realized L t z u b r) (h' : Realized L t z v d s) :
    Realized L t z (u+v) (b+d) (r+s) := by
  obtain ⟨f,hf,h₁,h₂⟩ := h
  obtain ⟨g,hg,h₃,h₄⟩ := h'
  exact ⟨fun i => f i + g i,fun i hi => Nat.add_le_add (hf i hi) (hg i hi),
    by simp only [h₁,h₃,add_mul,sum_add_distrib],
    by simp only [h₂,h₄,Nat.cast_add,add_mul,sum_add_distrib]⟩

lemma atom_realized (boundL : limit ≤ L) (p : List ℕ) (hp : p ∈ perms) (a b : T) (he : deg a + deg b ≤ 4) :
    Realized L t z ((weight a * (2^bits)^row p a)*(weight b * (2^bits)^row p b))
      (weight a * weight b) (seed t z p a * seed t z p b) := by
  let m := row p a + row p b
  have hm : m ∈ range L := mem_range.mpr ((two_rows p a b he).trans_le boundL)
  refine ⟨fun i => if m=i then weight a * weight b else 0,?_,?_,?_⟩
  · intro i _
    dsimp only
    split <;> omega
  · simp only [ite_mul,zero_mul,sum_ite_eq,if_pos hm]
    rw [show m = _ from (rfl : m = row p a + row p b),pow_add]
    ac_rfl
  · simp only [apply_ite (Nat.cast : ℕ → ℝ),ite_mul,Nat.cast_zero,zero_mul,sum_ite_eq,if_pos hm]
    exact (two_seeds p hp a b he t z).symm

lemma right_realized (boundL : limit ≤ L) (p : List ℕ) (hp : p ∈ perms) (a : T) (q : Q)
    (h : deg a + cap q ≤ 4) :
    Realized L t z (weight a * (2^bits)^row p a * val p q) (weight a * bound q)
      (seed t z p a * eval t z p q) := by
  induction q with
  | nil =>
    rw [val_nil]
    change Realized L t z (_ * 0) (_ * 0) (_ * 0)
    rw [mul_zero,mul_zero,mul_zero]
    exact empty_realized
  | cons b q ih =>
    change deg a + max (deg b) (cap q) ≤ 4 at h
    have hb : deg b ≤ 4 := by omega
    change Realized L t z _ (weight a * (bound q + weight b))
      (seed t z p a * (eval t z p q + seed t z p b))
    rw [val_cons p b q hb,mul_add,mul_add,mul_add]
    exact (ih (by omega)).add (atom_realized boundL p hp a b (by omega))

lemma pair_realized (boundL : limit ≤ L) (p : List ℕ) (hp : p ∈ perms) (u v : Q) (h : cap u + cap v ≤ 4) :
    Realized L t z (val p u * val p v) (bound u * bound v) (eval t z p u * eval t z p v) := by
  induction u with
  | nil =>
    rw [val_nil]
    change Realized L t z (0 * _) (0 * _) (0 * _)
    rw [zero_mul,zero_mul,zero_mul]
    exact empty_realized
  | cons b q ih =>
    change max (deg b) (cap q) + cap v ≤ 4 at h
    change Realized L t z _ ((bound q + weight b) * bound v)
      ((eval t z p q + seed t z p b) * eval t z p v)
    rw [val_cons p b q (by omega),add_mul,add_mul,add_mul]
    exact (ih (by omega)).add (right_realized boundL p hp b v (by omega))

lemma fold_realized {ι : Type} (ps : List ι) (v b : ι → ℕ) (s : ι → ℝ)
    (h : ∀ i ∈ ps, Realized L t z (v i) (b i) (s i)) :
    Realized L t z (ps.foldr (fun i j => j + v i) 0)
      (ps.foldr (fun i j => j + b i) 0) (ps.foldr (fun i j => j + s i) 0) := by
  induction ps with
  | nil => exact empty_realized
  | cons i ps ih =>
    rw [List.foldr_cons,List.foldr_cons,List.foldr_cons]
    exact (ih (fun j hj => h j (List.mem_cons_of_mem _ hj))).add (h i (List.mem_cons_self ..))

lemma fold_const {ι : Type} (ps : List ι) (k : ℕ) :
    ps.foldr (fun _ j => j + k) 0 = ps.length * k := by
  induction ps with
  | nil => simp
  | cons i ps ih => rw [List.foldr_cons,List.length_cons,ih,Nat.succ_mul]

lemma bundle_realized (boundL : limit ≤ L) (p : List ℕ) (hp : p ∈ perms) (a : Bool) (U : Bundle)
    (h : ∀ i ∈ U, cap i.1 + cap (pick a i) ≤ 4) :
    Realized L t z (expand a U p) (size a U) (side t z a U p) := by
  exact fold_realized U (fun i => val p i.1 * val p (pick a i))
    (fun i => bound i.1 * bound (pick a i))
    (fun i => eval t z p i.1 * eval t z p (pick a i))
    (fun i hi => pair_realized boundL p hp i.1 (pick a i) (h i hi))

lemma aggregate_realized (boundL : limit ≤ L) (ps : List (List ℕ)) (hp : ∀ p ∈ ps, p ∈ perms)
    (a : Bool) (U : Bundle) (h : ∀ i ∈ U, cap i.1 + cap (pick a i) ≤ 4) :
    Realized L t z (ps.foldr (fun p x => x + expand a U p) 0) (ps.length * size a U)
      (ps.foldr (fun p x => x + side t z a U p) 0) := by
  rw [← fold_const ps (size a U)]
  exact fold_realized ps (expand a U) (fun _ => size a U) (side t z a U)
    (fun p hq => bundle_realized boundL p (hp p hq) a U h)

lemma comparison {m : ℕ} (hmdef : m = 2^29 * (((2^30)^L - 1) / (2^30 - 1)))
    {u v b d : ℕ} {r s : ℝ}
    (hr : Realized L t z u b r) (hs : Realized L t z v d s)
    (hb : b < 2^29) (hd : d < 2^29)
    (hm : (m + u - v) &&& m = m) (ht : 0 ≤ t) (hz : ∀ i, 0 ≤ z i) :
    s ≤ r := by
  obtain ⟨f,hf,h₁,h₂⟩ := hr
  obtain ⟨g,hg,h₃,h₄⟩ := hs
  have hm' : m &&& (m + u - v) = m := (Nat.and_comm ..).trans hm
  rw [hmdef,h₁,h₃] at hm'
  have h := lane_compare f g (fun i hi => lt_of_le_of_lt (hf i hi) hb)
    (fun i hi => lt_of_le_of_lt (hg i hi) hd) hm'
  rw [h₂,h₄]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (h i (mem_range.mp hi))) (moment_nn hz ht i)

end RC.Hub
