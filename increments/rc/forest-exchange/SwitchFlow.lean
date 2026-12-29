import SwitchPath
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
A balanced exchange for lists of arbitrary length. We first expand a
one-color determinant at the transferred edge. The summed divergence
on the complementary coloring cube gives the two-color identity.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Switch
open RC.Rank
variable {V : Type*} {k l : ℕ}

def rest (Z : Ports V (k+1)) (i : Fin (k+1)) : Ports V k :=
  fun j => Z (i.succAbove j)

variable [Finite V] {F : Edges V} {P : Ports V k}

def cof (F : Edges V) (P : Ports V k) (Z : Ports V (k+1)) (i : Fin (k+1)) :=
  (-1 : ℤ)^i.val * vol F P (rest Z i)

omit [Finite V] in
lemma expand (T : Edges V) (e : Port V) (P : Ports V k) (Z : Ports V (k+1)) :
    (Matrix.of fun i j => flux T ((Fin.cons e P : Ports V (k+1)) i) (Z j)).det =
    ∑ i, (-1 : ℤ)^i.val * flux T e (Z i) *
      (Matrix.of fun u v => flux T (P u) (rest Z i v)).det := by
  rw [Matrix.det_succ_row_zero]
  refine sum_congr rfl fun i _ => ?_
  congr 1

lemma vol_laplace {F : Edges V} (P : Ports V k) (Z : Ports V (k+1)) {e : Sym2 V} (he : e ∈ F) :
    vol (F.erase e) (Fin.cons (orient e) P) Z =
      ∑ i, cof F P Z i * flux (extend F P) (orient e) (Z i) := by
  unfold cof vol response
  simp only [erase_iff he, erase_cons he]
  by_cases h : Completes F P
  · simp only [if_pos h,expand,rest]
    apply sum_congr rfl
    intro i _
    ring
  · simp [h]

lemma annihilate (P : Ports V k) (Z : Ports V (k+1)) (F : Edges V) (j : Fin k) :
    ∑ i, cof F P Z i * flux (extend F P) (P j) (Z i) = 0 := by
  by_cases h : Completes F P
  · let M := Matrix.of fun i r => flux (extend F P) ((Fin.cons (P j) P : Ports V (k+1)) i) (Z r)
    have hd : M.det = 0 := Matrix.det_zero_of_row_eq (Fin.succ_ne_zero j)
      (by ext i; simp [M])
    rw [← hd]
    unfold M
    rw [expand]
    refine sum_congr rfl fun i _ => ?_
    rw [cof,vol,if_pos h,response]
    ring
  · simp [cof,vol,h]

theorem edge_flux (F : Edges V) (P : Ports V k) (Z : Ports V (k+1)) (ψ : V → ℤ) :
    (∑ e ∈ F, vol (F.erase e) (Fin.cons (orient e) P) Z * diff ψ (orient e)) =
      ∑ i, cof F P Z i * diff ψ (Z i) := by
  calc
    _ = ∑ e ∈ F, ∑ i, cof F P Z i *
        (flux (extend F P) (orient e) (Z i) * diff ψ (orient e)) := by
      refine sum_congr rfl fun e he => ?_
      rw [vol_laplace P Z he,sum_mul]
      exact sum_congr rfl fun i _ => mul_assoc _ _ _
    _ = _ := by
      rw [sum_comm]
      by_cases h : Completes F P
      · have H : (∑ i, cof F P Z i * (∑ j, flux (extend F P) (P j) (Z i) * diff ψ (P j))) = 0 := by
          simp only [mul_sum, ← mul_assoc]
          rw [sum_comm]
          exact sum_eq_zero (fun j _ => by rw [← sum_mul,annihilate,zero_mul])
        conv_rhs =>
          arg 2
          ext i
          rw [← h.recover ψ (Z i)]
        simp only [mul_add,sum_add_distrib,H,add_zero]
        simp only [mul_sum]
      · simp [cof,vol,h]

lemma vol_potential (F : Edges V) (P : Ports V k) (Z : Ports V (k+1)) :
    ∃ ψ : V → ℤ, ∀ p : Port V, vol F (Fin.cons p P) Z = diff ψ p := by
  by_cases h : Completes F Z
  · let M := fun i : Fin (k+1) => (response F Z (Fin.cons (Z 0) P)).submatrix i.succAbove Fin.succ
    let ψ := fun v => ∑ i, ((-1 : ℤ)^i.val * (M i).det) * cut (extend F Z) (Z i) v
    refine ⟨ψ,fun p => ?_⟩
    rw [vol_comm,vol,if_pos h,Matrix.det_succ_column_zero]
    simp only [ψ,diff,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have hm : (response F Z (Fin.cons p P)).submatrix i.succAbove Fin.succ = M i := by
      ext a b
      simp [response, M, Matrix.submatrix_apply]
    rw [hm]
    simp only [response, Matrix.of_apply, Fin.cons_zero,flux,diff]
    ring
  · exact ⟨fun _ => 0, fun p => by rw [vol_comm,vol,if_neg h,diff,sub_zero]⟩

-- Adapted from @0thomas, sum_transfers, R2 #351913,
-- git blob 1c5de3e722083e64ee2c92fb4b964fe62477c7d6.
lemma sum_transfers {α : Type*} [DecidableEq α] (H : Finset α) (F : Finset α → Finset α → α → ℤ) :
    (∑ R ∈ H.powerset, ∑ e ∈ R, F (R.erase e) (H \ R) e) =
      ∑ R ∈ H.powerset, ∑ e ∈ H \ R, F R ((H \ R).erase e) e := by
  have step (e : α) (he : e ∈ H) :
      (∑ R ∈ H.powerset, if e ∈ R then F (R.erase e) (H \ R) e else 0) =
       ∑ R ∈ H.powerset, if e ∈ H \ R then F R ((H \ R).erase e) e else 0 := by
    let K := H.erase e
    have hn : e ∉ K := notMem_erase _ _
    conv_lhs => arg 1; rw [← insert_erase he]
    conv_rhs => arg 1; rw [← insert_erase he]
    rw [sum_powerset_insert hn,sum_powerset_insert hn,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun R hr => ?_
    have hne : e ∉ R := fun h => hn (mem_powerset.mp hr h)
    have h₁ : H \ insert e R = (H \ R).erase e := by
      ext f
      simp only [mem_sdiff,mem_insert,mem_erase]
      grind
    rw [if_neg hne,if_pos (mem_insert_self _ _),erase_insert hne,h₁,
      if_pos (mem_sdiff.mpr ⟨he,hne⟩),if_neg (notMem_erase _ _),zero_add,add_zero]
  have h := sum_congr rfl step
  rw [sum_comm,sum_comm (s := H)] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun R hr => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powerset.mp hr)]
  · refine sum_congr rfl fun R _ => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sdiff_subset]

def pairing (H : Edges V) (P Z : Ports V k) (Q W : Ports V l) : ℤ :=
  ∑ F ∈ H.powerset, vol F P Z * vol (H \ F) Q W

lemma pairing_flip (H : Edges V) (P Z : Ports V k) (Q W : Ports V l) :
    pairing H P Z Q W = pairing H Q W P Z := by
  unfold pairing
  refine sum_bij' (fun F _ => H \ F) (fun F _ => H \ F)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
  intro F h
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp h),mul_comm]

lemma flow_half (H : Edges V) (P : Ports V k) (Z : Ports V (k+1))
    (Q : Ports V l) (W : Ports V (l+1)) :
    (∑ F ∈ H.powerset, ∑ e ∈ F,
      vol (F.erase e) (Fin.cons (orient e) P) Z * vol (H \ F) (Fin.cons (orient e) Q) W) =
    ∑ i, (-1:ℤ)^i.val * pairing H P (rest Z i) (Fin.cons (Z i) Q) W := by
  simp only [pairing,mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro F _
  obtain ⟨ψ,hψ⟩ := vol_potential (H \ F) Q W
  simp only [hψ]
  rw [edge_flux]
  simp only [cof,mul_assoc]

theorem exchange_identity (H : Edges V) (P : Ports V k) (Z : Ports V (k+1))
    (Q : Ports V l) (W : Ports V (l+1)) :
    (∑ i, (-1:ℤ)^i.val * pairing H P (rest Z i) (Fin.cons (Z i) Q) W) =
    ∑ j, (-1:ℤ)^j.val * pairing H (Fin.cons (W j) P) Z Q (rest W j) := by
  rw [← flow_half]
  have h := sum_transfers H (fun R B e =>
    vol R (Fin.cons (orient e) P) Z * vol B (Fin.cons (orient e) Q) W)
  rw [h]
  conv_rhs =>
    arg 2
    ext j
    rw [pairing_flip]
  rw [← flow_half]
  refine sum_bij' (fun F _ => H \ F) (fun F _ => H \ F)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
  intro F hF
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hF)]
  exact sum_congr rfl fun _ _ => mul_comm _ _

end RC.Switch
