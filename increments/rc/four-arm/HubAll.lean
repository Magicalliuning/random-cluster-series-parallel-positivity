import HubCopies

/-! The 81 coefficients grouped by the four arm multiplicities.
Each comparison uses the indicated rotation of the analytic
inequalities, or the mixed coefficient certificate. -/
noncomputable section
open Finset
namespace RC.Hub
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

def book (q : ℝ) (z : ℕ → ℝ) : ℕ → Law
  | 3 => w03 q z
  | 5 => w05 q z
  | 6 => w06 q z
  | 7 => w07 q z
  | 9 => w09 q z
  | 10 => w10 q z
  | 11 => w11 q z
  | 12 => w12 q z
  | 13 => w13 q z
  | 14 => w14 q z
  | 15 => w15 q z
  | _ => w00 q z

abbrev Term := (ℕ × ℕ × ℕ × ℕ) × ℝ

variable {q : ℝ} {z : ℕ → ℝ}

lemma minor_0 (H : Eligible q z) :
    0 ≤ (w00 q z).cov := by
  exact (faces H).ca

lemma minor_1 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w00 q z) := by
  have h := (faces H).ca
  unfold phi
  unfold Law.cov at h
  linarith only [h]

lemma minor_2 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w12 q z) := by
  have h := (costs (H.rename [0, 5, 9, 3, 13, 1, 6, 7, 8, 2, 11, 10, 12, 4, 14] (by decide +kernel))).own
  refine h.trans_eq ?_
  simp [phi,w00,w03,w12,turn,permute]
  ring

lemma zero_3 (_H : Eligible q z) :
    0 ≤ (w12 q z).cov := by
  simp [Law.cov,w12]

lemma minor_4 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w10 q z) := by
  have h := (faces (H.rename [0, 2, 1, 3, 4, 9, 6, 12, 8, 5, 11, 10, 7, 13, 14] (by decide +kernel))).ag
  refine h.trans_eq ?_
  simp [phi,w00,w05,w10,turn,permute]
  ring

lemma minor_5 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w06 q z) := by
  have h := (faces (H.rename [0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14] (by decide +kernel))).ag
  refine h.trans_eq ?_
  simp [phi,w00,w05,w06,turn,permute]
  ring

lemma minor_6 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w14 q z) := by
  have h := (faces (H.rename [0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14] (by decide +kernel))).atp
  refine h.trans_eq ?_
  simp [phi,w00,w13,w14,turn,permute]
  ring

lemma minor_7 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w14 q z) + phi (w10 q z) (w12 q z) := by
  have h := (costs (H.rename [0, 9, 5, 3, 13, 2, 6, 12, 8, 1, 10, 11, 7, 4, 14] (by decide +kernel))).two
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w07,w10,w12,w14,turn,permute]
  ring

lemma minor_8 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w14 q z) + phi (w06 q z) (w12 q z) := by
  have h := (costs (H.rename [0, 9, 5, 3, 13, 1, 8, 10, 6, 2, 12, 7, 11, 4, 14] (by decide +kernel))).two
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w06,w07,w12,w14,turn,permute]
  ring

lemma zero_9 (_H : Eligible q z) :
    0 ≤ phi (w12 q z) (w14 q z) := by
  simp [phi,w12,w14]

lemma minor_10 (H : Eligible q z) :
    0 ≤ (w10 q z).cov := by
  have h := (faces (H.rename [0, 2, 1, 3, 4, 9, 6, 12, 8, 5, 11, 10, 7, 13, 14] (by decide +kernel))).cg
  refine h.trans_eq ?_
  simp [Law.cov,w05,w10,turn,permute]
  ring_nf
  simp

lemma minor_11 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w14 q z) + phi (w06 q z) (w10 q z) := by
  have h := (faces (H.rename [0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14] (by decide +kernel))).mixed
  refine h.trans_eq ?_
  simp [phi,w00,w05,w06,w09,w10,w13,w14,turn,permute]
  ring

lemma minor_12 (H : Eligible q z) :
    0 ≤ phi (w10 q z) (w14 q z) := by
  have h := (faces (H.rename [0, 2, 1, 3, 4, 9, 6, 12, 8, 5, 11, 10, 7, 13, 14] (by decide +kernel))).gt
  refine h.trans_eq ?_
  simp [phi,w05,w10,w13,w14,turn,permute]
  ring

lemma minor_13 (H : Eligible q z) :
    0 ≤ (w06 q z).cov := by
  have h := (faces (H.rename [0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14] (by decide +kernel))).cg
  refine h.trans_eq ?_
  simp [Law.cov,w05,w06,turn,permute]
  ring_nf
  simp

lemma minor_14 (H : Eligible q z) :
    0 ≤ phi (w06 q z) (w14 q z) := by
  have h := (faces (H.rename [0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14] (by decide +kernel))).gt
  refine h.trans_eq ?_
  simp [phi,w05,w06,w13,w14,turn,permute]
  ring_nf
  simp

lemma zero_15 (_H : Eligible q z) :
    0 ≤ (w14 q z).cov := by
  simp [Law.cov,w14]

lemma minor_16 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w09 q z) := by
  have h := (faces (H.rename [0, 2, 1, 3, 4, 5, 8, 11, 6, 9, 12, 7, 10, 13, 14] (by decide +kernel))).ag
  refine h.trans_eq ?_
  simp [phi,w00,w05,w09,turn,permute]
  ring

lemma minor_17 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w05 q z) := by
  exact (faces H).ag

lemma minor_18 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w13 q z) := by
  exact (faces H).atp

lemma minor_19 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w13 q z) + phi (w09 q z) (w12 q z) := by
  have h := (costs (H.rename [0, 5, 9, 3, 13, 2, 8, 11, 6, 1, 7, 12, 10, 4, 14] (by decide +kernel))).two
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w07,w09,w12,w13,turn,permute]
  ring

lemma minor_20 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w13 q z) + phi (w05 q z) (w12 q z) := by
  have h := (costs (H.rename [0, 5, 9, 3, 13, 1, 6, 7, 8, 2, 11, 10, 12, 4, 14] (by decide +kernel))).two
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w07,w12,w13,turn,permute]
  ring

lemma zero_21 (_H : Eligible q z) :
    0 ≤ phi (w12 q z) (w13 q z) := by
  simp [phi,w12,w13]

lemma minor_22 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w03 q z) := by
  exact (costs H).own

lemma minor_23 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w11 q z) := by
  have h := (faces (H.rename [0, 5, 9, 3, 13, 2, 8, 11, 6, 1, 7, 12, 10, 4, 14] (by decide +kernel))).atp
  refine h.trans_eq ?_
  simp [phi,w00,w11,w13,turn,permute]
  ring

lemma minor_24 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w11 q z) + phi (w09 q z) (w10 q z) := by
  have h := (faces (H.rename [0, 5, 9, 3, 13, 2, 8, 11, 6, 1, 7, 12, 10, 4, 14] (by decide +kernel))).mixed
  refine h.trans_eq ?_
  simp [phi,w00,w05,w09,w10,w11,w13,turn,permute]
  ring

lemma minor_25 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w07 q z) := by
  have h := (faces (H.rename [0, 5, 9, 3, 13, 1, 6, 7, 8, 2, 11, 10, 12, 4, 14] (by decide +kernel))).atp
  refine h.trans_eq ?_
  simp [phi,w00,w07,w13,turn,permute]
  ring

lemma minor_26 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w15 q z) + phi (w09 q z) (w14 q z) + phi (w10 q z) (w13 q z) + phi (w11 q z) (w12 q z) := by
  have h := (costs (H.rename [0, 5, 9, 3, 13, 2, 8, 11, 6, 1, 7, 12, 10, 4, 14] (by decide +kernel))).three
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w07,w09,w10,w11,w12,w13,w14,w15,turn,permute]
  ring

lemma minor_27 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w07 q z) + phi (w05 q z) (w06 q z) := by
  have h := (faces (H.rename [0, 5, 9, 3, 13, 1, 6, 7, 8, 2, 11, 10, 12, 4, 14] (by decide +kernel))).mixed
  refine h.trans_eq ?_
  simp [phi,w00,w05,w06,w07,w09,w13,turn,permute]
  ring

lemma minor_28 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w15 q z) + phi (w05 q z) (w14 q z) + phi (w06 q z) (w13 q z) + phi (w07 q z) (w12 q z) := by
  have h := (costs (H.rename [0, 5, 9, 3, 13, 1, 6, 7, 8, 2, 11, 10, 12, 4, 14] (by decide +kernel))).three
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w06,w07,w09,w11,w12,w13,w14,w15,turn,permute]
  ring

lemma zero_29 (_H : Eligible q z) :
    0 ≤ phi (w12 q z) (w15 q z) := by
  simp [phi,w12,w15]

lemma zero_30 (_H : Eligible q z) :
    0 ≤ phi (w13 q z) (w14 q z) := by
  simp [phi,w13,w14]

lemma minor_31 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w11 q z) + phi (w03 q z) (w10 q z) := by
  have h := (costs (H.rename [0, 2, 1, 3, 4, 9, 6, 12, 8, 5, 11, 10, 7, 13, 14] (by decide +kernel))).two
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w07,w10,w11,turn,permute]
  ring

lemma minor_32 (H : Eligible q z) :
    0 ≤ phi (w10 q z) (w11 q z) := by
  have h := (faces (H.rename [0, 9, 5, 3, 13, 2, 6, 12, 8, 1, 10, 11, 7, 4, 14] (by decide +kernel))).gt
  refine h.trans_eq ?_
  simp [phi,w05,w10,w11,w13,turn,permute]
  ring

lemma minor_33 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w07 q z) + phi (w03 q z) (w06 q z) := by
  have h := (costs (H.rename [0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14] (by decide +kernel))).two
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w06,w07,turn,permute]
  ring

lemma minor_34 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w15 q z) + phi (w03 q z) (w14 q z) + phi (w06 q z) (w11 q z) + phi (w07 q z) (w10 q z) := by
  have h := (costs (H.rename [0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14] (by decide +kernel))).three
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w06,w07,w09,w10,w11,w13,w14,w15,turn,permute]
  ring

lemma minor_35 (H : Eligible q z) :
    0 ≤ phi (w10 q z) (w15 q z) + phi (w11 q z) (w14 q z) := by
  have h := (costs (H.rename [0, 2, 1, 3, 4, 9, 6, 12, 8, 5, 11, 10, 7, 13, 14] (by decide +kernel))).both
  refine h.trans_eq ?_
  simp [phi,w05,w07,w10,w11,w13,w14,w15,turn,permute]
  ring

lemma minor_36 (H : Eligible q z) :
    0 ≤ phi (w06 q z) (w07 q z) := by
  have h := (faces (H.rename [0, 9, 5, 3, 13, 1, 8, 10, 6, 2, 12, 7, 11, 4, 14] (by decide +kernel))).gt
  refine h.trans_eq ?_
  simp [phi,w05,w06,w07,w13,turn,permute]
  ring

lemma minor_37 (H : Eligible q z) :
    0 ≤ phi (w06 q z) (w15 q z) + phi (w07 q z) (w14 q z) := by
  have h := (costs (H.rename [0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14] (by decide +kernel))).both
  refine h.trans_eq ?_
  simp [phi,w05,w06,w07,w13,w14,w15,turn,permute]
  ring

lemma zero_38 (_H : Eligible q z) :
    0 ≤ phi (w14 q z) (w15 q z) := by
  simp [phi,w14,w15]

lemma minor_39 (H : Eligible q z) :
    0 ≤ (w09 q z).cov := by
  have h := (faces (H.rename [0, 2, 1, 3, 4, 5, 8, 11, 6, 9, 12, 7, 10, 13, 14] (by decide +kernel))).cg
  refine h.trans_eq ?_
  simp [Law.cov,w05,w09,turn,permute]

lemma minor_40 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w13 q z) + phi (w05 q z) (w09 q z) := by
  have h := (faces (H.rename [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (by decide +kernel))).mixed
  refine h.trans_eq ?_
  simp [phi,w00,w05,w09,w13,turn,permute]
  ring

lemma minor_41 (H : Eligible q z) :
    0 ≤ phi (w09 q z) (w13 q z) := by
  have h := (faces (H.rename [0, 2, 1, 3, 4, 5, 8, 11, 6, 9, 12, 7, 10, 13, 14] (by decide +kernel))).gt
  refine h.trans_eq ?_
  simp [phi,w05,w09,w13,turn,permute]
  ring

lemma minor_42 (H : Eligible q z) :
    0 ≤ (w05 q z).cov := by
  exact (faces H).cg

lemma minor_43 (H : Eligible q z) :
    0 ≤ phi (w05 q z) (w13 q z) := by
  exact (faces H).gt

lemma zero_44 (_H : Eligible q z) :
    0 ≤ (w13 q z).cov := by
  simp [Law.cov,w13]

lemma minor_45 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w11 q z) + phi (w03 q z) (w09 q z) := by
  have h := (costs (H.rename [0, 2, 1, 3, 4, 5, 8, 11, 6, 9, 12, 7, 10, 13, 14] (by decide +kernel))).two
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w07,w09,w11,turn,permute]
  ring

lemma minor_46 (H : Eligible q z) :
    0 ≤ phi (w09 q z) (w11 q z) := by
  have h := (faces (H.rename [0, 5, 9, 3, 13, 2, 8, 11, 6, 1, 7, 12, 10, 4, 14] (by decide +kernel))).gt
  refine h.trans_eq ?_
  simp [phi,w05,w09,w11,w13,turn,permute]
  ring

lemma minor_47 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w07 q z) + phi (w03 q z) (w05 q z) := by
  exact (costs H).two

lemma minor_48 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w15 q z) + phi (w03 q z) (w13 q z) + phi (w05 q z) (w11 q z) + phi (w07 q z) (w09 q z) := by
  exact (costs H).three

lemma minor_49 (H : Eligible q z) :
    0 ≤ phi (w09 q z) (w15 q z) + phi (w11 q z) (w13 q z) := by
  have h := (costs (H.rename [0, 2, 1, 3, 4, 5, 8, 11, 6, 9, 12, 7, 10, 13, 14] (by decide +kernel))).both
  refine h.trans_eq ?_
  simp [phi,w05,w07,w09,w11,w13,w15,turn,permute]
  ring

lemma minor_50 (H : Eligible q z) :
    0 ≤ phi (w05 q z) (w07 q z) := by
  have h := (faces (H.rename [0, 5, 9, 3, 13, 1, 6, 7, 8, 2, 11, 10, 12, 4, 14] (by decide +kernel))).gt
  refine h.trans_eq ?_
  simp [phi,w05,w07,w13,turn,permute]
  ring

lemma minor_51 (H : Eligible q z) :
    0 ≤ phi (w05 q z) (w15 q z) + phi (w07 q z) (w13 q z) := by
  exact (costs H).both

lemma zero_52 (_H : Eligible q z) :
    0 ≤ phi (w13 q z) (w15 q z) := by
  simp [phi,w13,w15]

lemma zero_53 (_H : Eligible q z) :
    0 ≤ (w03 q z).cov := by
  simp [Law.cov,w03]

lemma zero_54 (_H : Eligible q z) :
    0 ≤ phi (w03 q z) (w11 q z) := by
  simp [phi,w03,w11]

lemma zero_55 (_H : Eligible q z) :
    0 ≤ (w11 q z).cov := by
  simp [Law.cov,w11]

lemma zero_56 (_H : Eligible q z) :
    0 ≤ phi (w03 q z) (w07 q z) := by
  simp [phi,w03,w07]

lemma zero_57 (_H : Eligible q z) :
    0 ≤ phi (w03 q z) (w15 q z) := by
  simp [phi,w03,w15]

lemma zero_58 (_H : Eligible q z) :
    0 ≤ phi (w07 q z) (w11 q z) := by
  simp [phi,w07,w11]

lemma zero_59 (_H : Eligible q z) :
    0 ≤ phi (w11 q z) (w15 q z) := by
  simp [phi,w11,w15]

lemma zero_60 (_H : Eligible q z) :
    0 ≤ (w07 q z).cov := by
  simp [Law.cov,w07]

lemma zero_61 (_H : Eligible q z) :
    0 ≤ phi (w07 q z) (w15 q z) := by
  simp [phi,w07,w15]

lemma zero_62 (_H : Eligible q z) :
    0 ≤ (w15 q z).cov := by
  simp [Law.cov,w15]

def coefficients (B : ℕ → Law) : List Term :=
  [
    ((0,0,0,0), (B 0).cov),
    ((0,0,0,1), phi (B 0) (B 0)),
    ((0,0,0,2), (B 0).cov),
    ((0,0,1,0), phi (B 0) (B 0)),
    ((0,0,1,1), phi (B 0) (B 0) + phi (B 0) (B 12)),
    ((0,0,1,2), phi (B 0) (B 12)),
    ((0,0,2,0), (B 0).cov),
    ((0,0,2,1), phi (B 0) (B 12)),
    ((0,0,2,2), (B 12).cov),
    ((0,1,0,0), phi (B 0) (B 0)),
    ((0,1,0,1), phi (B 0) (B 0) + phi (B 0) (B 10)),
    ((0,1,0,2), phi (B 0) (B 10)),
    ((0,1,1,0), phi (B 0) (B 0) + phi (B 0) (B 6)),
    ((0,1,1,1), phi (B 0) (B 6) + phi (B 0) (B 10) + phi (B 0) (B 12) + phi (B 0) (B 14)),
    ((0,1,1,2), phi (B 0) (B 14) + phi (B 10) (B 12)),
    ((0,1,2,0), phi (B 0) (B 6)),
    ((0,1,2,1), phi (B 0) (B 14) + phi (B 6) (B 12)),
    ((0,1,2,2), phi (B 12) (B 14)),
    ((0,2,0,0), (B 0).cov),
    ((0,2,0,1), phi (B 0) (B 10)),
    ((0,2,0,2), (B 10).cov),
    ((0,2,1,0), phi (B 0) (B 6)),
    ((0,2,1,1), phi (B 0) (B 14) + phi (B 6) (B 10)),
    ((0,2,1,2), phi (B 10) (B 14)),
    ((0,2,2,0), (B 6).cov),
    ((0,2,2,1), phi (B 6) (B 14)),
    ((0,2,2,2), (B 14).cov),
    ((1,0,0,0), phi (B 0) (B 0)),
    ((1,0,0,1), phi (B 0) (B 0) + phi (B 0) (B 9)),
    ((1,0,0,2), phi (B 0) (B 9)),
    ((1,0,1,0), phi (B 0) (B 0) + phi (B 0) (B 5)),
    ((1,0,1,1), phi (B 0) (B 5) + phi (B 0) (B 9) + phi (B 0) (B 12) + phi (B 0) (B 13)),
    ((1,0,1,2), phi (B 0) (B 13) + phi (B 9) (B 12)),
    ((1,0,2,0), phi (B 0) (B 5)),
    ((1,0,2,1), phi (B 0) (B 13) + phi (B 5) (B 12)),
    ((1,0,2,2), phi (B 12) (B 13)),
    ((1,1,0,0), phi (B 0) (B 0) + phi (B 0) (B 3)),
    ((1,1,0,1), phi (B 0) (B 3) + phi (B 0) (B 9) + phi (B 0) (B 10) + phi (B 0) (B 11)),
    ((1,1,0,2), phi (B 0) (B 11) + phi (B 9) (B 10)),
    ((1,1,1,0), phi (B 0) (B 3) + phi (B 0) (B 5) + phi (B 0) (B 6) + phi (B 0) (B 7)),
    ((1,1,1,1), phi (B 0) (B 15) + phi (B 0) (B 14) + phi (B 0) (B 13) + phi (B 3) (B 12) + phi (B 0) (B 11) + phi (B 5) (B 10) + phi (B 6) (B 9) + phi (B 7) (B 0)),
    ((1,1,1,2), phi (B 0) (B 15) + phi (B 9) (B 14) + phi (B 10) (B 13) + phi (B 11) (B 12)),
    ((1,1,2,0), phi (B 0) (B 7) + phi (B 5) (B 6)),
    ((1,1,2,1), phi (B 0) (B 15) + phi (B 5) (B 14) + phi (B 6) (B 13) + phi (B 7) (B 12)),
    ((1,1,2,2), phi (B 12) (B 15) + phi (B 13) (B 14)),
    ((1,2,0,0), phi (B 0) (B 3)),
    ((1,2,0,1), phi (B 0) (B 11) + phi (B 3) (B 10)),
    ((1,2,0,2), phi (B 10) (B 11)),
    ((1,2,1,0), phi (B 0) (B 7) + phi (B 3) (B 6)),
    ((1,2,1,1), phi (B 0) (B 15) + phi (B 3) (B 14) + phi (B 6) (B 11) + phi (B 7) (B 10)),
    ((1,2,1,2), phi (B 10) (B 15) + phi (B 11) (B 14)),
    ((1,2,2,0), phi (B 6) (B 7)),
    ((1,2,2,1), phi (B 6) (B 15) + phi (B 7) (B 14)),
    ((1,2,2,2), phi (B 14) (B 15)),
    ((2,0,0,0), (B 0).cov),
    ((2,0,0,1), phi (B 0) (B 9)),
    ((2,0,0,2), (B 9).cov),
    ((2,0,1,0), phi (B 0) (B 5)),
    ((2,0,1,1), phi (B 0) (B 13) + phi (B 5) (B 9)),
    ((2,0,1,2), phi (B 9) (B 13)),
    ((2,0,2,0), (B 5).cov),
    ((2,0,2,1), phi (B 5) (B 13)),
    ((2,0,2,2), (B 13).cov),
    ((2,1,0,0), phi (B 0) (B 3)),
    ((2,1,0,1), phi (B 0) (B 11) + phi (B 3) (B 9)),
    ((2,1,0,2), phi (B 9) (B 11)),
    ((2,1,1,0), phi (B 0) (B 7) + phi (B 3) (B 5)),
    ((2,1,1,1), phi (B 0) (B 15) + phi (B 3) (B 13) + phi (B 5) (B 11) + phi (B 7) (B 9)),
    ((2,1,1,2), phi (B 9) (B 15) + phi (B 11) (B 13)),
    ((2,1,2,0), phi (B 5) (B 7)),
    ((2,1,2,1), phi (B 5) (B 15) + phi (B 7) (B 13)),
    ((2,1,2,2), phi (B 13) (B 15)),
    ((2,2,0,0), (B 3).cov),
    ((2,2,0,1), phi (B 3) (B 11)),
    ((2,2,0,2), (B 11).cov),
    ((2,2,1,0), phi (B 3) (B 7)),
    ((2,2,1,1), phi (B 3) (B 15) + phi (B 7) (B 11)),
    ((2,2,1,2), phi (B 11) (B 15)),
    ((2,2,2,0), (B 7).cov),
    ((2,2,2,1), phi (B 7) (B 15)),
    ((2,2,2,2), (B 15).cov)
  ]

theorem all_coefficients (H : Eligible q z) :
    ∀ a ∈ coefficients (book q z), 0 ≤ a.2 := by
  simp only [coefficients,List.forall_mem_cons]
  exact ⟨
    minor_0 H,
    minor_1 H,
    minor_0 H,
    minor_1 H,
    add_nonneg (minor_1 H) (minor_2 H),
    minor_2 H,
    minor_0 H,
    minor_2 H,
    zero_3 H,
    minor_1 H,
    add_nonneg (minor_1 H) (minor_4 H),
    minor_4 H,
    add_nonneg (minor_1 H) (minor_5 H),
    add_nonneg (add_nonneg (add_nonneg (minor_5 H) (minor_4 H)) (minor_2 H)) (minor_6 H),
    minor_7 H,
    minor_5 H,
    minor_8 H,
    zero_9 H,
    minor_0 H,
    minor_4 H,
    minor_10 H,
    minor_5 H,
    minor_11 H,
    minor_12 H,
    minor_13 H,
    minor_14 H,
    zero_15 H,
    minor_1 H,
    add_nonneg (minor_1 H) (minor_16 H),
    minor_16 H,
    add_nonneg (minor_1 H) (minor_17 H),
    add_nonneg (add_nonneg (add_nonneg (minor_17 H) (minor_16 H)) (minor_2 H)) (minor_18 H),
    minor_19 H,
    minor_17 H,
    minor_20 H,
    zero_21 H,
    add_nonneg (minor_1 H) (minor_22 H),
    add_nonneg (add_nonneg (add_nonneg (minor_22 H) (minor_16 H)) (minor_4 H)) (minor_23 H),
    minor_24 H,
    add_nonneg (add_nonneg (add_nonneg (minor_22 H) (minor_17 H)) (minor_5 H)) (minor_25 H),
    fourArm_nonneg H.low H.high H.nn H.sep H.test,
    minor_26 H,
    minor_27 H,
    minor_28 H,
    add_nonneg (zero_29 H) (zero_30 H),
    minor_22 H,
    minor_31 H,
    minor_32 H,
    minor_33 H,
    minor_34 H,
    minor_35 H,
    minor_36 H,
    minor_37 H,
    zero_38 H,
    minor_0 H,
    minor_16 H,
    minor_39 H,
    minor_17 H,
    minor_40 H,
    minor_41 H,
    minor_42 H,
    minor_43 H,
    zero_44 H,
    minor_22 H,
    minor_45 H,
    minor_46 H,
    minor_47 H,
    minor_48 H,
    minor_49 H,
    minor_50 H,
    minor_51 H,
    zero_52 H,
    zero_53 H,
    zero_54 H,
    zero_55 H,
    zero_56 H,
    add_nonneg (zero_57 H) (zero_58 H),
    zero_59 H,
    zero_60 H,
    zero_61 H,
    zero_62 H,
    by simp⟩

end RC.Hub
