import HubForms

noncomputable section
namespace RC.Hub
set_option maxRecDepth 12000
set_option maxHeartbeats 9000000

def coef0_0 (z : ℕ → ℝ) :=
    ((((((z 1 * z 11 + z 1 * z 12) + z 2 * z 7) + ((z 2 * z 10 + z 3 * z 7) + z 3 * z 10)) + (((z 3 * z 11 + z 3 * z 12) + 4 * z 3 * z 14) + ((2 * z 4 * z 6 + z 4 * z 7) + 2 * z 4 * z 8))) + ((((z 4 * z 10 + z 4 * z 11) + z 4 * z 12) + ((z 5 * z 10 + z 5 * z 12) + 2 * z 6 * z 7)) + (((3 * z 6 * z 10 + 3 * z 6 * z 11) + 2 * z 6 * z 12) + (2 * z 6 * z 13 + 3 * z 6 * z 14)))) + (((((3 * z 7 * z 8 + z 7 * z 9) + 2 * z 7 * z 10) + ((2 * z 7 * z 11 + 2 * z 7 * z 12) + z 7 * z 13)) + (((z 7 * z 14 + 2 * z 8 * z 10) + 2 * z 8 * z 11) + (3 * z 8 * z 12 + 2 * z 8 * z 13))) + ((((3 * z 8 * z 14 + z 9 * z 11) + 2 * z 10 * z 11) + ((2 * z 10 * z 12 + z 10 * z 13) + z 10 * z 14)) + (((2 * z 11 * z 12 + z 11 * z 13) + z 11 * z 14) + (z 12 * z 13 + z 12 * z 14))))) -
    4 * z 4 * z 13

def coef0_1 (z : ℕ → ℝ) :=
    (((((((z 0 * z 7 + z 0 * z 10) + z 0 * z 11) + (z 0 * z 12 + 4 * z 0 * z 14)) + ((4 * z 1 * z 6 + z 1 * z 7) + (4 * z 1 * z 8 + z 1 * z 10))) + ((((z 1 * z 11 + z 1 * z 12) + 2 * z 1 * z 14) + (4 * z 2 * z 6 + z 2 * z 7)) + ((4 * z 2 * z 8 + z 2 * z 10) + (z 2 * z 11 + z 2 * z 12)))) + (((((2 * z 2 * z 14 + 6 * z 3 * z 6) + 5 * z 3 * z 7) + (6 * z 3 * z 8 + 5 * z 3 * z 10)) + ((5 * z 3 * z 11 + 5 * z 3 * z 12) + (4 * z 3 * z 14 + z 4 * z 6))) + ((((z 4 * z 8 + 4 * z 5 * z 6) + z 5 * z 7) + (4 * z 5 * z 8 + z 5 * z 10)) + ((z 5 * z 11 + z 5 * z 12) + (2 * z 5 * z 14 + 4 * z 6 * z 6))))) + ((((((5 * z 6 * z 7 + 12 * z 6 * z 8) + 4 * z 6 * z 9) + (6 * z 6 * z 10 + 6 * z 6 * z 11)) + ((5 * z 6 * z 12 + z 6 * z 13) + (4 * z 6 * z 14 + z 7 * z 7))) + ((((6 * z 7 * z 8 + z 7 * z 9) + 2 * z 7 * z 10) + (2 * z 7 * z 11 + 2 * z 7 * z 12)) + ((z 7 * z 14 + 4 * z 8 * z 8) + (4 * z 8 * z 9 + 5 * z 8 * z 10)))) + (((((5 * z 8 * z 11 + 6 * z 8 * z 12) + z 8 * z 13) + (4 * z 8 * z 14 + z 9 * z 10)) + ((z 9 * z 11 + z 9 * z 12) + (2 * z 9 * z 14 + z 10 * z 10))) + (((2 * z 10 * z 11 + 2 * z 10 * z 12) + (z 10 * z 14 + z 11 * z 11)) + ((2 * z 11 * z 12 + z 12 * z 12) + (z 11 * z 14 + z 12 * z 14)))))) -
    ((((4 * z 1 * z 13 + 4 * z 2 * z 13) + (4 * z 4 * z 5 + z 4 * z 7)) + ((4 * z 4 * z 9 + z 4 * z 10) + z 4 * z 11)) + (((z 4 * z 12 + 4 * z 4 * z 13) + z 7 * z 13) + ((z 10 * z 13 + z 11 * z 13) + z 12 * z 13)))

def coef0_2 (z : ℕ → ℝ) :=
    ((((((6 * z 0 * z 6 + 5 * z 0 * z 7) + (6 * z 0 * z 8 + 5 * z 0 * z 10)) + ((5 * z 0 * z 11 + 5 * z 0 * z 12) + 4 * z 0 * z 14)) + (((z 1 * z 6 + z 1 * z 7) + (z 1 * z 8 + z 1 * z 10)) + ((z 1 * z 11 + z 1 * z 12) + z 1 * z 14))) + ((((z 2 * z 6 + z 2 * z 8) + (z 3 * z 6 + z 3 * z 8)) + ((z 5 * z 6 + z 5 * z 8) + z 5 * z 12)) + (((z 6 * z 6 + 2 * z 6 * z 8) + (z 6 * z 9 + z 6 * z 12)) + ((z 2 * z 7 + z 3 * z 7) + z 5 * z 7)))) + (((((z 6 * z 7 + z 7 * z 8) + (z 7 * z 9 + z 8 * z 8)) + ((z 8 * z 9 + z 8 * z 11) + z 9 * z 11)) + (((z 2 * z 10 + z 3 * z 10) + (z 5 * z 10 + z 6 * z 10)) + ((z 8 * z 10 + z 9 * z 10) + z 2 * z 11))) + ((((z 3 * z 11 + z 5 * z 11) + (z 6 * z 11 + z 2 * z 12)) + ((z 3 * z 12 + z 8 * z 12) + z 9 * z 12)) + (((z 2 * z 14 + z 3 * z 14) + z 5 * z 14) + ((z 6 * z 14 + z 8 * z 14) + z 9 * z 14))))) -
    ((((4 * z 1 * z 5 + 4 * z 1 * z 9) + 2 * z 1 * z 13) + (4 * z 2 * z 5 + 4 * z 2 * z 9)) + ((2 * z 2 * z 13 + 2 * z 4 * z 5) + (2 * z 4 * z 9 + z 4 * z 13)))

def coef0_3 (z : ℕ → ℝ) :=
    (((z 0 * z 6 + z 0 * z 7) + (z 0 * z 8 + z 0 * z 10)) + ((z 0 * z 11 + z 0 * z 12) + z 0 * z 14)) -
    0

def form0 (q : ℝ) (z : ℕ → ℝ) := q^0 * coef0_0 z + q^1 * coef0_1 z + q^2 * coef0_2 z + q^3 * coef0_3 z

lemma formula0 (q : ℝ) (z : ℕ → ℝ) :
    form0 q z = fourArm q z := by
  simp only [form0,coef0_0,coef0_1,coef0_2,coef0_3,fourArm,phi,w00,w03,w05,w06,w07,w09,w10,w11,w12,w13,w14,w15]
  ring

lemma hom0 (q t : ℝ) (h : (1+t)*q = t) (p : List ℕ) (z : ℕ → ℝ) :
    eval t z p A0 - eval t z p B0 =
      (1+t)^3 * form0 q (permute p z) := by
  calc
    _ = (1+t)^3 * t^0 * coef0_0 (permute p z) +
        (1+t)^2 * t^1 * coef0_1 (permute p z) +
        (1+t)^1 * t^2 * coef0_2 (permute p z) +
        (1+t)^0 * t^3 * coef0_3 (permute p z) := by
      simp only [A0,B0,eval,List.foldr_cons,List.foldr_nil,seed,weight,deg,coef0_0,coef0_1,coef0_2,coef0_3,permute]
      push_cast
      ring
    _ = (1+t)^3 * ((1+t)*q)^0 * coef0_0 (permute p z) +
        (1+t)^2 * ((1+t)*q)^1 * coef0_1 (permute p z) +
        (1+t)^1 * ((1+t)*q)^2 * coef0_2 (permute p z) +
        (1+t)^0 * ((1+t)*q)^3 * coef0_3 (permute p z) := by rw [h]
    _ = _ := by unfold form0; ring

end RC.Hub
