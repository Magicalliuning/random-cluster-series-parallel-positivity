import HubForms

noncomputable section
namespace RC.Hub
set_option maxRecDepth 12000
set_option maxHeartbeats 9000000

def coef1_0 (z : ℕ → ℝ) :=
    ((((z 4 * z 7 + z 4 * z 10) + z 4 * z 13) + (z 7 * z 10 + z 7 * z 12)) + (((z 10 * z 10 + z 10 * z 12) + z 10 * z 13) + (z 10 * z 14 + z 12 * z 13))) -
    ((z 1 * z 14 + z 3 * z 14) + (z 6 * z 14 + z 9 * z 14))

def coef1_1 (z : ℕ → ℝ) :=
    (((((z 1 * z 10 + z 1 * z 14) + z 2 * z 7) + ((z 2 * z 10 + z 2 * z 13) + z 3 * z 10)) + (((z 3 * z 14 + z 4 * z 5) + z 4 * z 8) + (z 5 * z 10 + z 5 * z 12))) + ((((z 6 * z 10 + z 6 * z 14) + z 7 * z 8) + (2 * z 8 * z 10 + z 8 * z 12)) + (((z 8 * z 13 + z 8 * z 14) + z 9 * z 10) + (z 9 * z 14 + z 10 * z 11)))) -
    ((((z 0 * z 14 + z 1 * z 11) + z 3 * z 11) + (z 4 * z 7 + z 4 * z 13)) + ((z 6 * z 11 + z 7 * z 12) + (z 9 * z 11 + z 12 * z 13)))

def coef1_2 (z : ℕ → ℝ) :=
    ((((z 0 * z 10 + z 0 * z 14) + (z 1 * z 8 + z 1 * z 11)) + ((z 2 * z 5 + z 2 * z 8) + (z 3 * z 8 + z 3 * z 11))) + (((z 5 * z 8 + z 6 * z 8) + (z 6 * z 11 + z 8 * z 8)) + ((z 8 * z 9 + z 8 * z 11) + z 9 * z 11))) -
    (((z 0 * z 11 + z 2 * z 7) + z 2 * z 13) + (z 4 * z 5 + z 5 * z 12))

def coef1_3 (z : ℕ → ℝ) :=
    (z 0 * z 8 + z 0 * z 11) -
    z 2 * z 5

def form1 (q : ℝ) (z : ℕ → ℝ) := q^0 * coef1_0 z + q^1 * coef1_1 z + q^2 * coef1_2 z + q^3 * coef1_3 z

lemma formula1 (q : ℝ) (z : ℕ → ℝ) :
    form1 q z = Law.upper q (x03 q z) := by
  simp only [form1,coef1_0,coef1_1,coef1_2,coef1_3,Law.upper,Law.cov,x03]
  ring

lemma hom1 (q t : ℝ) (h : (1+t)*q = t) (p : List ℕ) (z : ℕ → ℝ) :
    eval t z p B1 - eval t z p A1 =
      (1+t)^3 * form1 q (permute p z) := by
  calc
    _ = (1+t)^3 * t^0 * coef1_0 (permute p z) +
        (1+t)^2 * t^1 * coef1_1 (permute p z) +
        (1+t)^1 * t^2 * coef1_2 (permute p z) +
        (1+t)^0 * t^3 * coef1_3 (permute p z) := by
      simp only [A1,B1,eval,List.foldr_cons,List.foldr_nil,seed,weight,deg,coef1_0,coef1_1,coef1_2,coef1_3,permute]
      push_cast
      ring
    _ = (1+t)^3 * ((1+t)*q)^0 * coef1_0 (permute p z) +
        (1+t)^2 * ((1+t)*q)^1 * coef1_1 (permute p z) +
        (1+t)^1 * ((1+t)*q)^2 * coef1_2 (permute p z) +
        (1+t)^0 * ((1+t)*q)^3 * coef1_3 (permute p z) := by rw [h]
    _ = _ := by unfold form1; ring

def coef2_0 (z : ℕ → ℝ) :=
    ((z 1 * z 14 + z 3 * z 14) + (z 6 * z 14 + z 9 * z 14)) -
    (((z 4 * z 7 + z 4 * z 10) + z 4 * z 13) + ((z 7 * z 12 + z 10 * z 12) + z 12 * z 13))

def coef2_1 (z : ℕ → ℝ) :=
    (((z 0 * z 14 + z 1 * z 11) + z 3 * z 11) + (z 6 * z 11 + z 9 * z 11)) -
    (((z 2 * z 7 + z 2 * z 10) + (z 2 * z 13 + z 4 * z 5)) + ((z 4 * z 8 + z 5 * z 12) + z 8 * z 12))

def coef2_2 (z : ℕ → ℝ) :=
    z 0 * z 11 -
    (z 2 * z 5 + z 2 * z 8)

def form2 (q : ℝ) (z : ℕ → ℝ) := q^0 * coef2_0 z + q^1 * coef2_1 z + q^2 * coef2_2 z

lemma formula2 (q : ℝ) (z : ℕ → ℝ) :
    form2 q z = Law.fstLower (x03 q z) := by
  simp only [form2,coef2_0,coef2_1,coef2_2,Law.fstLower,Law.cov,x03]
  ring

lemma hom2 (q t : ℝ) (h : (1+t)*q = t) (p : List ℕ) (z : ℕ → ℝ) :
    eval t z p B2 - eval t z p A2 =
      (1+t)^2 * form2 q (permute p z) := by
  calc
    _ = (1+t)^2 * t^0 * coef2_0 (permute p z) +
        (1+t)^1 * t^1 * coef2_1 (permute p z) +
        (1+t)^0 * t^2 * coef2_2 (permute p z) := by
      simp only [A2,B2,eval,List.foldr_cons,List.foldr_nil,seed,weight,deg,coef2_0,coef2_1,coef2_2,permute]
      push_cast
      ring
    _ = (1+t)^2 * ((1+t)*q)^0 * coef2_0 (permute p z) +
        (1+t)^1 * ((1+t)*q)^1 * coef2_1 (permute p z) +
        (1+t)^0 * ((1+t)*q)^2 * coef2_2 (permute p z) := by rw [h]
    _ = _ := by unfold form2; ring

def coef3_0 (z : ℕ → ℝ) :=
    ((z 1 * z 14 + z 3 * z 14) + (z 5 * z 14 + z 8 * z 14)) -
    ((z 4 * z 7 + z 7 * z 10) + (z 7 * z 11 + z 7 * z 13))

def coef3_1 (z : ℕ → ℝ) :=
    (((z 0 * z 14 + z 1 * z 12) + z 3 * z 12) + (z 5 * z 12 + z 8 * z 12)) -
    (((z 2 * z 7 + z 4 * z 6) + z 6 * z 10) + ((z 6 * z 11 + z 6 * z 13) + z 7 * z 9))

def coef3_2 (z : ℕ → ℝ) :=
    z 0 * z 12 -
    (z 2 * z 6 + z 6 * z 9)

def form3 (q : ℝ) (z : ℕ → ℝ) := q^0 * coef3_0 z + q^1 * coef3_1 z + q^2 * coef3_2 z

lemma formula3 (q : ℝ) (z : ℕ → ℝ) :
    form3 q z = Law.sndLower (x13 q z) := by
  simp only [form3,coef3_0,coef3_1,coef3_2,Law.sndLower,Law.cov,x13]
  ring

lemma hom3 (q t : ℝ) (h : (1+t)*q = t) (p : List ℕ) (z : ℕ → ℝ) :
    eval t z p B3 - eval t z p A3 =
      (1+t)^2 * form3 q (permute p z) := by
  calc
    _ = (1+t)^2 * t^0 * coef3_0 (permute p z) +
        (1+t)^1 * t^1 * coef3_1 (permute p z) +
        (1+t)^0 * t^2 * coef3_2 (permute p z) := by
      simp only [A3,B3,eval,List.foldr_cons,List.foldr_nil,seed,weight,deg,coef3_0,coef3_1,coef3_2,permute]
      push_cast
      ring
    _ = (1+t)^2 * ((1+t)*q)^0 * coef3_0 (permute p z) +
        (1+t)^1 * ((1+t)*q)^1 * coef3_1 (permute p z) +
        (1+t)^0 * ((1+t)*q)^2 * coef3_2 (permute p z) := by rw [h]
    _ = _ := by unfold form3; ring

def coef4_0 (z : ℕ → ℝ) :=
    ((((z 4 * z 7 + z 4 * z 10) + (z 4 * z 11 + z 4 * z 12)) + ((z 7 * z 10 + z 7 * z 12) + z 10 * z 10)) + (((z 10 * z 11 + 2 * z 10 * z 12) + z 10 * z 14) + ((z 11 * z 12 + z 12 * z 12) + z 12 * z 14))) -
    ((z 1 * z 14 + z 2 * z 14) + (z 6 * z 14 + z 8 * z 14))

def coef4_1 (z : ℕ → ℝ) :=
    (((((z 1 * z 10 + z 1 * z 12) + (z 1 * z 14 + z 2 * z 10)) + ((z 2 * z 12 + z 2 * z 14) + z 3 * z 7)) + (((z 3 * z 10 + z 3 * z 11) + (z 3 * z 12 + z 4 * z 5)) + ((z 4 * z 9 + z 5 * z 10) + z 5 * z 12))) + ((((z 6 * z 10 + z 6 * z 12) + (z 6 * z 14 + z 7 * z 9)) + ((z 8 * z 10 + z 8 * z 12) + z 8 * z 14)) + (((2 * z 9 * z 10 + z 9 * z 11) + 2 * z 9 * z 12) + ((z 9 * z 14 + z 10 * z 13) + z 12 * z 13)))) -
    (((z 0 * z 14 + z 1 * z 13) + (z 2 * z 13 + z 4 * z 7)) + ((z 4 * z 11 + z 6 * z 13) + z 8 * z 13))

def coef4_2 (z : ℕ → ℝ) :=
    ((((z 0 * z 10 + z 0 * z 12) + (z 0 * z 14 + z 1 * z 9)) + ((z 1 * z 13 + z 2 * z 9) + (z 2 * z 13 + z 3 * z 5))) + (((z 3 * z 9 + z 5 * z 9) + (z 6 * z 9 + z 6 * z 13)) + ((z 8 * z 9 + z 8 * z 13) + (z 9 * z 9 + z 9 * z 13)))) -
    ((z 0 * z 13 + z 3 * z 7) + (z 3 * z 11 + z 4 * z 5))

def coef4_3 (z : ℕ → ℝ) :=
    (z 0 * z 9 + z 0 * z 13) -
    z 3 * z 5

def form4 (q : ℝ) (z : ℕ → ℝ) := q^0 * coef4_0 z + q^1 * coef4_1 z + q^2 * coef4_2 z + q^3 * coef4_3 z

lemma formula4 (q : ℝ) (z : ℕ → ℝ) :
    form4 q z = Law.upper q (x23 q z) := by
  simp only [form4,coef4_0,coef4_1,coef4_2,coef4_3,Law.upper,Law.cov,x23]
  ring

lemma hom4 (q t : ℝ) (h : (1+t)*q = t) (p : List ℕ) (z : ℕ → ℝ) :
    eval t z p B4 - eval t z p A4 =
      (1+t)^3 * form4 q (permute p z) := by
  calc
    _ = (1+t)^3 * t^0 * coef4_0 (permute p z) +
        (1+t)^2 * t^1 * coef4_1 (permute p z) +
        (1+t)^1 * t^2 * coef4_2 (permute p z) +
        (1+t)^0 * t^3 * coef4_3 (permute p z) := by
      simp only [A4,B4,eval,List.foldr_cons,List.foldr_nil,seed,weight,deg,coef4_0,coef4_1,coef4_2,coef4_3,permute]
      push_cast
      ring
    _ = (1+t)^3 * ((1+t)*q)^0 * coef4_0 (permute p z) +
        (1+t)^2 * ((1+t)*q)^1 * coef4_1 (permute p z) +
        (1+t)^1 * ((1+t)*q)^2 * coef4_2 (permute p z) +
        (1+t)^0 * ((1+t)*q)^3 * coef4_3 (permute p z) := by rw [h]
    _ = _ := by unfold form4; ring

def coef5_0 (z : ℕ → ℝ) :=
    ((z 1 * z 14 + z 2 * z 14) + (z 6 * z 14 + z 8 * z 14)) -
    ((z 4 * z 7 + z 4 * z 10) + (z 4 * z 11 + z 4 * z 12))

def coef5_1 (z : ℕ → ℝ) :=
    (((z 0 * z 14 + z 1 * z 13) + z 2 * z 13) + (z 6 * z 13 + z 8 * z 13)) -
    (((z 3 * z 7 + z 3 * z 10) + z 3 * z 11) + ((z 3 * z 12 + z 4 * z 5) + z 4 * z 9))

def coef5_2 (z : ℕ → ℝ) :=
    z 0 * z 13 -
    (z 3 * z 5 + z 3 * z 9)

def form5 (q : ℝ) (z : ℕ → ℝ) := q^0 * coef5_0 z + q^1 * coef5_1 z + q^2 * coef5_2 z

lemma formula5 (q : ℝ) (z : ℕ → ℝ) :
    form5 q z = Law.fstLower (x23 q z) := by
  simp only [form5,coef5_0,coef5_1,coef5_2,Law.fstLower,Law.cov,x23]
  ring

lemma hom5 (q t : ℝ) (h : (1+t)*q = t) (p : List ℕ) (z : ℕ → ℝ) :
    eval t z p B5 - eval t z p A5 =
      (1+t)^2 * form5 q (permute p z) := by
  calc
    _ = (1+t)^2 * t^0 * coef5_0 (permute p z) +
        (1+t)^1 * t^1 * coef5_1 (permute p z) +
        (1+t)^0 * t^2 * coef5_2 (permute p z) := by
      simp only [A5,B5,eval,List.foldr_cons,List.foldr_nil,seed,weight,deg,coef5_0,coef5_1,coef5_2,permute]
      push_cast
      ring
    _ = (1+t)^2 * ((1+t)*q)^0 * coef5_0 (permute p z) +
        (1+t)^1 * ((1+t)*q)^1 * coef5_1 (permute p z) +
        (1+t)^0 * ((1+t)*q)^2 * coef5_2 (permute p z) := by rw [h]
    _ = _ := by unfold form5; ring

def coef6_0 (z : ℕ → ℝ) :=
    ((((((z 2 * z 5 + z 2 * z 6) + z 2 * z 7) + ((z 2 * z 8 + z 2 * z 9) + z 2 * z 10)) + (((z 3 * z 5 + z 3 * z 6) + z 3 * z 7) + ((z 3 * z 8 + z 3 * z 9) + z 3 * z 10))) + ((((z 4 * z 5 + z 4 * z 6) + z 4 * z 7) + ((z 4 * z 8 + z 4 * z 9) + z 4 * z 10)) + (((z 5 * z 8 + z 5 * z 9) + z 5 * z 10) + (z 6 * z 8 + z 6 * z 9)))) + (((((z 6 * z 10 + z 7 * z 8) + z 7 * z 9) + ((z 7 * z 10 + z 8 * z 8) + 2 * z 8 * z 9)) + (((2 * z 8 * z 10 + z 8 * z 11) + z 8 * z 12) + (z 8 * z 13 + z 8 * z 14))) + ((((z 9 * z 9 + 2 * z 9 * z 10) + z 9 * z 11) + ((z 9 * z 12 + z 9 * z 13) + z 9 * z 14)) + (((z 10 * z 10 + z 10 * z 11) + z 10 * z 12) + (z 10 * z 13 + z 10 * z 14))))) -
    (((z 0 * z 11 + z 0 * z 12) + (z 0 * z 13 + z 0 * z 14)) + ((z 1 * z 11 + z 1 * z 12) + (z 1 * z 13 + z 1 * z 14)))

def coef6_1 (z : ℕ → ℝ) :=
    ((((z 0 * z 8 + z 0 * z 9) + (z 0 * z 10 + z 0 * z 11)) + ((z 0 * z 12 + z 0 * z 13) + z 0 * z 14)) + (((z 1 * z 8 + z 1 * z 9) + (z 1 * z 10 + z 1 * z 11)) + ((z 1 * z 12 + z 1 * z 13) + z 1 * z 14))) -
    ((((z 2 * z 5 + z 2 * z 6) + z 2 * z 7) + (z 3 * z 5 + z 3 * z 6)) + ((z 3 * z 7 + z 4 * z 5) + (z 4 * z 6 + z 4 * z 7)))

def form6 (q : ℝ) (z : ℕ → ℝ) := q^0 * coef6_0 z + q^1 * coef6_1 z

lemma formula6 (q : ℝ) (z : ℕ → ℝ) :
    form6 q z = Law.upper q (x0 q z) := by
  simp only [form6,coef6_0,coef6_1,Law.upper,Law.cov,x0]
  ring

lemma hom6 (q t : ℝ) (h : (1+t)*q = t) (p : List ℕ) (z : ℕ → ℝ) :
    eval t z p B6 - eval t z p A6 =
      (1+t)^1 * form6 q (permute p z) := by
  calc
    _ = (1+t)^1 * t^0 * coef6_0 (permute p z) +
        (1+t)^0 * t^1 * coef6_1 (permute p z) := by
      simp only [A6,B6,eval,List.foldr_cons,List.foldr_nil,seed,weight,deg,coef6_0,coef6_1,permute]
      push_cast
      ring
    _ = (1+t)^1 * ((1+t)*q)^0 * coef6_0 (permute p z) +
        (1+t)^0 * ((1+t)*q)^1 * coef6_1 (permute p z) := by rw [h]
    _ = _ := by unfold form6; ring

def coef7_0 (z : ℕ → ℝ) :=
    (((z 0 * z 11 + z 0 * z 12) + (z 0 * z 13 + z 0 * z 14)) + ((z 1 * z 11 + z 1 * z 12) + (z 1 * z 13 + z 1 * z 14))) -
    (((((z 2 * z 5 + z 2 * z 6) + z 2 * z 7) + (z 2 * z 8 + z 2 * z 9)) + ((z 2 * z 10 + z 3 * z 5) + (z 3 * z 6 + z 3 * z 7))) + ((((z 3 * z 8 + z 3 * z 9) + z 3 * z 10) + (z 4 * z 5 + z 4 * z 6)) + ((z 4 * z 7 + z 4 * z 8) + (z 4 * z 9 + z 4 * z 10))))

def form7 (q : ℝ) (z : ℕ → ℝ) := q^0 * coef7_0 z

lemma formula7 (q : ℝ) (z : ℕ → ℝ) :
    form7 q z = Law.fstLower (x0 q z) := by
  simp only [form7,coef7_0,Law.fstLower,Law.cov,x0]
  ring

lemma hom7 (q t : ℝ) (_h : (1+t)*q = t) (p : List ℕ) (z : ℕ → ℝ) :
    eval t z p B7 - eval t z p A7 =
      (1+t)^0 * form7 q (permute p z) := by
  calc
    _ = (1+t)^0 * t^0 * coef7_0 (permute p z) := by
      simp only [A7,B7,eval,List.foldr_cons,List.foldr_nil,seed,weight,deg,coef7_0,permute]
      push_cast
      ring
    _ = _ := by unfold form7; ring

def coef8_0 (z : ℕ → ℝ) :=
    (((z 0 * z 11 + z 0 * z 12) + (z 0 * z 13 + z 0 * z 14)) + ((z 1 * z 11 + z 1 * z 12) + (z 1 * z 13 + z 1 * z 14))) -
    (((((z 2 * z 5 + z 2 * z 6) + z 2 * z 7) + (z 3 * z 5 + z 3 * z 6)) + ((z 3 * z 7 + z 4 * z 5) + (z 4 * z 6 + z 4 * z 7))) + ((((z 5 * z 8 + z 5 * z 9) + z 5 * z 10) + (z 6 * z 8 + z 6 * z 9)) + ((z 6 * z 10 + z 7 * z 8) + (z 7 * z 9 + z 7 * z 10))))

def form8 (q : ℝ) (z : ℕ → ℝ) := q^0 * coef8_0 z

lemma formula8 (q : ℝ) (z : ℕ → ℝ) :
    form8 q z = Law.sndLower (x0 q z) := by
  simp only [form8,coef8_0,Law.sndLower,Law.cov,x0]
  ring

lemma hom8 (q t : ℝ) (_h : (1+t)*q = t) (p : List ℕ) (z : ℕ → ℝ) :
    eval t z p B8 - eval t z p A8 =
      (1+t)^0 * form8 q (permute p z) := by
  calc
    _ = (1+t)^0 * t^0 * coef8_0 (permute p z) := by
      simp only [A8,B8,eval,List.foldr_cons,List.foldr_nil,seed,weight,deg,coef8_0,permute]
      push_cast
      ring
    _ = _ := by unfold form8; ring

def coef9_0 (z : ℕ → ℝ) :=
    ((((z 0 * z 6 + z 0 * z 7) + (z 0 * z 8 + z 0 * z 10)) + ((z 0 * z 11 + z 0 * z 12) + z 0 * z 14)) + (((z 3 * z 6 + z 3 * z 7) + (z 3 * z 8 + z 3 * z 10)) + ((z 3 * z 11 + z 3 * z 12) + z 3 * z 14))) -
    ((((z 1 * z 5 + z 1 * z 9) + z 1 * z 13) + (z 2 * z 5 + z 2 * z 9)) + ((z 2 * z 13 + z 4 * z 5) + (z 4 * z 9 + z 4 * z 13)))

def form9 (q : ℝ) (z : ℕ → ℝ) := q^0 * coef9_0 z

lemma formula9 (q : ℝ) (z : ℕ → ℝ) :
    form9 q z = Law.cov (w00 q z) := by
  simp only [form9,coef9_0,Law.cov,w00]
  ring

lemma hom9 (q t : ℝ) (_h : (1+t)*q = t) (p : List ℕ) (z : ℕ → ℝ) :
    eval t z p B9 - eval t z p A9 =
      (1+t)^0 * form9 q (permute p z) := by
  calc
    _ = (1+t)^0 * t^0 * coef9_0 (permute p z) := by
      simp only [A9,B9,eval,List.foldr_cons,List.foldr_nil,seed,weight,deg,coef9_0,permute]
      push_cast
      ring
    _ = _ := by unfold form9; ring

def coef10_0 (z : ℕ → ℝ) :=
    ((((((z 1 * z 2 + z 1 * z 3) + z 1 * z 8) + ((z 1 * z 9 + z 1 * z 11) + z 1 * z 13)) + (((z 2 * z 3 + z 2 * z 6) + z 2 * z 7) + ((z 2 * z 9 + z 2 * z 13) + z 3 * z 3))) + ((((z 3 * z 4 + z 3 * z 6) + z 3 * z 7) + ((z 3 * z 8 + 2 * z 3 * z 9) + z 3 * z 10)) + (((z 3 * z 11 + z 3 * z 12) + 2 * z 3 * z 13) + (z 3 * z 14 + z 4 * z 9)))) + (((((z 4 * z 13 + z 6 * z 8) + z 6 * z 9) + ((z 6 * z 11 + z 6 * z 13) + z 7 * z 8)) + (((z 7 * z 9 + z 7 * z 11) + z 7 * z 13) + (z 8 * z 9 + z 8 * z 13))) + ((((z 9 * z 9 + z 9 * z 10) + z 9 * z 11) + ((z 9 * z 12 + 2 * z 9 * z 13) + z 9 * z 14)) + (((z 10 * z 13 + z 11 * z 13) + z 12 * z 13) + (z 13 * z 13 + z 13 * z 14))))) -
    (((z 0 * z 4 + z 0 * z 10) + (z 0 * z 12 + z 0 * z 14)) + ((z 4 * z 5 + z 5 * z 10) + (z 5 * z 12 + z 5 * z 14)))

def coef10_1 (z : ℕ → ℝ) :=
    ((((z 0 * z 3 + z 0 * z 4) + (z 0 * z 9 + z 0 * z 10)) + ((z 0 * z 12 + z 0 * z 13) + z 0 * z 14)) + (((z 3 * z 5 + z 4 * z 5) + (z 5 * z 9 + z 5 * z 10)) + ((z 5 * z 12 + z 5 * z 13) + z 5 * z 14))) -
    ((((z 1 * z 2 + z 1 * z 8) + z 1 * z 11) + (z 2 * z 6 + z 2 * z 7)) + ((z 6 * z 8 + z 6 * z 11) + (z 7 * z 8 + z 7 * z 11)))

def form10 (q : ℝ) (z : ℕ → ℝ) := q^0 * coef10_0 z + q^1 * coef10_1 z

lemma formula10 (q : ℝ) (z : ℕ → ℝ) :
    form10 q z = Law.upper q (y0 q z) := by
  simp only [form10,coef10_0,coef10_1,Law.upper,Law.cov,y0]
  ring

lemma hom10 (q t : ℝ) (h : (1+t)*q = t) (p : List ℕ) (z : ℕ → ℝ) :
    eval t z p B10 - eval t z p A10 =
      (1+t)^1 * form10 q (permute p z) := by
  calc
    _ = (1+t)^1 * t^0 * coef10_0 (permute p z) +
        (1+t)^0 * t^1 * coef10_1 (permute p z) := by
      simp only [A10,B10,eval,List.foldr_cons,List.foldr_nil,seed,weight,deg,coef10_0,coef10_1,permute]
      push_cast
      ring
    _ = (1+t)^1 * ((1+t)*q)^0 * coef10_0 (permute p z) +
        (1+t)^0 * ((1+t)*q)^1 * coef10_1 (permute p z) := by rw [h]
    _ = _ := by unfold form10; ring

end RC.Hub
