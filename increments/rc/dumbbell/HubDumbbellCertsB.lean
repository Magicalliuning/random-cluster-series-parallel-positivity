import HubDumbbellCertsB1

noncomputable section
namespace RC.Hub

def invPermIdx : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 6
  | 6 => 5
  | 7 => 7
  | _ => 0

lemma permute_invPerm (pi : ℕ) (z : ℕ → ℝ) :
    ∀ i < 15, permute (getPerm pi) (permute (getPerm (invPermIdx pi)) z) i = z i := by
  have h : ∀ p ∈ List.range 8, ∀ i ∈ List.range 15,
      turn (getPerm (invPermIdx p)) (turn (getPerm p) i) = i := by decide +kernel
  intro i hi
  by_cases hp : pi < 8
  · unfold permute; rw [h pi (List.mem_range.mpr hp) i (List.mem_range.mpr hi)]
  · have h1 : getPerm pi = id4 := by unfold getPerm; rw [List.getElem?_eq_none (by simp [perms]; omega)]; rfl
    have h2 : invPermIdx pi = 0 := by unfold invPermIdx; split <;> omega
    rw [h1, h2]; unfold permute getPerm
    have hid' : ∀ j ∈ List.range 15, turn (perms[0]?.getD id4) (turn id4 j) = j := by decide +kernel
    rw [hid' i (List.mem_range.mpr hi)]

lemma eval7_congr_idx {t : ℝ} {z₁ z₂ : ℕ → ℝ} (p : Q) (hp : idxOk p = true)
    (hz : ∀ i < 15, z₁ i = z₂ i) : eval7 t z₁ p = eval7 t z₂ p := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    simp only [idxOk, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [eval7_cons, ih hp.2]
    unfold seed7; rw [hz _ hp.1.1, hz _ hp.1.2]

structure CertRefEntry where
  cd : List ℕ
  permIdx : ℕ
  qShift : ℕ
  scalarGcd : ℕ
  formIdx : ℕ

def checkCertRef (e : CertRefEntry) : Bool :=
  let fc := getFormCert e.formIdx
  let a1 := permQ (getPerm e.permIdx) (fiberSpec e.cd).1 ++ scaleQ e.scalarGcd (shiftQ e.qShift fc.cNeg)
  let a2 := permQ (getPerm e.permIdx) (fiberSpec e.cd).2 ++ scaleQ e.scalarGcd (shiftQ e.qShift fc.cPos)
  degOk6 a1 && idxOk a1 && degOk6 a2 && idxOk a2 &&
  decide (bound2 a1 < 2 ^ 19) && decide (bound2 a2 < 2 ^ 19) &&
  (val2 a1 == val2 a2) &&
  idxOk (fiberSpec e.cd).1 && idxOk (fiberSpec e.cd).2

private lemma val2_app (p q : Q) : val2 (p ++ q) = val2 p + val2 q := by
  induction p with
  | nil => simp [val2]
  | cons a rest ih =>
    unfold val2 at ih ⊢
    simp only [List.cons_append, List.foldr_cons]
    rw [ih]; omega

private lemma bound2_app (p q : Q) : bound2 (p ++ q) = bound2 p + bound2 q := by
  induction p with
  | nil => simp [bound2]
  | cons a rest ih =>
    unfold bound2 at ih ⊢
    simp only [List.cons_append, List.foldr_cons]
    rw [ih]; omega

private lemma sumQ_app (p q : Q) : sumQ (p ++ q) = combSum (sumQ p) (sumQ q) := by
  simp [sumQ, combSum, degOk6, idxOk, List.all_append, bound2_app, val2_app]

private lemma idxOk_app (p q : Q) : idxOk (p ++ q) = (idxOk p && idxOk q) := by
  simp [idxOk, List.all_append]

private lemma permQ_app (pm : List ℕ) (p q : Q) : permQ pm (p ++ q) = permQ pm p ++ permQ pm q := by
  simp [permQ, List.map_append]

def sumPermFiberAux (pm : List ℕ) (pairs : List (ℕ × ℕ)) :
    ((Bool × Bool × ℕ × ℕ) × Bool) × ((Bool × Bool × ℕ × ℕ) × Bool) :=
  pairs.foldr (fun (m1, m2) acc =>
    let sp := phiSpec (opLaw0Spec m1) (opLaw1Spec m2)
    ((combSum acc.1.1 (sumQ (permQ pm sp.1)), acc.1.2 && idxOk sp.1),
     (combSum acc.2.1 (sumQ (permQ pm sp.2)), acc.2.2 && idxOk sp.2)))
    (((true, true, 0, 0), true), ((true, true, 0, 0), true))

private lemma sumPermFiberAux_eq (pm : List ℕ) (pairs : List (ℕ × ℕ)) :
    let sp := pairs.foldr (fun (m1, m2) acc => addSpec acc (phiSpec (opLaw0Spec m1) (opLaw1Spec m2))) ([], [])
    ((sumQ (permQ pm sp.1), idxOk sp.1), (sumQ (permQ pm sp.2), idxOk sp.2)) =
      sumPermFiberAux pm pairs := by
  induction pairs with
  | nil => simp [sumPermFiberAux, sumQ, permQ, degOk6, idxOk, bound2, val2]
  | cons p rest ih =>
    rcases p with ⟨m1, m2⟩
    dsimp only at ih ⊢
    rw [List.foldr_cons]
    change ((sumQ (permQ pm (_ ++ _)), idxOk (_ ++ _)),
            (sumQ (permQ pm (_ ++ _)), idxOk (_ ++ _))) =
      ((combSum (sumPermFiberAux pm rest).1.1 _, (sumPermFiberAux pm rest).1.2 && _),
       (combSum (sumPermFiberAux pm rest).2.1 _, (sumPermFiberAux pm rest).2.2 && _))
    rw [permQ_app, permQ_app, sumQ_app, sumQ_app, idxOk_app, idxOk_app]
    have ih1 := congrArg Prod.fst ih
    have ih2 := congrArg Prod.snd ih
    rw [Prod.ext_iff] at ih1 ih2
    dsimp only at ih1 ih2
    rw [ih1.1, ih1.2, ih2.1, ih2.2]

def checkCertRefFast (e : CertRefEntry) : Bool :=
  let fc := getFormCert e.formIdx
  let sf := sumPermFiberAux (getPerm e.permIdx) (degPairsAux e.cd)
  let s1 := combSum sf.1.1 (sumQ (scaleQ e.scalarGcd (shiftQ e.qShift fc.cNeg)))
  let s2 := combSum sf.2.1 (sumQ (scaleQ e.scalarGcd (shiftQ e.qShift fc.cPos)))
  s1.1 && s1.2.1 && s2.1 && s2.2.1 &&
  decide (s1.2.2.1 < 2 ^ 19) && decide (s2.2.2.1 < 2 ^ 19) &&
  (s1.2.2.2 == s2.2.2.2) &&
  sf.1.2 && sf.2.2

private lemma checkCertRefFast_eq (e : CertRefEntry) :
    checkCertRefFast e = checkCertRef e := by
  unfold checkCertRefFast checkCertRef
  have hf := sumPermFiberAux_eq (getPerm e.permIdx) (degPairsAux e.cd)
  change ((sumQ (permQ (getPerm e.permIdx) (fiberSpec e.cd).1), idxOk (fiberSpec e.cd).1),
          (sumQ (permQ (getPerm e.permIdx) (fiberSpec e.cd).2), idxOk (fiberSpec e.cd).2)) =
    sumPermFiberAux (getPerm e.permIdx) (degPairsAux e.cd) at hf
  rw [← hf]
  dsimp only
  rw [← sumQ_app, ← sumQ_app]
  rfl

def certRefs0 : List CertRefEntry := [
  ⟨[0, 0, 1, 1, 1, 1, 0, 0], 0, 0, 1, 45⟩,
  ⟨[0, 0, 1, 1, 1, 1, 0, 1], 0, 0, 1, 5⟩,
  ⟨[0, 0, 1, 1, 1, 1, 1, 1], 0, 0, 1, 26⟩,
  ⟨[0, 0, 1, 1, 1, 2, 0, 0], 4, 0, 1, 0⟩,
  ⟨[0, 0, 1, 1, 1, 2, 0, 1], 6, 0, 1, 6⟩,
  ⟨[0, 0, 1, 1, 1, 2, 1, 1], 4, 0, 1, 27⟩,
  ⟨[0, 0, 1, 2, 1, 1, 0, 1], 0, 0, 1, 7⟩,
  ⟨[0, 0, 1, 2, 1, 1, 1, 0], 0, 0, 1, 8⟩,
  ⟨[0, 0, 1, 2, 1, 1, 1, 1], 1, 1, 1, 9⟩,
  ⟨[0, 0, 1, 2, 1, 2, 0, 0], 0, 0, 1, 1⟩,
  ⟨[0, 0, 1, 2, 1, 2, 0, 1], 0, 0, 1, 10⟩,
  ⟨[0, 0, 1, 2, 1, 2, 1, 0], 4, 0, 1, 11⟩,
  ⟨[0, 0, 1, 2, 1, 2, 1, 1], 6, 1, 1, 12⟩,
  ⟨[0, 1, 0, 1, 1, 0, 1, 0], 0, 0, 1, 46⟩,
  ⟨[0, 1, 0, 1, 1, 0, 1, 1], 0, 0, 1, 13⟩,
  ⟨[0, 1, 0, 1, 1, 0, 2, 0], 1, 0, 1, 2⟩,
  ⟨[0, 1, 0, 1, 1, 0, 2, 1], 1, 0, 1, 14⟩,
  ⟨[0, 1, 0, 1, 1, 1, 1, 1], 2, 0, 1, 28⟩
]
set_option maxHeartbeats 8000000 in
theorem certRefs0_ok : certRefs0.all checkCertRefFast = true := by decide +kernel

def certRefs1 : List CertRefEntry := [
  ⟨[0, 1, 0, 1, 1, 1, 2, 0], 4, 0, 1, 15⟩,
  ⟨[0, 1, 0, 1, 1, 1, 2, 1], 0, 0, 1, 29⟩,
  ⟨[0, 1, 0, 2, 1, 0, 1, 1], 2, 0, 1, 16⟩,
  ⟨[0, 1, 0, 2, 1, 0, 2, 0], 0, 0, 1, 3⟩,
  ⟨[0, 1, 0, 2, 1, 0, 2, 1], 0, 1, 1, 3⟩,
  ⟨[0, 1, 0, 2, 1, 1, 1, 0], 2, 0, 1, 17⟩,
  ⟨[0, 1, 0, 2, 1, 1, 1, 1], 4, 0, 1, 30⟩,
  ⟨[0, 1, 0, 2, 1, 1, 2, 0], 1, 0, 1, 18⟩,
  ⟨[0, 1, 0, 2, 1, 1, 2, 1], 1, 1, 1, 18⟩,
  ⟨[0, 1, 0, 2, 2, 0, 1, 0], 2, 0, 1, 4⟩,
  ⟨[0, 1, 0, 2, 2, 0, 1, 1], 2, 0, 1, 19⟩,
  ⟨[0, 1, 0, 2, 2, 1, 1, 0], 5, 0, 1, 18⟩,
  ⟨[0, 1, 0, 2, 2, 1, 1, 1], 4, 1, 1, 20⟩,
  ⟨[0, 1, 1, 1, 1, 0, 1, 1], 0, 0, 1, 31⟩,
  ⟨[0, 1, 1, 1, 1, 0, 1, 2], 1, 1, 1, 21⟩,
  ⟨[0, 1, 1, 1, 1, 1, 0, 1], 2, 0, 1, 32⟩,
  ⟨[0, 1, 1, 1, 1, 1, 0, 2], 4, 0, 1, 33⟩,
  ⟨[0, 1, 1, 1, 1, 1, 1, 1], 0, 0, 1, 44⟩
]
set_option maxHeartbeats 8000000 in
theorem certRefs1_ok : certRefs1.all checkCertRefFast = true := by decide +kernel

def certRefs2 : List CertRefEntry := [
  ⟨[0, 1, 1, 1, 1, 1, 1, 2], 1, 1, 1, 34⟩,
  ⟨[0, 1, 1, 1, 1, 2, 0, 1], 0, 0, 1, 35⟩,
  ⟨[0, 1, 1, 1, 1, 2, 1, 1], 4, 1, 1, 36⟩,
  ⟨[0, 1, 1, 1, 2, 0, 1, 1], 2, 0, 1, 37⟩,
  ⟨[0, 1, 1, 1, 2, 1, 0, 1], 4, 0, 1, 38⟩,
  ⟨[0, 1, 1, 2, 1, 0, 2, 1], 0, 2, 1, 3⟩,
  ⟨[0, 1, 1, 2, 1, 1, 1, 1], 1, 1, 1, 39⟩,
  ⟨[0, 1, 1, 2, 1, 1, 2, 0], 1, 1, 1, 18⟩,
  ⟨[0, 1, 1, 2, 1, 1, 2, 1], 1, 2, 1, 18⟩,
  ⟨[0, 1, 1, 2, 1, 2, 0, 1], 0, 1, 1, 22⟩,
  ⟨[0, 1, 1, 2, 1, 2, 1, 0], 6, 1, 1, 12⟩,
  ⟨[0, 1, 1, 2, 1, 2, 1, 1], 6, 2, 1, 23⟩,
  ⟨[0, 1, 1, 2, 2, 0, 1, 1], 3, 1, 1, 20⟩,
  ⟨[0, 1, 1, 2, 2, 1, 1, 0], 1, 0, 1, 40⟩,
  ⟨[0, 1, 1, 2, 2, 1, 1, 1], 1, 1, 1, 41⟩,
  ⟨[0, 2, 1, 1, 1, 1, 0, 2], 0, 1, 1, 24⟩,
  ⟨[0, 2, 1, 1, 1, 1, 1, 1], 0, 1, 1, 42⟩,
  ⟨[0, 2, 1, 1, 1, 1, 1, 2], 1, 2, 1, 25⟩,
  ⟨[1, 1, 1, 2, 1, 2, 1, 1], 3, 2, 1, 43⟩
]
set_option maxHeartbeats 8000000 in
theorem certRefs2_ok : certRefs2.all checkCertRefFast = true := by decide +kernel

def allCertRefs : List CertRefEntry :=
  certRefs0 ++ certRefs1 ++ certRefs2

theorem allCertRefs_ok : allCertRefs.all checkCertRef = true := by
  have hf : allCertRefs.all checkCertRefFast = true := by
    simp only [allCertRefs, List.all_append, Bool.and_eq_true]
    exact ⟨⟨certRefs0_ok, certRefs1_ok⟩, certRefs2_ok⟩
  rw [List.all_eq_true] at hf ⊢
  intro e he
  rw [← checkCertRefFast_eq]
  exact hf e he

theorem certRefOrbit_nonneg {q : ℝ} {z : ℕ → ℝ} (H : Eligible q z)
    (e : CertRefEntry) (he : e ∈ allCertRefs) : 0 ≤ fiberCoeff e.cd q z := by
  have hchk := List.all_eq_true.mp allCertRefs_ok e he
  unfold checkCertRef at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨ha1d, ha1i⟩, ha2d⟩, ha2i⟩, ha1b⟩, ha2b⟩, haeq⟩, hf1i⟩, hf2i⟩
  let z' := permute (getPerm (invPermIdx e.permIdx)) z
  have H' : Eligible q z' := H.rename (getPerm (invPermIdx e.permIdx)) (getPerm_mem _)
  have heq := poly2_eq_of_val2 (t := q) (z := z') ha1d ha1i ha2d ha2i ha1b ha2b haeq
  simp only [eval7_append, eval7_permQ, eval7_scaleQ, eval7_shiftQ] at heq
  have hz1 : eval7 q (permute (getPerm e.permIdx) z') (fiberSpec e.cd).1 =
      eval7 q z (fiberSpec e.cd).1 :=
    eval7_congr_idx _ hf1i (permute_invPerm e.permIdx z)
  have hz2 : eval7 q (permute (getPerm e.permIdx) z') (fiberSpec e.cd).2 =
      eval7 q z (fiberSpec e.cd).2 :=
    eval7_congr_idx _ hf2i (permute_invPerm e.permIdx z)
  rw [hz1, hz2] at heq
  have hfib := eval7_fiberSpec e.cd q z
  have hfc := getFormCert_nonneg H' e.formIdx
  have hsc : 0 ≤ (e.scalarGcd : ℝ) * q ^ e.qShift * (eval7 q z' (getFormCert e.formIdx).cPos -
      eval7 q z' (getFormCert e.formIdx).cNeg) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg H.low.le _)) hfc
  rw [mul_sub, mul_assoc, mul_assoc] at hsc
  linarith

def allCanonOrbits : List (List ℕ) :=
  allPeelEntries.map Prod.fst ++ allCertRefs.map CertRefEntry.cd

theorem canonOrbit_nonneg {q : ℝ} {z : ℕ → ℝ} (H : Eligible q z)
    (cd : List ℕ) (hcd : cd ∈ allCanonOrbits) : 0 ≤ fiberCoeff cd q z := by
  simp only [allCanonOrbits, List.mem_append, List.mem_map] at hcd
  rcases hcd with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · exact peelOrbit_nonneg H e he
  · exact certRefOrbit_nonneg H e he

end RC.Hub
