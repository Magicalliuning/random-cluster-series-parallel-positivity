import HubDumbbellOrbitsB

noncomputable section
namespace RC.Hub

private lemma val2_append (p q : Q) : val2 (p ++ q) = val2 p + val2 q := by
  induction p with
  | nil => simp [val2]
  | cons a rest ih =>
    unfold val2 at ih ⊢
    simp only [List.cons_append, List.foldr_cons]
    rw [ih]; omega

private lemma bound2_append (p q : Q) : bound2 (p ++ q) = bound2 p + bound2 q := by
  induction p with
  | nil => simp [bound2]
  | cons a rest ih =>
    unfold bound2 at ih ⊢
    simp only [List.cons_append, List.foldr_cons]
    rw [ih]; omega

private lemma degOk6_append (p q : Q) : degOk6 (p ++ q) = (degOk6 p && degOk6 q) := by
  simp [degOk6, List.all_append]

private lemma idxOk_append (p q : Q) : idxOk (p ++ q) = (idxOk p && idxOk q) := by
  simp [idxOk, List.all_append]

/-- Linear-pass summary (degOk, idxOk, bound2, val2) without concatenating large lists. -/
def sumQ (q : Q) : Bool × Bool × ℕ × ℕ :=
  (degOk6 q, idxOk q, bound2 q, val2 q)

def combSum (a b : Bool × Bool × ℕ × ℕ) : Bool × Bool × ℕ × ℕ :=
  (a.1 && b.1, a.2.1 && b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

private lemma sumQ_append (p q : Q) : sumQ (p ++ q) = combSum (sumQ p) (sumQ q) := by
  simp [sumQ, combSum, degOk6_append, idxOk_append, bound2_append, val2_append]

def sumFiberAux (pairs : List (ℕ × ℕ)) : (Bool × Bool × ℕ × ℕ) × (Bool × Bool × ℕ × ℕ) :=
  pairs.foldr (fun (m1, m2) acc =>
    let sp := phiSpec (opLaw0Spec m1) (opLaw1Spec m2)
    (combSum acc.1 (sumQ sp.1), combSum acc.2 (sumQ sp.2)))
    ((true, true, 0, 0), (true, true, 0, 0))

private lemma sumFiberAux_eq (pairs : List (ℕ × ℕ)) :
    let sp := pairs.foldr (fun (m1, m2) acc => addSpec acc (phiSpec (opLaw0Spec m1) (opLaw1Spec m2))) ([], [])
    (sumQ sp.1, sumQ sp.2) = sumFiberAux pairs := by
  induction pairs with
  | nil => simp [sumFiberAux, sumQ, degOk6, idxOk, bound2, val2]
  | cons p rest ih =>
    rcases p with ⟨m1, m2⟩
    dsimp only at ih ⊢
    rw [List.foldr_cons]
    change (sumQ (_ ++ _), sumQ (_ ++ _)) =
      (combSum (sumFiberAux rest).1 _, combSum (sumFiberAux rest).2 _)
    rw [sumQ_append, sumQ_append, Prod.ext_iff] at *
    dsimp only at ih
    rw [ih.1, ih.2]
    exact ⟨rfl, rfl⟩

def sumPeelNeg (R : List PeelItem) : Bool × Bool × ℕ × ℕ :=
  R.foldr (fun (aid, pi, qsh, mult) acc =>
    combSum (sumQ (scaleQ mult (shiftQ qsh (permQ (getPerm pi) (baseAtomSpec aid).2)))) acc)
    (true, true, 0, 0)

def sumPeelPos (R : List PeelItem) : Bool × Bool × ℕ × ℕ :=
  R.foldr (fun (aid, pi, qsh, mult) acc =>
    combSum (sumQ (scaleQ mult (shiftQ qsh (permQ (getPerm pi) (baseAtomSpec aid).1)))) acc)
    (true, true, 0, 0)

private lemma sumPeelNeg_eq (R : List PeelItem) : sumQ (peelNeg R) = sumPeelNeg R := by
  induction R with
  | nil => simp [peelNeg, sumPeelNeg, sumQ, degOk6, idxOk, bound2, val2]
  | cons it rest ih =>
    rcases it with ⟨aid, pi, qsh, mult⟩
    unfold peelNeg sumPeelNeg at ih ⊢
    simp only [List.flatMap_cons, List.foldr_cons, sumQ_append]
    rw [ih]

private lemma sumPeelPos_eq (R : List PeelItem) : sumQ (peelPos R) = sumPeelPos R := by
  induction R with
  | nil => simp [peelPos, sumPeelPos, sumQ, degOk6, idxOk, bound2, val2]
  | cons it rest ih =>
    rcases it with ⟨aid, pi, qsh, mult⟩
    unfold peelPos sumPeelPos at ih ⊢
    simp only [List.flatMap_cons, List.foldr_cons, sumQ_append]
    rw [ih]

def checkPeelEntryFast (e : PeelEntry) : Bool :=
  let sf := sumFiberAux (degPairsAux e.1)
  let sp := combSum sf.1 (sumPeelNeg e.2)
  let sr := combSum sf.2 (sumPeelPos e.2)
  sp.1 && sp.2.1 && sr.1 && sr.2.1 &&
  decide (sp.2.2.1 < 2 ^ 19) && decide (sr.2.2.1 < 2 ^ 19) &&
  ((mask20 + sp.2.2.2 - sr.2.2.2) &&& mask20 == mask20)

private lemma checkPeelEntryFast_eq (e : PeelEntry) :
    checkPeelEntryFast e = checkPeelEntry e := by
  unfold checkPeelEntryFast checkPeelEntry
  have hf := sumFiberAux_eq (degPairsAux e.1)
  change (sumQ (fiberSpec e.1).1, sumQ (fiberSpec e.1).2) = sumFiberAux (degPairsAux e.1) at hf
  rw [← hf, ← sumPeelNeg_eq e.2, ← sumPeelPos_eq e.2]
  dsimp only
  rw [← sumQ_append, ← sumQ_append]
  rfl

def peelBatch9a : List PeelEntry := [
  ([0, 2, 2, 2, 1, 2, 1, 1], []),
  ([0, 2, 2, 2, 1, 2, 1, 2], []),
  ([0, 2, 2, 2, 1, 2, 2, 2], []),
  ([0, 2, 2, 2, 2, 0, 2, 2], []),
  ([0, 2, 2, 2, 2, 1, 1, 1], []),
  ([0, 2, 2, 2, 2, 1, 1, 2], []),
  ([0, 2, 2, 2, 2, 1, 2, 2], []),
  ([0, 2, 2, 2, 2, 2, 0, 2], []),
  ([0, 2, 2, 2, 2, 2, 1, 1], []),
  ([0, 2, 2, 2, 2, 2, 1, 2], []),
  ([0, 2, 2, 2, 2, 2, 2, 2], [])
]
set_option maxHeartbeats 8000000 in
theorem peelBatch9a_ok : peelBatch9a.all checkPeelEntryFast = true := by decide +kernel

def peelBatch9b1 : List PeelEntry := [
  ([1, 1, 1, 1, 1, 1, 1, 1], [(20,0,3,2),(18,0,2,4),(18,2,2,4),(18,4,2,4),(18,5,2,4),(19,0,1,8),(19,1,1,8),(19,2,1,8),(19,3,1,8)])
]
set_option maxHeartbeats 8000000 in
theorem peelBatch9b1_ok : peelBatch9b1.all checkPeelEntryFast = true := by decide +kernel

def peelBatch9b2 : List PeelEntry := [
  ([1, 1, 1, 1, 1, 1, 1, 2], [(18,5,3,4),(19,1,2,8),(19,3,2,8)]),
  ([1, 1, 1, 1, 1, 1, 2, 2], []),
  ([1, 1, 1, 1, 1, 2, 1, 2], [(19,3,3,8)]),
  ([1, 1, 1, 1, 1, 2, 2, 2], []),
  ([1, 1, 1, 1, 2, 2, 2, 2], []),
  ([1, 1, 1, 2, 1, 1, 1, 2], [(18,5,4,2),(19,1,3,4),(19,3,3,4)])
]
set_option maxHeartbeats 8000000 in
theorem peelBatch9b2_ok : peelBatch9b2.all checkPeelEntryFast = true := by decide +kernel

def peelBatch9c : List PeelEntry := [
  ([1, 1, 1, 2, 1, 1, 2, 1], []),
  ([1, 1, 1, 2, 1, 1, 2, 2], []),
  ([1, 1, 1, 2, 1, 2, 1, 2], [(19,3,4,4)]),
  ([1, 1, 1, 2, 1, 2, 2, 1], []),
  ([1, 1, 1, 2, 1, 2, 2, 2], []),
  ([1, 1, 1, 2, 2, 2, 1, 1], []),
  ([1, 1, 1, 2, 2, 2, 1, 2], []),
  ([1, 1, 1, 2, 2, 2, 2, 1], []),
  ([1, 1, 1, 2, 2, 2, 2, 2], []),
  ([1, 1, 2, 2, 1, 1, 2, 2], []),
  ([1, 1, 2, 2, 1, 2, 1, 2], []),
  ([1, 1, 2, 2, 1, 2, 2, 2], []),
  ([1, 1, 2, 2, 2, 2, 1, 1], [])
]
set_option maxHeartbeats 8000000 in
theorem peelBatch9c_ok : peelBatch9c.all checkPeelEntryFast = true := by decide +kernel

def peelBatch9d : List PeelEntry := [
  ([1, 1, 2, 2, 2, 2, 1, 2], []),
  ([1, 1, 2, 2, 2, 2, 2, 2], []),
  ([1, 2, 1, 2, 1, 2, 1, 2], [(19,3,5,2)]),
  ([1, 2, 1, 2, 1, 2, 2, 1], []),
  ([1, 2, 1, 2, 1, 2, 2, 2], []),
  ([1, 2, 1, 2, 2, 1, 2, 1], []),
  ([1, 2, 1, 2, 2, 1, 2, 2], []),
  ([1, 2, 1, 2, 2, 2, 2, 2], []),
  ([1, 2, 2, 2, 1, 2, 2, 2], []),
  ([1, 2, 2, 2, 2, 1, 2, 2], []),
  ([1, 2, 2, 2, 2, 2, 1, 2], []),
  ([1, 2, 2, 2, 2, 2, 2, 2], []),
  ([2, 2, 2, 2, 2, 2, 2, 2], [])
]
set_option maxHeartbeats 8000000 in
theorem peelBatch9d_ok : peelBatch9d.all checkPeelEntryFast = true := by decide +kernel

def peelBatch9All : List PeelEntry :=
  peelBatch9a ++ peelBatch9b1 ++ peelBatch9b2 ++ peelBatch9c ++ peelBatch9d

theorem peelBatch9All_ok : peelBatch9All.all checkPeelEntry = true := by
  have hf : peelBatch9All.all checkPeelEntryFast = true := by
    simp only [peelBatch9All, List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨peelBatch9a_ok, peelBatch9b1_ok⟩, peelBatch9b2_ok⟩, peelBatch9c_ok⟩, peelBatch9d_ok⟩
  rw [List.all_eq_true] at hf ⊢
  intro e he
  rw [← checkPeelEntryFast_eq]
  exact hf e he

def allPeelEntries : List PeelEntry :=
  peelBatch0 ++ peelBatch1 ++ peelBatch2 ++ peelBatch3 ++ peelBatch4 ++
  peelBatch5 ++ peelBatch6 ++ peelBatch7 ++ peelBatch8 ++ peelBatch9All

theorem allPeelEntries_ok : allPeelEntries.all checkPeelEntry = true := by
  simp only [allPeelEntries, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨peelBatch0_ok, peelBatch1_ok⟩, peelBatch2_ok⟩, peelBatch3_ok⟩, peelBatch4_ok⟩,
    peelBatch5_ok⟩, peelBatch6_ok⟩, peelBatch7_ok⟩, peelBatch8_ok⟩, peelBatch9All_ok⟩

theorem peelOrbit_nonneg {q : ℝ} {z : ℕ → ℝ} (H : Eligible q z)
    (e : PeelEntry) (he : e ∈ allPeelEntries) : 0 ≤ fiberCoeff e.1 q z :=
  fiberCoeff_nonneg_of_checkPeel H e (List.all_eq_true.mp allPeelEntries_ok e he)

end RC.Hub
