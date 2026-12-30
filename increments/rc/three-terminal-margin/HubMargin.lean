import HubTripleForm

/-!
The mixed comparison with a specified lower bound on covariance divided
by total mass. No sign assumption on the old covariance is needed.
-/

noncomputable section
namespace RC.Hub.Triple
open Law

def adjusted (r : ℝ) (A B : Law) := phi A B - r * B.Z

lemma closed_total (q : ℝ) (A : Law) :
    (closed q A).Z = q*A.Z + (1-q)*miss A := by
  simp only [closed,Law.Z,miss]
  ring

lemma adjusted_closed (q r : ℝ) (A : Law) :
    adjusted r A (closed q A) = q*(A.cov-r*A.Z) + miss A*(A.J-(1-q)*r) := by
  rw [adjusted,closed_base,closed_total]
  ring

lemma adjusted_pair (q r : ℝ) (A B : Law) :
    phi B (closed q A) + adjusted r A (closed q B) =
      q*adjusted r A B + miss B*(A.J-(1-q)*r) + miss A*B.J := by
  rw [adjusted,← add_sub_assoc,closed_pair,closed_total,adjusted]
  ring

lemma adjusted_aligned {r : ℝ} {A B : Law} (pa : 0 < A.Z) (pb : 0 < B.Z)
    (ca : r*A.Z ≤ A.cov) (cb : 0 ≤ B.cov)
    (hx : 0 ≤ dx A B) (hy : 0 ≤ dy A B) : 0 ≤ adjusted r A B := by
  apply nonneg_of_mul_nonneg_left _ (mul_pos pa pb)
  rw [adjusted]
  linarith only [polarization A B,mul_nonneg (sub_nonneg.mpr ca) (sq_nonneg B.Z),
    mul_nonneg cb (sq_nonneg A.Z),mul_nonneg hx hy]

lemma adjusted_payment {q r : ℝ} {A B K T : Law}
    (hK : K = closed q A) (hT : T = closed q B)
    (hq : 0 ≤ q) (h1 : q ≤ 1) (hAB : 0 ≤ adjusted r A B)
    (hc : 0 ≤ B.cov) (hp : 0 < B.Z)
    (hA : 0 ≤ miss A) (hB : 0 ≤ miss B) (hJ : (1-q)*r ≤ A.J) :
    miss A * dx B T ≤ (phi B K + adjusted r A T) * B.Z := by
  rw [hK,hT,closed_gain,adjusted_pair]
  have hs := mul_nonneg hA (mul_nonneg (sub_nonneg.mpr h1) hc)
  have hp' := mul_nonneg (add_nonneg (mul_nonneg hq hAB)
    (mul_nonneg hB (sub_nonneg.mpr hJ))) hp.le
  linarith only [hs,hp']

lemma adjusted_mixed {r : ℝ} {A B C T : Law}
    (ha : 0 < A.Z) (hb : 0 < B.Z) (hc : 0 < C.Z) (ht : 0 < T.Z)
    (ca : r*A.Z ≤ A.cov) (cb : 0 ≤ B.cov) (cc : 0 ≤ C.cov) (ct : T.cov = 0)
    (hab : 0 ≤ dx A B) (hac : 0 ≤ dx A C) (hbt : 0 ≤ dx B T) (hct : 0 ≤ dx C T)
    (hyt : T.Y = T.Z) (u : ℝ) (hu : -(A.Z-A.Y) ≤ u) (hv : u ≤ A.Z-A.Y)
    (he : dy B C = u*T.Z) :
    0 ≤ phi B C + adjusted r A T := by
  have hp := bracket ha hb hc ht hab hct
  have hn := bracket ha hc hb ht hac hbt
  have hs := mul_nonneg (mul_nonneg (trans_dx ha hb ht hab hbt) hb.le) hc.le
  have h₁ : 0 ≤ A.Z * (dx B C * dy B C) + dx A T*(A.Z-A.Y)*B.Z*C.Z := by
    rw [he]
    rcases le_total 0 u with h | h
    · have h₂ := mul_le_mul_of_nonneg_right hn h
      rw [show dx C B = -dx B C by unfold dx;ring] at h₂
      linarith only [h₂,mul_le_mul_of_nonneg_left hv hs]
    · linarith only [mul_le_mul_of_nonpos_right hp h,mul_le_mul_of_nonneg_left hu hs]
  apply nonneg_of_mul_nonneg_left _ (mul_pos (mul_pos ha hb) hc)
  have h₂ := mul_nonneg ha.le (add_nonneg (mul_nonneg cb (sq_nonneg C.Z))
    (mul_nonneg cc (sq_nonneg B.Z)))
  have h₃ := mul_nonneg (mul_nonneg (sub_nonneg.mpr ca) ht.le) (mul_pos hb hc).le
  rw [adjusted]
  linarith only [h₁,h₂,h₃,congrArg (fun x => A.Z*x) (polarization B C),
    congrArg (fun x => x*B.Z*C.Z) (paid (x := A) hyt ct ht)]

lemma adjusted_three {r : ℝ} {A B C K T : Law}
    (hb : 0 < B.Z) (hc : 0 < C.Z)
    (cb : 0 ≤ B.cov) (cc : 0 ≤ C.cov)
    (db : 0 ≤ dx B T) (dc : 0 ≤ dx C T)
    (u : ℝ) (hl : -miss A ≤ u) (hu : u ≤ miss A)
    (hd : dy B C = u * T.Z)
    (pb : miss A * dx B T ≤ (phi B K + adjusted r A T) * B.Z)
    (pc : miss A * dx C T ≤ (phi C K + adjusted r A T) * C.Z) :
    0 ≤ phi B C + phi B K + phi C K + 2 * adjusted r A T := by
  have hp := mul_le_mul_of_nonneg_right pb hc.le
  have hq := mul_le_mul_of_nonneg_right pc hb.le
  have he : dx B C * dy B C + miss A * dx B T * C.Z + miss A * dx C T * B.Z =
      (miss A + u) * dx B T * C.Z + (miss A - u) * dx C T * B.Z := by
    rw [hd]
    unfold dx
    ring
  have h₁ := mul_nonneg (mul_nonneg (show 0 ≤ miss A + u by linarith only [hl]) db) hc.le
  have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) dc) hb.le
  apply nonneg_of_mul_nonneg_left _ (mul_pos hb hc)
  linarith only [hp,hq,he,h₁,h₂,polarization B C,
    mul_nonneg cb (sq_nonneg C.Z),mul_nonneg cc (sq_nonneg B.Z)]

lemma combine_total (n x y k t : ℝ) (A B C K T : Law) :
    (combine n x y k t A B C K T).Z = n*A.Z + x*B.Z + y*C.Z + k*K.Z + t*T.Z := by
  simp only [Law.Z,combine]
  ring

theorem margin_abstract {q r n x y k t : ℝ} {A B C K T : Law}
    (h : Boundary n x y k t) (hq : 0 < q) (hq' : q < 1)
    (hK : K = closed q A) (hT : T = closed q B) (hT' : T = closed q C)
    (pa : 0 < A.Z) (pb : 0 < B.Z) (pc : 0 < C.Z) (pt : 0 < T.Z)
    (na : 0 ≤ miss A) (nb : 0 ≤ miss B) (nc : 0 ≤ miss C)
    (ca : r*A.Z ≤ A.cov) (ja : (1-q)*r ≤ A.J)
    (cb : 0 ≤ B.cov) (cc : 0 ≤ C.cov)
    (dab : 0 ≤ dx A B) (dac : 0 ≤ dx A C)
    (yab : 0 ≤ dy A B) (yac : 0 ≤ dy A C)
    (dbt : 0 ≤ dx B T) (dct : 0 ≤ dx C T)
    (u : ℝ) (hl : -miss A ≤ u) (hu : u ≤ miss A)
    (hdy : dy B C = u*T.Z) :
    let L := combine n x y k t A B C K T
    n*r*L.Z ≤ L.cov := by
  have ct : T.cov = 0 := by rw [hT];simp [closed,Law.cov]
  have ht : T.Y = T.Z := by rw [hT];simp [closed,Law.Y,Law.Z]
  have heat (m : Law) (hm : 0 ≤ miss m) : 0 ≤ dy m T := by
    rw [dy,ht]
    exact (mul_nonneg hm pt.le).trans_eq (by rw [miss_eq];ring)
  have ab := adjusted_aligned pa pb ca cb dab yab
  have ac := adjusted_aligned pa pc ca cc dac yac
  have ak : 0 ≤ adjusted r A K := by
    rw [hK,adjusted_closed]
    exact add_nonneg (mul_nonneg hq.le (sub_nonneg.mpr ca)) (mul_nonneg na (sub_nonneg.mpr ja))
  have d := adjusted_aligned pa pt ca ct.ge (trans_dx pa pb pt dab dbt) (heat A na)
  have bt := aligned pb pt cb ct.ge dbt (heat B nb)
  have co := aligned pc pt cc ct.ge dct (heat C nc)
  have bc := adjusted_mixed pa pb pc pt ca cb cc ct dab dac dbt dct ht u
    (by rwa [← miss_eq]) (by rwa [← miss_eq]) hdy
  have pbk := adjusted_payment hK hT hq.le hq'.le ab cb pb na nb ja
  have pck := adjusted_payment hK hT' hq.le hq'.le ac cc pc na nc ja
  have bk := nonneg_of_mul_nonneg_left ((mul_nonneg na dbt).trans pbk) pb
  have ck := nonneg_of_mul_nonneg_left ((mul_nonneg na dct).trans pck) pc
  have trip := adjusted_three pb pc cb cc dbt dct u hl hu hdy pbk pck
  have hp := three_products _ _ _ _ _ _ _ _ (mul_nonneg h.nx h.ny)
    (mul_nonneg h.nx h.nk) (mul_nonneg h.ny h.nk) h.xy_xk h.xy_yk h.xk_yk d bc bk ck trip
  have hm := add_nonneg (add_nonneg (mul_nonneg (sq_nonneg n) (sub_nonneg.mpr ca))
    (mul_nonneg (sq_nonneg x) cb)) (mul_nonneg (sq_nonneg y) cc)
  have hf := add_nonneg (add_nonneg (mul_nonneg (mul_nonneg h.nn h.nx) ab)
    (mul_nonneg (mul_nonneg h.nn h.ny) ac)) (mul_nonneg (mul_nonneg h.nn h.nk) ak)
  have hi := add_nonneg (mul_nonneg (mul_nonneg h.nx h.nt) bt) (mul_nonneg (mul_nonneg h.ny h.nt) co)
  dsimp only
  rw [combine_total, expansion _ _ _ _ _ _ _ _ _ _ (by rw [hK];exact ⟨rfl,rfl⟩)
    (by rw [hT];exact ⟨rfl,rfl⟩)]
  unfold adjusted at hf hp
  linarith only [hm,hf,hi,hp]

end RC.Hub.Triple
