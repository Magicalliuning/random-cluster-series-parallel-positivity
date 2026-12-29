import WarmParent

-- Reduction random-cluster-connectivity-positive-correlation.R4.H2.R1.H1.R1 of step random-cluster-connectivity-positive-correlation.R4.H2.R1.H1
-- Credit: @Magicalliuning, with OpenAI Codex (GPT-6) assistance.
-- Outer derivative reduction by @TheBeems. The family transfer
-- argument and the independent four-arm proof are available at
-- https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/96a76e9b001ee0b48037c1a46b56fd01b15ef0fc/increments/rc
/-!
A graph-theoretic reduction for the warm entropy transfer. H1 restores
one center attached to any subset of the four marks, allowing all four
arms. H2 asks for the sign only on graphs in which every nonisolated
unmarked vertex has an unmarked neighbor. It uses only exp(-1)<q<1.

First strip one such star at a time. Then separate the closed convex
hypograph of the two output quantities (entropy minus expected component
count, entropy), retaining all edge means. Strict positive combinations
of these two quantities use slopes strictly between zero and one.
Compactness supplies both boundary directions. This last step ensures
that the same output law works for both comparisons and for all prices.
The proof of H1 is independent, and H2 remains open.
-/

namespace OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1_H1_R1

open Finset Real
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1 hiding H1 H2 main

/-- Adjoining a center with all new endpoints among the four marks.
No arm needs to be missing, and the old graph is otherwise arbitrary. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (q : ℝ) (z : Sym2 (Fin n) → ℝ)
    (v : Fin n) (a : Fin 4 → Fin n),
    (∀ x, s(v,x) ∉ G.edgeFinset) → (∀ i, a i ≠ v) → Function.Injective a →
    G.edgeFinset ⊆ H.edgeFinset →
    (∀ e ∈ H.edgeFinset, e ∈ G.edgeFinset ∨ ∃ i, e = s(v,a i)) →
    0 < q → q < 1 → (∀ e ∈ H.edgeSet, 0 < z e) →
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3) →
    CorrelationInequality H q z (a 0) (a 1) (a 2) (a 3)

/-- The open, restricted sign. No active unmarked vertex has only
marked neighbors. Only the open interval exp(-1) < q < 1 is needed. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (q : ℝ) (z : Sym2 (Fin n) → ℝ)
    (a : Fin 4 → Fin n), Function.Injective a →
    (∀ v, (∀ i, a i ≠ v) → ∀ u, s(v,u) ∈ G.edgeFinset →
      ∃ x, s(v,x) ∈ G.edgeFinset ∧ ∀ i, a i ≠ x) →
    exp (-1) < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)

lemma lower_coeff {a b u : ℝ} (h : ∀ t : ℝ, 0 ≤ t → a - t*b < u) : 0 ≤ b := by
  by_contra! hb
  have ha := h 0 le_rfl
  rw [zero_mul,sub_zero] at ha
  have h' := h ((a-u)/b) (div_nonneg_of_nonpos (sub_nonpos.mpr ha.le) hb.le)
  rw [div_mul_cancel₀ _ hb.ne] at h'
  linarith

lemma projected_closed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (D : Set Y) (hd : IsCompact D) (R : X → Y → Prop)
    (hc : IsClosed {x : X × Y | R x.1 x.2}) :
    IsClosed {x | ∃ y ∈ D, R x y} := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hd
  have h : IsClosed {x : X × D | R x.1 x.2.val} := hc.preimage
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext x
  constructor
  · rintro ⟨y,hy,hr⟩
    exact ⟨(x,⟨y,hy⟩),hr,rfl⟩
  · rintro ⟨⟨x,⟨y,hy⟩⟩,hr,rfl⟩
    exact ⟨y,hy,hr⟩

set_option maxHeartbeats 900000 in
lemma joint {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Set Y) (hd : IsCompact D) (A : Y →L[ℝ] X)
    (F P : Y → ℝ) (hf : Continuous F) (hp : Continuous P)
    (cf : ConcaveOn ℝ D F) (cp : ConcaveOn ℝ D P)
    (x : X) (g k : ℝ)
    (h : ∀ f : X →ₗ[ℝ] ℝ, ∀ b c : ℝ, 0 < b → 0 < c →
        ∃ y ∈ D, f x + b*g + c*k ≤ f (A y) + b*F y + c*P y) :
    ∃ y ∈ D, x = A y ∧ g ≤ F y ∧ k ≤ P y := by
  let U := {z : X × ℝ × ℝ | ∃ y ∈ D, z.1 = A y ∧ z.2.1 ≤ F y ∧ z.2.2 ≤ P y}
  have hu : IsClosed U := by
    apply projected_closed D hd (fun z : X × ℝ × ℝ => fun y =>
      z.1 = A y ∧ z.2.1 ≤ F y ∧ z.2.2 ≤ P y)
    exact (isClosed_eq continuous_fst.fst (A.continuous.comp continuous_snd)).inter
      ((isClosed_le continuous_fst.snd.fst (hf.comp continuous_snd)).inter
        (isClosed_le continuous_fst.snd.snd (hp.comp continuous_snd)))
  have hv : Convex ℝ U := by
    rintro u ⟨a,ha,h₁,h₂,h₃⟩ v ⟨d,hz,k₁,k₂,k₃⟩ b c hb hc hbc
    refine ⟨_,cf.1 ha hz hb hc hbc,?_,?_,?_⟩
    · simp only [Prod.fst_add,Prod.smul_fst,h₁,k₁,map_add,map_smul]
    · exact (add_le_add (mul_le_mul_of_nonneg_left h₂ hb) (mul_le_mul_of_nonneg_left k₂ hc)).trans
        (cf.2 ha hz hb hc hbc)
    · exact (add_le_add (mul_le_mul_of_nonneg_left h₃ hb) (mul_le_mul_of_nonneg_left k₃ hc)).trans
        (cp.2 ha hz hb hc hbc)
  change (x,g,k) ∈ U
  by_contra hn
  obtain ⟨L,w,hL,hw⟩ := geometric_hahn_banach_closed_point hv hu hn
  obtain ⟨y,hy,_⟩ := h 0 1 1 one_pos one_pos
  have hx : (A y,F y,P y) ∈ U := ⟨y,hy,rfl,le_rfl,le_rfl⟩
  let b := L (0,1,0)
  let c := L (0,0,1)
  let f := L.toLinearMap.comp (LinearMap.inl ℝ X (ℝ × ℝ))
  have hb : 0 ≤ b := by
    apply lower_coeff (a := L (A y,F y,P y)) (u := w)
    intro t ht
    unfold b
    rw [← smul_eq_mul,← map_smul,← map_sub]
    refine hL _ ⟨y,hy,?_,?_,?_⟩
    · simp
    · simpa using sub_le_self (F y) ht
    · simp
  have hc : 0 ≤ c := by
    apply lower_coeff (a := L (A y,F y,P y)) (u := w)
    intro t ht
    unfold c
    rw [← smul_eq_mul,← map_smul,← map_sub]
    refine hL _ ⟨y,hy,?_,?_,?_⟩
    · simp
    · simp
    · simpa using sub_le_self (P y) ht
  have de (a : X) (i j : ℝ) : L (a,i,j) = f a + b*i + c*j := by
    have eq : (a,i,j) = (a,0,0) + i • ((0,1,0) : X × ℝ × ℝ) + j • ((0,0,1) : X × ℝ × ℝ) := by
      ext <;> simp
    conv_lhs => rw [eq,map_add,map_add,map_smul,map_smul]
    change L (a,0,0) + i * L (0,1,0) + j * L (0,0,1) = _
    unfold f b c
    simp only [LinearMap.comp_apply,LinearMap.inl_apply]
    change L (a,0,0) + i*L (0,1,0) + j*L (0,0,1) =
      L (a,0,0) + L (0,1,0)*i + L (0,0,1)*j
    ring
  have hcl : IsClosed {t : ℝ | ∃ r ∈ D, f x+(b+t)*g+(c+t)*k ≤
      f (A r)+(b+t)*F r+(c+t)*P r} := by
    apply projected_closed D hd (fun t : ℝ => fun r =>
      f x+(b+t)*g+(c+t)*k ≤ f (A r)+(b+t)*F r+(c+t)*P r)
    have hf' : Continuous f := L.continuous.comp
      (show Continuous (fun a : X => (a,(0:ℝ),(0:ℝ))) by fun_prop)
    apply isClosed_le
    · fun_prop
    · exact ((hf'.comp (A.continuous.comp continuous_snd)).add
        ((continuous_const.add continuous_fst).mul (hf.comp continuous_snd))).add
        ((continuous_const.add continuous_fst).mul (hp.comp continuous_snd))
  have hsub : Set.Ioi (0:ℝ) ⊆ {t : ℝ | ∃ r ∈ D, f x+(b+t)*g+(c+t)*k ≤
      f (A r)+(b+t)*F r+(c+t)*P r} :=
    fun t ht => h f _ _ (add_pos_of_nonneg_of_pos hb ht) (add_pos_of_nonneg_of_pos hc ht)
  obtain ⟨r,hr,he⟩ := closure_minimal hsub hcl (show (0:ℝ) ∈ closure (Set.Ioi 0) by simp)
  have h' := hL (A r,F r,P r) ⟨r,hr,rfl,le_rfl,le_rfl⟩
  rw [de] at hw h'
  simp only [add_zero] at he
  exact (hw.trans_le he).not_ge h'.le

lemma probability_score {α : Type} (S T : Finset α) (u p : α → ℝ)
    (hu : (∑ i ∈ S, exp (u i)) ≤ ∑ i ∈ T, exp (u i))
    (hp : ∀ i ∈ S, 0 < p i) (ht : (∑ i ∈ S, p i) = 1) :
    ∃ r ∈ stdSimplex ℝ (↥T),
      (∑ i ∈ S, negMulLog (p i)) + (∑ i ∈ S, p i * u i) ≤
      (∑ i : ↥T, negMulLog (r i)) + (∑ i : ↥T, r i * u i) := by
  have hs : S.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,sum_empty] at ht
    exact zero_ne_one ht
  let Z := ∑ i : ↥T, exp (u i)
  have h : (∑ i ∈ S, exp (u i)) ≤ Z := by
    rw [← sum_attach T] at hu
    exact hu
  have hz : 0 < Z := (sum_pos (fun _ _ => exp_pos _) hs).trans_le h
  let r := fun i : ↥T => exp (u i) / Z
  have hr : ∑ i : ↥T, r i = 1 := by
    simp only [r,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hz.ne'
  refine ⟨r,⟨fun i => (div_pos (exp_pos _) hz).le,hr⟩,?_⟩
  have he : (∑ i : ↥T, negMulLog (r i)) + (∑ i : ↥T, r i * u i) = log Z := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ i : ↥T, r i * log Z := by
        refine sum_congr rfl fun i _ => ?_
        simp only [negMulLog_def,show log (r i) = u i - log Z by
          unfold r; rw [log_div (exp_pos _).ne' hz.ne',log_exp]]
        ring
      _ = _ := by rw [← sum_mul,hr,one_mul]
  have hh := sum_le_sum (s := S) (fun i hi => tangent (hp i hi).le (u i - log Z))
  simp only [mul_sub,exp_sub,exp_log hz,sum_add_distrib,sum_sub_distrib,
    div_eq_mul_inv,← sum_mul,ht,one_mul] at hh
  have hb := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hz.le)
  rw [mul_inv_cancel₀ hz.ne'] at hb
  linarith only [hh,he,hb]

set_option maxHeartbeats 1300000 in
lemma warm_move {α E : Type} [Fintype E]
    (S T : Finset α) (V : α → E → ℝ) (K : α → ℝ)
    (h : ∀ (f : (E → ℝ) →ₗ[ℝ] ℝ) (b : ℝ), 0 < b → b < 1 →
      (∑ i ∈ S, exp (f (V i) - b*K i)) ≤ ∑ i ∈ T, exp (f (V i) - b*K i))
    (p : α → ℝ) (hp : ∀ i ∈ S, 0 < p i) (ht : (∑ i ∈ S, p i) = 1) :
    ∃ r : α → ℝ, (∀ i ∈ T, 0 ≤ r i) ∧ (∑ i ∈ T, r i) = 1 ∧
      (∀ f : (E → ℝ) →ₗ[ℝ] ℝ, ∑ i ∈ S, p i * f (V i) = ∑ i ∈ T, r i * f (V i)) ∧
      (∑ i ∈ S, negMulLog (p i)) - (∑ i ∈ S, p i * K i) ≤
        (∑ i ∈ T, negMulLog (r i)) - (∑ i ∈ T, r i * K i) ∧
      (∑ i ∈ S, negMulLog (p i)) ≤ ∑ i ∈ T, negMulLog (r i) := by
  let D := stdSimplex ℝ (↥T)
  let A : ((↥T) → ℝ) →L[ℝ] (E → ℝ) :=
    ∑ i : ↥T, (ContinuousLinearMap.proj i).smulRight (V i)
  have hA (r : ↥T → ℝ) : A r = ∑ i : ↥T, r i • V i := by
    simp only [A,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
  let P := fun r : ↥T → ℝ => ∑ i, negMulLog (r i)
  let C := fun r : ↥T → ℝ => ∑ i, r i * K i
  let F := fun r => P r - C r
  have cp : ConcaveOn ℝ D P := by
    refine ⟨convex_stdSimplex _ _,?_⟩
    intro r hr s hs a b ha hb hab
    simp only [P, smul_eq_mul,mul_sum,← sum_add_distrib,Pi.add_apply,Pi.smul_apply]
    exact sum_le_sum fun i _ => concaveOn_negMulLog.2 (hr.1 i) (hs.1 i) ha hb hab
  have cf : ConcaveOn ℝ D F := by
    refine ⟨cp.1,?_⟩
    intro r hr s hs a b ha hb hab
    have cc : C (a • r + b • s) = a*C r + b*C s := by
      simp only [C,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_sum,
        sum_add_distrib,mul_assoc]
    have hh := cp.2 hr hs ha hb hab
    change a*P r + b*P s ≤ _ at hh
    simp only [F,smul_eq_mul,cc]
    linarith
  let x := ∑ i ∈ S, p i • V i
  let u := ∑ i ∈ S, negMulLog (p i)
  let v := ∑ i ∈ S, p i * K i
  have ht' (f : (E → ℝ) →ₗ[ℝ] ℝ) (b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
      ∃ r ∈ D, f x + b*(u-v) + c*u ≤ f (A r) + b*F r + c*P r := by
    have hz := add_pos hb hc
    let g := (b+c)⁻¹ • f
    let d := b/(b+c)
    have hf (i) : (b+c)*(g (V i) - d*K i) = f (V i) - b*K i := by
      simp only [g,d,LinearMap.smul_apply,smul_eq_mul]
      field_simp
    have hd : d < 1 := (div_lt_one hz).mpr (lt_add_of_pos_right _ hc)
    obtain ⟨r,hr,he⟩ := probability_score S T (fun i => g (V i) - d*K i) p
      (h g d (div_pos hb hz) hd) hp ht
    refine ⟨r,hr,?_⟩
    have hw := mul_le_mul_of_nonneg_left he hz.le
    have hs (i) (a : ℝ) : (b+c)*(a*(g (V i)-d*K i)) = a*f (V i)-b*(a*K i) := by
      rw [mul_left_comm,hf];ring
    rw [mul_add,mul_add (b+c)] at hw
    simp only [mul_sum,hs,sum_sub_distrib] at hw
    simp only [← mul_sum] at hw
    rw [hA]
    simp only [x,map_sum,map_smul,smul_eq_mul,F,P,C,u,v]
    linarith only [hw]
  obtain ⟨r,hr,he,hf,hp'⟩ := joint D (isCompact_stdSimplex _ _) A F P
    (by unfold F P C; fun_prop) (by unfold P; fun_prop) cf cp x (u-v) u ht'
  let w := fun i => if h : i ∈ T then r ⟨i,h⟩ else 0
  have rw' (i : ↥T) : w i = r i := by simp [w]
  refine ⟨w,fun i hi => by simpa only [← rw' ⟨i,hi⟩] using hr.1 ⟨i,hi⟩,?_,?_,?_,?_⟩
  · rw [← sum_attach];simp only [rw'];exact hr.2
  · intro f
    have ht₀ := congrArg f he
    rw [hA] at ht₀
    rw [← sum_attach T]
    simp only [x,map_sum,map_smul,smul_eq_mul] at ht₀
    simp only [rw']
    exact ht₀
  · rw [← sum_attach T,← sum_attach T (fun i => w i * K i)]
    simp only [rw']
    exact hf
  · rw [← sum_attach T]
    simp only [rw']
    exact hp'

lemma lift_sign (h₁ : H1) (h₂ : H2) {n : ℕ} (G : SimpleGraph (Fin n))
    (q : ℝ) (z : Sym2 (Fin n) → ℝ) (a : Fin 4 → Fin n) (ha : Function.Injective a)
    (hq : exp (-1) < q) (h₀ : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e) :
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3) := by
  suffices aux : ∀ m : ℕ, ∀ K : SimpleGraph (Fin n), K.edgeFinset.card = m →
      (∀ e ∈ K.edgeSet, 0 < z e) → CorrelationInequality K q z (a 0) (a 1) (a 2) (a 3) from
    aux _ G rfl hz
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro K hm hK
    by_cases h : ∀ v, (∀ i, a i ≠ v) → ∀ u, s(v,u) ∈ K.edgeFinset →
        ∃ x, s(v,x) ∈ K.edgeFinset ∧ ∀ i, a i ≠ x
    · exact h₂ n K q z a ha h hq h₀ hK
    push Not at h
    obtain ⟨v,hv,u,hu,ht⟩ := h
    obtain ⟨F,hF⟩ : ∃ F : SimpleGraph (Fin n), F = K.deleteEdges {e | v ∈ e} := ⟨_,rfl⟩
    have cut (e : Sym2 (Fin n)) : e ∈ F.edgeFinset ↔ e ∈ K.edgeFinset ∧ v ∉ e := by
      rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeFinset,hF]
      simp only [SimpleGraph.edgeSet_deleteEdges,Set.mem_sdiff,Set.mem_ofPred_eq]
    have sub : F.edgeFinset ⊆ K.edgeFinset := fun e he => ((cut e).mp he).1
    have iso (x) : s(v,x) ∉ F.edgeFinset := by rw [cut];simp
    have dec : F.edgeFinset ⊂ K.edgeFinset :=
      (Finset.ssubset_iff_of_subset sub).mpr ⟨_,hu,iso u⟩
    apply h₁ n F K q z v a iso hv ha sub _ ((exp_pos _).trans hq) h₀ hK
    · exact ih F.edgeFinset.card (hm ▸ card_lt_card dec) F rfl
        (fun _ he => hK _ (SimpleGraph.mem_edgeFinset.mp (sub (SimpleGraph.mem_edgeFinset.mpr he))))
    intro e he
    by_cases hv' : v ∈ e
    swap
    · exact Or.inl ((cut _).mpr ⟨he,hv'⟩)
    right
    induction e using Sym2.ind with
    | _ x y =>
      rcases Sym2.mem_iff.mp hv' with h|h
      · subst x
        obtain ⟨i,hi⟩ := ht y he
        exact ⟨i,by rw [hi]⟩
      · subst y
        rw [Sym2.eq_swap] at he ⊢
        obtain ⟨i,hi⟩ := ht x he
        exact ⟨i,by rw [hi]⟩

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1.H1 := by
  intro h₁ h₂ n G a b c d ab ac ad bc bd cd E X Y M S T K L P C F p hp ht
  let inc := fun A : E => ∑ e ∈ A, Pi.single e (1:ℝ)
  let V := fun i : E × E => inc i.1 + inc i.2
  let u : Fin 4 → Fin n := ![a,b,c,d]
  have hu : Function.Injective u := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [u] <;> grind
  have bound (f : (Sym2 (Fin n) → ℝ) →ₗ[ℝ] ℝ) (t : ℝ) (h₀ : 0 < t) (h₃ : t < 1) :
      (∑ i ∈ S, exp (f (V i) - t*K i)) ≤ ∑ i ∈ T, exp (f (V i) - t*K i) := by
    let z : Sym2 (Fin n) → ℝ := fun e => exp (f (Pi.single e 1))
    have hz : ∀ e ∈ G.edgeSet, 0 < z e := fun _ _ => exp_pos _
    have qlo : exp (-1) < exp (-t) := exp_lt_exp.mpr (neg_lt_neg h₃)
    have qhi : exp (-t) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr h₀)
    have h := lift_sign h₁ h₂ G (exp (-t)) z u hu qlo qhi hz
    have e := determinant G (exp (-t)) z X Y
    have b₀ := pair_sum G (exp (-t)) z (fun i => X i ∧ ¬ Y i)
      (fun i => Y i ∧ ¬ X i) (exp_pos _) hz
    have b₁ := pair_sum G (exp (-t)) z (fun i => X i ∧ Y i)
      (fun i => ¬ X i ∧ ¬ Y i) (exp_pos _) hz
    change partitionSum G (exp (-t)) z X * partitionSum G (exp (-t)) z Y ≤
      partitionSum G (exp (-t)) z (fun A => X A ∧ Y A) * partitionSum G (exp (-t)) z (fun _ => True) at h
    have h' := sub_nonneg.mpr h
    rw [e,sub_nonneg] at h'
    apply le_trans _ (le_trans h' _)
    · apply le_of_eq
      refine Eq.trans ?_ b₀
      simp only [S,M,V,inc,K,z,map_add,map_sum,log_exp,neg_neg]
      apply sum_congr _ (fun _ _ => rfl)
      ext; simp only [mem_product,mem_filter]
    · apply le_of_eq
      refine Eq.trans b₁.symm ?_
      simp only [T,M,V,inc,K,z,map_add,map_sum,log_exp,neg_neg]
      apply sum_congr _ (fun _ _ => rfl)
      ext; simp only [mem_product,mem_filter]
  obtain ⟨r,hr,hr',he,hf,hg⟩ := warm_move S T V K bound p hp ht
  refine ⟨r,hr,hr',?_,hf,hg⟩
  intro w
  let f : (Sym2 (Fin n) → ℝ) →ₗ[ℝ] ℝ := ∑ e, w e • LinearMap.proj e
  have e (i : Sym2 (Fin n)) : f (Pi.single i 1) = w i := by
    simp [f,LinearMap.sum_apply,Pi.single_apply]
  simpa only [V,inc,L,map_sum,map_add,e] using he f

end OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1_H1_R1
