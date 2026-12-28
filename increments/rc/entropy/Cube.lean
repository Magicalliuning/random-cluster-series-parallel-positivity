import Reserve

noncomputable section
open Finset Real
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC
open Rank

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {a b c d : V}

lemma deletion_bound (A T : Cfg V) :
    componentCount (A \ T) ≤ componentCount A + T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T he ih =>
    rw [card_insert_of_notMem he,sdiff_insert]
    by_cases h : e ∈ A \ T
    · induction e using Sym2.ind with
      | _ u v =>
        have hw := count_insert ((A \ T).erase s(u,v)) u v
        rw [insert_erase h] at hw
        split at hw <;> omega
    · rw [erase_eq_of_notMem h]
      omega

lemma move_subset (y : Dst G a b c d) (U : Cfg V) (hu : U ⊆ y.2.val \ y.1.val) :
    ∃ z : Dst G a b c d, z.1.val = y.1.val ∪ U ∧ z.2.val = y.2.val \ U ∧
      (dst G a b c d).useEdge z = (dst G a b c d).useEdge y ∧
      (dst G a b c d).gain y - U.card ≤ (dst G a b c d).gain z := by
  obtain ⟨hr,hx,hy⟩ := mem_filter.mp y.1.property
  obtain ⟨hs,hnx,hny⟩ := mem_filter.mp y.2.property
  have hU := hu.trans (sdiff_subset.trans (mem_powerset.mp hs))
  refine ⟨(⟨y.1.val ∪ U,mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp hr) hU),
      inc_conn subset_union_left hx,inc_conn subset_union_left hy⟩⟩,
    ⟨y.2.val \ U,mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp hs)),
      (fun h => hnx (inc_conn sdiff_subset h)),(fun h => hny (inc_conn sdiff_subset h))⟩⟩),rfl,rfl,?_,?_⟩
  · change inc (y.1.val ∪ U) + inc (y.2.val \ U) = inc y.1.val + inc y.2.val
    ext e
    simp only [Pi.add_apply,inc_eq,mem_union,mem_sdiff]
    by_cases he : e ∈ U
    · obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hu he)
      simp [he,h₁,h₂]
    · simp [he]
  · have hk : componentCount (y.1.val ∪ U) + componentCount (y.2.val \ U) ≤
          componentCount y.1.val + componentCount y.2.val + U.card := by
      rw [add_assoc]
      exact add_le_add (count_anti subset_union_left) (deletion_bound _ _)
    have hk' : (componentCount (y.1.val ∪ U) : ℝ) + componentCount (y.2.val \ U) ≤
          (componentCount y.1.val : ℝ) + componentCount y.2.val + U.card := by exact_mod_cast hk
    simp only [dst,pair]
    linarith only [hk']

lemma cube_sum (y : Dst G a b c d) (P : Cfg V) (hp : P ⊆ y.2.val \ y.1.val)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    let D := dst G a b c d
    let v := fun z => exp (-log q * D.gain z)
    (1 + q) ^ P.card * v y ≤ ∑ z ∈ fiber D.useEdge (D.useEdge y), v z := by
  let D := dst G a b c d
  let v := fun z => exp (-log q * D.gain z)
  let I := ↥P.powerset
  have hs (u : I) := (mem_powerset.mp u.property).trans hp
  choose g hg using fun u : I => move_subset y u.val (hs u)
  have hinj : Function.Injective g := by
    intro i j h
    have he : y.2.val \ i.val = y.2.val \ j.val := by
      rw [← (hg i).2.1, ← (hg j).2.1, h]
    have ht := congrArg (fun S => y.2.val \ S) he
    simpa only [Finset.sdiff_sdiff_eq_self ((hs i).trans sdiff_subset),
      Finset.sdiff_sdiff_eq_self ((hs j).trans sdiff_subset), Subtype.val_inj] using ht
  have hsub : univ.image g ⊆ fiber D.useEdge (D.useEdge y) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact in_fiber.mpr (hg i).2.2.1
  have lower (u : I) : q ^ u.val.card * v y ≤ v (g u) := by
    have hb := (neg_pos.mpr (log_neg hq hq')).le
    have hi : D.gain y - u.val.card ≤ D.gain (g u) := (hg u).2.2.2
    unfold v
    conv_lhs => lhs; lhs; rw [← exp_log hq]
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hi hb]
  have identity : (1+q) ^ P.card = ∑ u : I, q ^ u.val.card := by
    have hi := prod_one_add (f := fun _ => q) P
    simp only [prod_const] at hi
    exact hi.trans (sum_coe_sort P.powerset (fun U => q ^ U.card)).symm
  change (1+q) ^ P.card * v y ≤ ∑ z ∈ fiber D.useEdge (D.useEdge y), v z
  rw [identity, sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := v) hsub fun _ _ _ => (exp_pos _).le)
  rw [sum_image hinj.injOn]
  exact sum_le_sum fun i _ => lower i

theorem reserve_bound (x x' : Src G a b c d)
    (hinc : (src G a b c d).useEdge x = (src G a b c d).useEdge x')
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    let A := src G a b c d
    let D := dst G a b c d
    (1 + q) ^ (x.1.val \ x'.1.val).card * (q * exp (-log q * A.gain x)) ≤
      ∑ y ∈ fiber D.useEdge (A.useEdge x), exp (-log q * D.gain y) := by
  obtain ⟨y,hy,hp,hk⟩ := reserve_target x x' hinc
  have hh := cube_sum y _ hp hq hq'
  dsimp only at hh ⊢
  rw [hy]
  apply le_trans _ hh
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (add_nonneg one_pos.le hq.le) _)
  conv_lhs => lhs; rw [← exp_log hq]
  rw [← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hk (neg_pos.mpr (log_neg hq hq')).le]

theorem negative_spread {q : ℝ} {z : Sym2 V → ℝ} (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ G.edgeSet, 0 < z e) (h : ¬ CorrelationInequality G q z a b c d) :
    let A := src G a b c d
    let B := dst G a b c d
    let w := fun x => exp ((-log q) * A.gain x)
    let v := fun y => exp ((-log q) * B.gain y)
    ∃ m, let U := fiber A.useEdge m
         (∑ y ∈ fiber B.useEdge m, v y) < (∑ i ∈ U, w i) ∧
         2 < U.card ∧ log 2 < (∑ i ∈ U, negMulLog (w i / ∑ k ∈ U, w k)) ∧
         ∀ x ∈ U, ∀ x' ∈ U, max 2 (q * (1+q) ^ (x.1.val \ x'.1.val).card) * w x <
           ∑ i ∈ U, w i := by
  obtain ⟨m,hm,hpeak,hc,he⟩ := negative_witness hq hq' hz h
  refine ⟨m,hm,hc,he,?_⟩
  intro x hx x' hx'
  have hmx := in_fiber.mp hx
  have hmx' := in_fiber.mp hx'
  have hb := reserve_bound x x' (hmx.trans hmx'.symm) hq hq'
  dsimp only at hb
  rw [hmx] at hb
  rcases le_total (q * (1+q) ^ (x.1.val \ x'.1.val).card) 2 with hl|hl
  · rw [max_eq_left hl]
    exact hpeak x hx
  · rw [max_eq_right hl, mul_comm q, mul_assoc]
    exact lt_of_le_of_lt hb hm
end RC
