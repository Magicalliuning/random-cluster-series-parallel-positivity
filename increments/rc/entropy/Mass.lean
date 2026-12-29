import Packing
import Cube

noncomputable section
open Finset Real
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC
variable {ι κ E : Type*} [Fintype ι] [Fintype κ]

lemma grouped_sum (H : Finset E) (L : ι → Finset E) (hL : ∀ i, L i ⊆ H)
    (w : ι → ℝ) : (∑ S ∈ H.powerset, ∑ i ∈ fiber L S, w i) = ∑ i, w i :=
  by
    have h : ∀ i ∈ univ, L i ∈ H.powerset := fun i _ => mem_powerset.mpr (hL i)
    rw [← sum_fiberwise_of_maps_to h w]
    refine sum_congr rfl fun U _ => ?_
    apply sum_congr _ (fun _ _ => rfl)
    ext i
    rw [in_fiber,mem_filter]
    simp

lemma group_eq (L : ι → Finset E) (hi : Function.Injective L) (w : ι → ℝ) (x : ι) :
    (∑ i ∈ fiber L (L x), w i) = w x := by
  have h : fiber L (L x) = {x} := by ext i; rw [in_fiber,hi.eq_iff,mem_singleton]
  rw [h,sum_singleton]

theorem combined [DecidableEq E] {q r : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hr : 1 ≤ r)
    (hqr : 2 ≤ (1+q)^r) (H : Finset E)
    (A : ι → Finset E) (B : κ → Finset E)
    (ha : ∀ x, A x ⊆ H) (hb : ∀ y, B y ⊆ H)
    (hia : Function.Injective A) (hib : Function.Injective B)
    (w : ι → ℝ) (v : κ → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (cover : ∀ x x', ∃ y, A x \ A x' ⊆ B y ∧ q * w x ≤ v y)
    (drop : ∀ y, ∀ e ∈ B y, ∃ z, B z = (B y).erase e ∧ q * v y ≤ v z) :
    (∑ x, (q * w x)^r) ≤ (∑ y, v y)^r := by
  obtain ⟨L,hi,hL⟩ := trace_labels A hia
  have sub (i : ι) : L i ⊆ H := by
    obtain ⟨j,hj⟩ := hL i
    exact hj.trans (sdiff_subset.trans (ha i))
  let f := fun T => ∑ y ∈ fiber B T, v y
  let g := fun U => ∑ x ∈ fiber L U, q * w x
  have fp (T) : 0 ≤ f T := sum_nonneg fun i _ => hv i
  have gp (U) : 0 ≤ g U := sum_nonneg fun i _ => mul_nonneg hq.le (hw i)
  have hf : Regular q H f := by
    refine ⟨fun T _ => fp T,?_⟩
    intro T _ e he
    rcases (fiber B T).eq_empty_or_nonempty with ht | ⟨y,hy⟩
    · simp only [f,ht,sum_empty,mul_zero]
      exact fp _
    rw [← in_fiber.mp hy] at he ⊢
    obtain ⟨z,hz,hv'⟩ := drop y e he
    unfold f
    rwa [← hz,group_eq B hib, group_eq B hib]
  have hc : Covered H f g := by
    intro U hu
    rcases (fiber L U).eq_empty_or_nonempty with ht | ⟨x,hx⟩
    · exact ⟨U,hu,Subset.refl _,by simp only [g,ht,sum_empty]; exact fp _⟩
    obtain ⟨x',hs⟩ := hL x
    obtain ⟨y,hy,hxy⟩ := cover x x'
    rw [← in_fiber.mp hx]
    refine ⟨B y,hb y,hs.trans hy,?_⟩
    unfold g f
    rwa [group_eq L hi,group_eq B hib]
  have key := packing hq hq1 hr hqr H f g hf (fun U _ => gp U) hc
  have hu : (∑ x, (q * w x)^r) = ∑ U ∈ H.powerset, g U^r := by
    rw [← grouped_sum H L sub (fun x => (q * w x)^r)]
    refine sum_congr rfl fun U _ => ?_
    rcases (fiber L U).eq_empty_or_nonempty with ht | ⟨x,hx⟩
    · simp only [g,ht,sum_empty,zero_rpow (zero_lt_one.trans_le hr).ne']
    rw [← in_fiber.mp hx]
    unfold g
    rw [group_eq L hi,group_eq L hi]
  rw [hu,← grouped_sum H B hb v]
  exact key

variable {V : Type*} [Fintype V]

omit [Fintype V] in
lemma inc_unique {A B C D : Cfg V} (h : inc A + inc B = inc C + inc D) (ha : A = C) :
    B = D := by
  rw [ha] at h
  have he := add_left_cancel h
  ext e
  have h' := congrFun he e
  simp only [inc_eq] at h'
  split_ifs at h' <;> first | tauto | norm_num at h'

omit [Fintype V] in
lemma blue_unique {A B C D : Cfg V} (h : inc A + inc B = inc C + inc D)
    (hs : B \ A = D \ C) : A = C ∧ B = D := by
  obtain ⟨_,hi⟩ := same_inc h
  have he : B = D := by
    calc
      B = B \ A ∪ (A ∩ B) := by ext; simp; tauto
      _ = D \ C ∪ (C ∩ D) := by rw [hs,hi]
      _ = D := by ext; simp; tauto
  exact ⟨inc_unique (by rw [add_comm (inc B),add_comm (inc D)]; exact h) he,he⟩

theorem fiber_power_with (G : SimpleGraph V) (a b c d : V) (m : Sym2 V → ℝ)
    (Q : Test V)
    (hdown : ∀ {A B}, A ⊆ B → Q B → Q A)
    (hmiss : ∀ {A}, Q A → neither (connectivityEvent a b) (connectivityEvent c d) A)
    (hkeep : ∀ {S A}, S ⊆ A → connectivityEvent a b A → ¬ connectivityEvent c d A →
      ¬ connectivityEvent a b S → Q S)
    {q r : ℝ} (hq : 0 < q) (hq' : q < 1) (hr : 1 ≤ r) (hqr : 2 ≤ (1+q)^r) :
    let A := src G a b c d
    let D := pair G (both (connectivityEvent a b) (connectivityEvent c d)) Q
    (∑ x ∈ fiber A.useEdge m, (q * exp (-log q * A.gain x))^r) ≤
      (∑ y ∈ fiber D.useEdge m, exp (-log q * D.gain y))^r := by
  let A := src G a b c d
  let D := pair G (both (connectivityEvent a b) (connectivityEvent c d)) Q
  let S := fiber A.useEdge m
  let T := fiber D.useEdge m
  let L := fun x : ↥S => x.val.1.val
  let R := fun y : ↥T => y.val.2.val \ y.val.1.val
  have he (x : ↥S) : A.useEdge x.val = m := in_fiber.mp x.property
  have hf (y : ↥T) : D.useEdge y.val = m := in_fiber.mp y.property
  have hL : Function.Injective L := by
    intro x x' h
    have hb := inc_unique (A := x.val.1.val) (B := x.val.2.val)
      (C := x'.val.1.val) (D := x'.val.2.val) ((he x).trans (he x').symm) h
    exact Subtype.ext (Prod.ext (Subtype.ext h) (Subtype.ext hb))
  have hR : Function.Injective R := by
    intro y y' h
    obtain ⟨ha,hb⟩ := blue_unique (A := y.val.1.val) (B := y.val.2.val)
      (C := y'.val.1.val) (D := y'.val.2.val) ((hf y).trans (hf y').symm) h
    exact Subtype.ext (Prod.ext (Subtype.ext ha) (Subtype.ext hb))
  let w := fun x : ↥S => exp (-log q * A.gain x.val)
  let v := fun y : ↥T => exp (-log q * D.gain y.val)
  have hb := (neg_pos.mpr (log_neg hq hq')).le
  have hdrop : ∀ y : ↥T, ∀ e ∈ R y, ∃ z : ↥T, R z = (R y).erase e ∧ q * v y ≤ v z := by
    intro y e he'
    obtain ⟨hT,hqY⟩ := mem_filter.mp y.val.2.property
    let w₀ : Dst G a b c d := (y.val.1,⟨y.val.2.val,mem_filter.mpr ⟨hT,hmiss hqY⟩⟩)
    obtain ⟨w₁,h₁,h₂,h₃,h₄⟩ := move_subset w₀ {e} (singleton_subset_iff.mpr he')
    have hsub : w₁.2.val ⊆ y.val.2.val := h₂.symm ▸ sdiff_subset
    let z := (w₁.1, (⟨w₁.2.val,mem_filter.mpr
      ⟨(mem_filter.mp w₁.2.property).1,hdown hsub hqY⟩⟩ : ↥(keep G Q)))
    let z' : ↥T := ⟨z,in_fiber.mpr (h₃.trans (hf y))⟩
    refine ⟨z',?_,?_⟩
    · change z.2.val \ z.1.val = (y.val.2.val \ y.val.1.val).erase e
      change w₁.2.val \ w₁.1.val = (w₀.2.val \ w₀.1.val).erase e
      rw [h₁,h₂]
      ext i; simp; tauto
    · change q * exp (-log q * D.gain y.val) ≤ exp (-log q * D.gain z)
      rw [card_singleton,Nat.cast_one] at h₄
      conv_lhs => lhs; rw [← exp_log hq]
      rw [← exp_add,exp_le_exp]
      change D.gain y.val - 1 ≤ D.gain z at h₄
      linarith only [mul_le_mul_of_nonneg_left h₄ hb]
  have hcover : ∀ x x' : ↥S, ∃ y : ↥T, L x \ L x' ⊆ R y ∧ q * w x ≤ v y := by
    intro x x'
    obtain ⟨w₀,hy,hi,hs,hg⟩ := reserve_target_sub x.val x'.val ((he x).trans (he x').symm)
    obtain ⟨_,ha,hb'⟩ := mem_filter.mp x.val.1.property
    obtain ⟨hw₀,hn,_⟩ := mem_filter.mp w₀.2.property
    let y := (w₀.1,(⟨w₀.2.val,mem_filter.mpr ⟨hw₀,hkeep hs ha hb' hn⟩⟩ : ↥(keep G Q)))
    refine ⟨⟨y,in_fiber.mpr (hy.symm.trans (he x))⟩,hi,?_⟩
    change q * exp (-log q * A.gain x.val) ≤ exp (-log q * D.gain y)
    conv_lhs => lhs; rw [← exp_log hq]
    rw [← exp_add,exp_le_exp]
    change A.gain x.val - 1 ≤ D.gain y at hg
    linarith only [mul_le_mul_of_nonneg_left hg hb]
  dsimp only
  rw [← sum_coe_sort,← sum_coe_sort T]
  exact combined hq hq'.le hr hqr G.edgeFinset L R
    (fun x => mem_powerset.mp (mem_filter.mp x.val.1.property).1)
    (fun y => sdiff_subset.trans (mem_powerset.mp (mem_filter.mp y.val.2.property).1))
    hL hR w v (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le) hcover hdrop
theorem fiber_power (G : SimpleGraph V) (a b c d : V) (m : Sym2 V → ℝ)
    {q r : ℝ} (hq : 0 < q) (hq' : q < 1) (hr : 1 ≤ r) (hqr : 2 ≤ (1+q)^r) :
    let A := src G a b c d
    let D := dst G a b c d
    (∑ x ∈ fiber A.useEdge m, (q * exp (-log q * A.gain x))^r) ≤
      (∑ y ∈ fiber D.useEdge m, exp (-log q * D.gain y))^r := by
  apply fiber_power_with G a b c d m (neither (connectivityEvent a b) (connectivityEvent c d)) _ _ _ hq hq' hr hqr
  · exact fun h k => ⟨fun x => k.1 (Rank.inc_conn h x),fun y => k.2 (Rank.inc_conn h y)⟩
  · exact fun h => h
  · exact fun h _ k hx => ⟨hx,fun y => k (Rank.inc_conn h y)⟩

end RC
