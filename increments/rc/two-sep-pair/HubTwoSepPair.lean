import HubUltraCore

/-!
Exact 2-separator same-pair gluing identity and 3-point/upper bound consequences.

For `TwoSep E u v S T E₁ E₂` (`S ∪ T = univ`, `S ∩ T = {u, v}`, `u ≠ v`,
`E₁ ∪ E₂ = E`, `Disjoint E₁ E₂`, edges of `E₁` in `S`, edges of `E₂` in `T`),
with `a 0, a 1 ∈ T` and `a 2, a 3 ∈ S`, let
  `w₁ := readLaw E₁ z q ∅ u v (a 2) (a 3)`
  `w₂ := readLaw E₂ z q ∅ (a 0) (a 1) u v`.

Then the exact 4-term identity holds (with no distinctness assumption on marks vs `{u, v}`):
  `q ^ (2 * Nat.card V) * (baseLaw E z q a).cov =`
    `w₁.J * w₁.Z * w₂.cov + w₂.J * w₂.Z * w₁.cov - (1 - q) * w₁.cov * w₂.cov - w₁.J * w₂.J * w₁.X * w₂.Y`.

Note: On `C_6` (two 3-edge paths `u-a₀-a₁-v` and `u-a₂-a₃-v`, unit weights),
`cov(C_6) = 7 q^3 + 18 q^4 + O(q^5)`, matching the 4-term identity identically.
-/

noncomputable section
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

section TwoSepPair
variable {V : Type*} [Fintype V]

lemma count_two_sep_full {u v : V} {S T : Finset V} (huv : u ≠ v)
    (hU : S ∪ T = univ) (hI : S ∩ T = {u, v})
    {A₁ A₂ : Ed V}
    (ha : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x, y) ∈ A₂ → x ∈ T ∧ y ∈ T) :
    CC (A₁ ∪ A₂) + Nat.card V =
      CC A₁ + CC A₂ + (if CE u v A₁ ∧ CE u v A₂ then 1 else 0) := by
  have huT : u ∈ T := (mem_inter.mp (show u ∈ S ∩ T by rw [hI]; simp)).2
  have hvT : v ∈ T := (mem_inter.mp (show v ∈ S ∩ T by rw [hI]; simp)).2
  let p₂ := (spanningGraph A₂).connectedComponentMk
  have hsub_pair : ({p₂ u, p₂ v} : Finset _) ⊆ T.image p₂ := by
    intro c hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact mem_image_of_mem _ huT
    · exact mem_image_of_mem _ hvT
  have hint_card : intComps T u v A₂ + ({p₂ u, p₂ v} : Finset _).card = (T.image p₂).card := by
    unfold intComps
    exact card_sdiff_add_card_eq_card hsub_pair
  have h2 := isolated_count hb
  have hcard_ST : S.card + T.card = Nat.card V + 2 := by
    have hci := card_union_add_card_inter S T
    rw [hU, hI, card_univ, card_pair huv, ← Nat.card_eq_fintype_card] at hci
    exact hci.symm
  have hSc : Sᶜ.card + S.card = Nat.card V := by
    rw [card_compl, Nat.card_eq_fintype_card]
    have := card_le_univ S; omega
  have hTc : Tᶜ.card + T.card = Nat.card V := by
    rw [card_compl, Nat.card_eq_fintype_card]
    have := card_le_univ T; omega
  have hpair_card : ({p₂ u, p₂ v} : Finset _).card = if CE u v A₂ then 1 else 2 := by
    by_cases h2uv : CE u v A₂
    · rw [if_pos h2uv]
      have heq : p₂ u = p₂ v := SimpleGraph.ConnectedComponent.sound h2uv
      rw [heq, pair_eq_singleton, card_singleton]
    · rw [if_neg h2uv]
      have hne : p₂ u ≠ p₂ v := fun heq => h2uv (SimpleGraph.ConnectedComponent.exact heq)
      exact card_pair hne
  by_cases h2uv : CE u v A₂
  · have hc := count_two_sep_true hU hI ha hb h2uv
    have hins := count_insert A₁ u v
    rw [if_pos h2uv] at hpair_card
    by_cases h1uv : CE u v A₁
    · rw [if_pos h1uv] at hins
      simp only [h1uv, h2uv, and_self, if_true]
      dsimp only [p₂] at hint_card hpair_card
      omega
    · rw [if_neg h1uv] at hins
      simp only [h1uv, h2uv, false_and, if_false]
      dsimp only [p₂] at hint_card hpair_card
      omega
  · have hc := count_two_sep_false hU hI ha hb h2uv
    rw [if_neg h2uv] at hpair_card
    simp only [h2uv, and_false, if_false]
    dsimp only [p₂] at hint_card hpair_card
    omega

omit [Fintype V] in
lemma reach_two_sep_with_jump {u v : V} {S T : Finset V}
    (hI : ∀ x, x ∈ S → x ∈ T → x = u ∨ x = v)
    (huS : u ∈ S) (hvS : v ∈ S) {A₁ A₂ : Ed V}
    (ha : ∀ x y, s(x, y) ∈ A₁ → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x, y) ∈ A₂ → x ∈ T ∧ y ∈ T)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    CE x y (A₁ ∪ A₂) ↔ CE x y A₁ ∨ (CE u v A₂ ∧ Jump u v x y A₁) := by
  by_cases h2uv : CE u v A₂
  · rw [reach_two_sep_true hI ha hb h2uv hx hy]
    simp only [h2uv, true_and, Jump]
    constructor
    · intro h
      by_cases h1 : CE x y A₁
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h⟩
    · rintro (h1 | ⟨_, h⟩)
      · exact inc_conn (subset_insert _ _) h1
      · exact h
  · rw [reach_two_sep_false hI huS hvS ha hb h2uv hx hy]
    simp [h2uv]

private lemma μ_two_sep_bilinear {E : Ed V} {u v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : TwoSep E u v S T E₁ E₂) (z : Sym2 V → ℝ) (q : ℝ)
    (X : Event V) (F : Ed V → Ed V → ℝ)
    (hterm : ∀ A₁ ⊆ E₁, ∀ A₂ ⊆ E₂,
      (if X (A₁ ∪ A₂) then q ^ (if CE u v A₁ ∧ CE u v A₂ then 1 else 0) else 0) = F A₁ A₂) :
    q ^ Nat.card V * μ E z q ∅ X =
      ∑ A₁ ∈ E₁.powerset, ∑ A₂ ∈ E₂.powerset,
        (q ^ CC A₁ * ∏ e ∈ A₁, z e) * (q ^ CC A₂ * ∏ e ∈ A₂, z e) * F A₁ A₂ := by
  rw [← h.union_E]
  simp only [μ, empty_union]
  rw [separate_sum h.disj_E, mul_sum]
  refine sum_congr rfl fun A₁ hA₁ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun A₂ hA₂ => ?_
  have hA₁' := mem_powerset.mp hA₁
  have hA₂' := mem_powerset.mp hA₂
  have hcc := count_two_sep_full h.ne_uv h.union_V h.inter_V
    (fun x y g => h.edges_1 x y (hA₁' g)) (fun x y g => h.edges_2 x y (hA₂' g))
  have hpow : q ^ Nat.card V * q ^ CC (A₁ ∪ A₂) =
      q ^ CC A₁ * q ^ CC A₂ * q ^ (if CE u v A₁ ∧ CE u v A₂ then 1 else 0) := by
    rw [← pow_add, add_comm (Nat.card V), hcc, pow_add, pow_add]
  rw [prod_union (h.disj_E.mono hA₁' hA₂'), ← hterm A₁ hA₁' A₂ hA₂']
  by_cases hX : X (A₁ ∪ A₂)
  · simp only [hX, if_true]
    rw [← mul_assoc (q ^ Nat.card V), hpow]
    ring
  · simp only [hX, if_false]; ring

private lemma sum_mul_sep (E₁ E₂ : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (P₁ P₂ : Event V) :
    (∑ A₁ ∈ E₁.powerset, ∑ A₂ ∈ E₂.powerset,
      (q ^ CC A₁ * ∏ e ∈ A₁, z e) * (q ^ CC A₂ * ∏ e ∈ A₂, z e) *
        ((if P₁ A₁ then (1 : ℝ) else 0) * (if P₂ A₂ then 1 else 0))) =
    μ E₁ z q ∅ P₁ * μ E₂ z q ∅ P₂ := by
  simp only [μ, empty_union]
  rw [sum_mul]
  refine sum_congr rfl fun A₁ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun A₂ _ => ?_
  by_cases h1 : P₁ A₁ <;> by_cases h2 : P₂ A₂ <;> simp [h1, h2]

private lemma sum_mul_sep_const (E₁ E₂ : Ed V) (z : Sym2 V → ℝ) (q c : ℝ)
    (P₁ P₂ : Event V) :
    (∑ A₁ ∈ E₁.powerset, ∑ A₂ ∈ E₂.powerset,
      (q ^ CC A₁ * ∏ e ∈ A₁, z e) * (q ^ CC A₂ * ∏ e ∈ A₂, z e) *
        (c * ((if P₁ A₁ then (1 : ℝ) else 0) * (if P₂ A₂ then 1 else 0)))) =
    c * (μ E₁ z q ∅ P₁ * μ E₂ z q ∅ P₂) := by
  rw [← sum_mul_sep, mul_sum]
  refine sum_congr rfl fun A₁ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun A₂ _ => ?_
  ring

omit [Fintype V] in
private lemma jump_disj_conn (a b c d : V) (A : Ed V) :
    ¬ (CE c d A ∧ Jump a b c d A) :=
  fun ⟨hc, hj⟩ => hj.1 hc

omit [Fintype V] in
private lemma jump_disj_other (a b c d : V) (A : Ed V) :
    ¬ (CE a b A ∧ Jump a b c d A) :=
  fun ⟨ha, hj⟩ => (jump_flip a b c d A |>.mp hj).1 ha

theorem two_sep_same_pair_eq {E : Ed V} {u v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : TwoSep E u v S T E₁ E₂) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha0 : a 0 ∈ T) (ha1 : a 1 ∈ T) (ha2 : a 2 ∈ S) (ha3 : a 3 ∈ S) :
    let w₁ := readLaw E₁ z q ∅ u v (a 2) (a 3)
    let w₂ := readLaw E₂ z q ∅ (a 0) (a 1) u v
    q ^ (2 * Nat.card V) * (baseLaw E z q a).cov =
      w₁.J * w₁.Z * w₂.cov + w₂.J * w₂.Z * w₁.cov -
      (1 - q) * w₁.cov * w₂.cov - w₁.J * w₂.J * w₁.X * w₂.Y := by
  intro w₁ w₂
  let ind (P : Prop) : ℝ := if P then 1 else 0
  have hind_Z : q ^ Nat.card V * Z E z q ∅ =
      w₁.Z * w₂.Z - (1 - q) * w₁.X * w₂.Y := by
    have hb := μ_two_sep_bilinear h z q (fun _ => True)
      (fun A₁ A₂ => ind True * ind True - (1 - q) * (ind (CE u v A₁) * ind (CE u v A₂)))
      (fun A₁ _ A₂ _ => by
        by_cases h1 : CE u v A₁ <;> by_cases h2 : CE u v A₂ <;> simp [ind, h1, h2])
    have hZ : Z E z q ∅ = μ E z q ∅ (fun _ => True) := by simp only [Z, μ, if_true]
    rw [hZ, hb]
    have hsp : (∑ A₁ ∈ E₁.powerset, ∑ A₂ ∈ E₂.powerset,
        (q ^ CC A₁ * ∏ e ∈ A₁, z e) * (q ^ CC A₂ * ∏ e ∈ A₂, z e) *
          (ind True * ind True - (1 - q) * (ind (CE u v A₁) * ind (CE u v A₂)))) =
        μ E₁ z q ∅ (fun _ => True) * μ E₂ z q ∅ (fun _ => True) -
        (1 - q) * (μ E₁ z q ∅ (CE u v) * μ E₂ z q ∅ (CE u v)) := by
      dsimp only [ind]
      simp_rw [mul_sub, sum_sub_distrib, sum_mul_sep_const, sum_mul_sep]
    rw [hsp]
    have eZ1 : μ E₁ z q ∅ (fun _ => True) = w₁.Z := by
      rw [readLaw_Z]; simp only [Z, μ, if_true]
    have eZ2 : μ E₂ z q ∅ (fun _ => True) = w₂.Z := by
      rw [readLaw_Z]; simp only [Z, μ, if_true]
    have eX1 : μ E₁ z q ∅ (CE u v) = w₁.X := (readLaw_X E₁ z q ∅ u v (a 2) (a 3)).symm
    have eY2 : μ E₂ z q ∅ (CE u v) = w₂.Y := (readLaw_Y E₂ z q ∅ (a 0) (a 1) u v).symm
    rw [eZ1, eZ2, eX1, eY2]; ring
  have hc01 (A₁ : Ed V) (hA₁ : A₁ ⊆ E₁) (A₂ : Ed V) (hA₂ : A₂ ⊆ E₂) :
      CE (a 0) (a 1) (A₁ ∪ A₂) ↔ CE (a 0) (a 1) A₂ ∨ (CE u v A₁ ∧ Jump (a 0) (a 1) u v A₂) := by
    rw [union_comm]
    have hr := reach_two_sep_with_jump (fun _ hx hy => h.inter_eq hy hx) h.u_mem_T h.v_mem_T
      (fun x y g => h.edges_2 x y (hA₂ g)) (fun x y g => h.edges_1 x y (hA₁ g)) ha0 ha1
    rw [hr]
    exact or_congr Iff.rfl (and_congr Iff.rfl (jump_flip u v (a 0) (a 1) A₂))
  have hc23 (A₁ : Ed V) (hA₁ : A₁ ⊆ E₁) (A₂ : Ed V) (hA₂ : A₂ ⊆ E₂) :
      CE (a 2) (a 3) (A₁ ∪ A₂) ↔ CE (a 2) (a 3) A₁ ∨ (CE u v A₂ ∧ Jump u v (a 2) (a 3) A₁) :=
    reach_two_sep_with_jump (fun _ hx hy => h.inter_eq hx hy) h.u_mem_S h.v_mem_S
      (fun x y g => h.edges_1 x y (hA₁ g)) (fun x y g => h.edges_2 x y (hA₂ g)) ha2 ha3
  have hind_X : q ^ Nat.card V * μ E z q ∅ (CE (a 0) (a 1)) =
      w₁.Z * w₂.X + w₁.X * w₂.J - (1 - q) * w₁.X * w₂.W := by
    have hb := μ_two_sep_bilinear h z q (CE (a 0) (a 1))
      (fun A₁ A₂ => ind True * ind (CE (a 0) (a 1) A₂) +
        ind (CE u v A₁) * ind (Jump (a 0) (a 1) u v A₂) -
        (1 - q) * (ind (CE u v A₁) * ind (CE (a 0) (a 1) A₂ ∧ CE u v A₂)))
      (fun A₁ hA₁ A₂ hA₂ => by
        rw [hc01 A₁ hA₁ A₂ hA₂]
        have hd1 := jump_disj_conn u v (a 0) (a 1) A₂
        have hd2 := jump_disj_conn (a 0) (a 1) u v A₂
        have hd1' : ¬ (CE (a 0) (a 1) A₂ ∧ Jump (a 0) (a 1) u v A₂) := by
          intro ⟨h0, h1⟩; exact hd1 ⟨h0, (jump_flip _ _ _ _ _).mp h1⟩
        by_cases h1 : CE u v A₁ <;> by_cases h2 : CE u v A₂ <;>
          by_cases h0 : CE (a 0) (a 1) A₂ <;> by_cases hj : Jump (a 0) (a 1) u v A₂
        all_goals first
          | exact False.elim (hd1' ⟨h0, hj⟩)
          | exact False.elim (hd2 ⟨h2, hj⟩)
          | (simp only [ind, h1, h2, h0, hj, and_self, and_false, false_and, or_self, or_false,
              false_or, if_true, if_false]; ring))
    rw [hb]
    have hsp : (∑ A₁ ∈ E₁.powerset, ∑ A₂ ∈ E₂.powerset,
        (q ^ CC A₁ * ∏ e ∈ A₁, z e) * (q ^ CC A₂ * ∏ e ∈ A₂, z e) *
          (ind True * ind (CE (a 0) (a 1) A₂) +
           ind (CE u v A₁) * ind (Jump (a 0) (a 1) u v A₂) -
           (1 - q) * (ind (CE u v A₁) * ind (CE (a 0) (a 1) A₂ ∧ CE u v A₂)))) =
        μ E₁ z q ∅ (fun _ => True) * μ E₂ z q ∅ (CE (a 0) (a 1)) +
        μ E₁ z q ∅ (CE u v) * μ E₂ z q ∅ (Jump (a 0) (a 1) u v) -
        (1 - q) * (μ E₁ z q ∅ (CE u v) * μ E₂ z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE u v A)) := by
      dsimp only [ind]
      simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, sum_mul_sep_const, sum_mul_sep]
    rw [hsp]
    have eZ1 : μ E₁ z q ∅ (fun _ => True) = w₁.Z := by rw [readLaw_Z]; simp only [Z, μ, if_true]
    have eX1 : μ E₁ z q ∅ (CE u v) = w₁.X := (readLaw_X E₁ z q ∅ u v (a 2) (a 3)).symm
    have eX2 : μ E₂ z q ∅ (CE (a 0) (a 1)) = w₂.X := (readLaw_X E₂ z q ∅ (a 0) (a 1) u v).symm
    have eJ2 : μ E₂ z q ∅ (Jump (a 0) (a 1) u v) = w₂.J := rfl
    have eW2 : μ E₂ z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE u v A) = w₂.W := rfl
    rw [eZ1, eX1, eX2, eJ2, eW2]; ring
  have hind_Y : q ^ Nat.card V * μ E z q ∅ (CE (a 2) (a 3)) =
      w₁.Y * w₂.Z + w₁.J * w₂.Y - (1 - q) * w₁.W * w₂.Y := by
    have hb := μ_two_sep_bilinear h z q (CE (a 2) (a 3))
      (fun A₁ A₂ => ind (CE (a 2) (a 3) A₁) * ind True +
        ind (Jump u v (a 2) (a 3) A₁) * ind (CE u v A₂) -
        (1 - q) * (ind (CE u v A₁ ∧ CE (a 2) (a 3) A₁) * ind (CE u v A₂)))
      (fun A₁ hA₁ A₂ hA₂ => by
        rw [hc23 A₁ hA₁ A₂ hA₂]
        have hd1 := jump_disj_conn u v (a 2) (a 3) A₁
        have hd2 := jump_disj_other u v (a 2) (a 3) A₁
        by_cases h1 : CE u v A₁ <;> by_cases h2 : CE u v A₂ <;>
          by_cases h3 : CE (a 2) (a 3) A₁ <;> by_cases hj : Jump u v (a 2) (a 3) A₁
        all_goals first
          | exact False.elim (hd1 ⟨h3, hj⟩)
          | exact False.elim (hd2 ⟨h1, hj⟩)
          | (simp only [ind, h1, h2, h3, hj, and_self, and_false, false_and, or_self, or_false,
              false_or, if_true, if_false]; ring))
    rw [hb]
    have hsp : (∑ A₁ ∈ E₁.powerset, ∑ A₂ ∈ E₂.powerset,
        (q ^ CC A₁ * ∏ e ∈ A₁, z e) * (q ^ CC A₂ * ∏ e ∈ A₂, z e) *
          (ind (CE (a 2) (a 3) A₁) * ind True +
           ind (Jump u v (a 2) (a 3) A₁) * ind (CE u v A₂) -
           (1 - q) * (ind (CE u v A₁ ∧ CE (a 2) (a 3) A₁) * ind (CE u v A₂)))) =
        μ E₁ z q ∅ (CE (a 2) (a 3)) * μ E₂ z q ∅ (fun _ => True) +
        μ E₁ z q ∅ (Jump u v (a 2) (a 3)) * μ E₂ z q ∅ (CE u v) -
        (1 - q) * (μ E₁ z q ∅ (fun A => CE u v A ∧ CE (a 2) (a 3) A) * μ E₂ z q ∅ (CE u v)) := by
      dsimp only [ind]
      simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, sum_mul_sep_const, sum_mul_sep]
    rw [hsp]
    have eZ2 : μ E₂ z q ∅ (fun _ => True) = w₂.Z := by rw [readLaw_Z]; simp only [Z, μ, if_true]
    have eY1 : μ E₁ z q ∅ (CE (a 2) (a 3)) = w₁.Y := (readLaw_Y E₁ z q ∅ u v (a 2) (a 3)).symm
    have eY2 : μ E₂ z q ∅ (CE u v) = w₂.Y := (readLaw_Y E₂ z q ∅ (a 0) (a 1) u v).symm
    have eJ1 : μ E₁ z q ∅ (Jump u v (a 2) (a 3)) = w₁.J := rfl
    have eW1 : μ E₁ z q ∅ (fun A => CE u v A ∧ CE (a 2) (a 3) A) = w₁.W := rfl
    rw [eZ2, eY1, eY2, eJ1, eW1]; ring
  have hind_W : q ^ Nat.card V * μ E z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A) =
      w₁.Y * w₂.X + w₁.W * w₂.J + w₁.J * w₂.W - (1 - q) * w₁.W * w₂.W := by
    have hb := μ_two_sep_bilinear h z q (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A)
      (fun A₁ A₂ => ind (CE (a 2) (a 3) A₁) * ind (CE (a 0) (a 1) A₂) +
        ind (CE u v A₁ ∧ CE (a 2) (a 3) A₁) * ind (Jump (a 0) (a 1) u v A₂) +
        ind (Jump u v (a 2) (a 3) A₁) * ind (CE (a 0) (a 1) A₂ ∧ CE u v A₂) -
        (1 - q) * (ind (CE u v A₁ ∧ CE (a 2) (a 3) A₁) * ind (CE (a 0) (a 1) A₂ ∧ CE u v A₂)))
      (fun A₁ hA₁ A₂ hA₂ => by
        rw [hc01 A₁ hA₁ A₂ hA₂, hc23 A₁ hA₁ A₂ hA₂]
        have hd1a := jump_disj_conn u v (a 2) (a 3) A₁
        have hd1b := jump_disj_other u v (a 2) (a 3) A₁
        have hd2a : ¬ (CE (a 0) (a 1) A₂ ∧ Jump (a 0) (a 1) u v A₂) := by
          intro ⟨h0, hj⟩; exact jump_disj_conn u v (a 0) (a 1) A₂ ⟨h0, (jump_flip _ _ _ _ _).mp hj⟩
        have hd2b := jump_disj_conn (a 0) (a 1) u v A₂
        by_cases h1 : CE u v A₁ <;> by_cases h2 : CE u v A₂ <;>
          by_cases h3 : CE (a 2) (a 3) A₁ <;> by_cases hj1 : Jump u v (a 2) (a 3) A₁ <;>
          by_cases h0 : CE (a 0) (a 1) A₂ <;> by_cases hj2 : Jump (a 0) (a 1) u v A₂
        all_goals first
          | exact False.elim (hd1a ⟨h3, hj1⟩)
          | exact False.elim (hd1b ⟨h1, hj1⟩)
          | exact False.elim (hd2a ⟨h0, hj2⟩)
          | exact False.elim (hd2b ⟨h2, hj2⟩)
          | (simp only [ind, h1, h2, h3, hj1, h0, hj2, and_self, and_false, false_and, or_self,
              or_false, false_or, if_true, if_false]; ring))
    rw [hb]
    have hsp : (∑ A₁ ∈ E₁.powerset, ∑ A₂ ∈ E₂.powerset,
        (q ^ CC A₁ * ∏ e ∈ A₁, z e) * (q ^ CC A₂ * ∏ e ∈ A₂, z e) *
          (ind (CE (a 2) (a 3) A₁) * ind (CE (a 0) (a 1) A₂) +
           ind (CE u v A₁ ∧ CE (a 2) (a 3) A₁) * ind (Jump (a 0) (a 1) u v A₂) +
           ind (Jump u v (a 2) (a 3) A₁) * ind (CE (a 0) (a 1) A₂ ∧ CE u v A₂) -
           (1 - q) * (ind (CE u v A₁ ∧ CE (a 2) (a 3) A₁) * ind (CE (a 0) (a 1) A₂ ∧ CE u v A₂)))) =
        μ E₁ z q ∅ (CE (a 2) (a 3)) * μ E₂ z q ∅ (CE (a 0) (a 1)) +
        μ E₁ z q ∅ (fun A => CE u v A ∧ CE (a 2) (a 3) A) * μ E₂ z q ∅ (Jump (a 0) (a 1) u v) +
        μ E₁ z q ∅ (Jump u v (a 2) (a 3)) * μ E₂ z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE u v A) -
        (1 - q) * (μ E₁ z q ∅ (fun A => CE u v A ∧ CE (a 2) (a 3) A) *
          μ E₂ z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE u v A)) := by
      dsimp only [ind]
      simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, sum_mul_sep_const, sum_mul_sep]
    rw [hsp]
    have eY1 : μ E₁ z q ∅ (CE (a 2) (a 3)) = w₁.Y := (readLaw_Y E₁ z q ∅ u v (a 2) (a 3)).symm
    have eX2 : μ E₂ z q ∅ (CE (a 0) (a 1)) = w₂.X := (readLaw_X E₂ z q ∅ (a 0) (a 1) u v).symm
    have eJ1 : μ E₁ z q ∅ (Jump u v (a 2) (a 3)) = w₁.J := rfl
    have eW1 : μ E₁ z q ∅ (fun A => CE u v A ∧ CE (a 2) (a 3) A) = w₁.W := rfl
    have eJ2 : μ E₂ z q ∅ (Jump (a 0) (a 1) u v) = w₂.J := rfl
    have eW2 : μ E₂ z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE u v A) = w₂.W := rfl
    rw [eY1, eX2, eJ1, eW1, eJ2, eW2]; ring
  calc q ^ (2 * Nat.card V) * (baseLaw E z q a).cov
      = (q ^ Nat.card V * μ E z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A)) *
          (q ^ Nat.card V * Z E z q ∅) -
        (q ^ Nat.card V * μ E z q ∅ (CE (a 0) (a 1))) *
          (q ^ Nat.card V * μ E z q ∅ (CE (a 2) (a 3))) := by
        rw [baseLaw_cov_eq, mul_comm 2, pow_mul]; ring
    _ = (w₁.Y * w₂.X + w₁.W * w₂.J + w₁.J * w₂.W - (1 - q) * w₁.W * w₂.W) *
          (w₁.Z * w₂.Z - (1 - q) * w₁.X * w₂.Y) -
        (w₁.Z * w₂.X + w₁.X * w₂.J - (1 - q) * w₁.X * w₂.W) *
          (w₁.Y * w₂.Z + w₁.J * w₂.Y - (1 - q) * w₁.W * w₂.Y) := by
        rw [hind_W, hind_Z, hind_X, hind_Y]
    _ = w₁.J * w₁.Z * w₂.cov + w₂.J * w₂.Z * w₁.cov -
        (1 - q) * w₁.cov * w₂.cov - w₁.J * w₂.J * w₁.X * w₂.Y := by
        rw [Law.cov_eq, Law.cov_eq]; ring

theorem two_sep_cov_nonneg_of_bounds (q : ℝ) (w₁ w₂ : Law)
    (hq : 0 < q) (hq' : q < 1)
    (hJ1 : 0 ≤ w₁.J) (hJ2 : 0 ≤ w₂.J)
    (hC1 : 0 ≤ w₁.cov) (hC2 : 0 ≤ w₂.cov)
    (hX1 : 0 ≤ w₁.X) (hY2 : 0 ≤ w₂.Y)
    (hXZ1 : w₁.X ≤ w₁.Z) (hYZ2 : w₂.Y ≤ w₂.Z)
    (hu1 : 0 ≤ w₁.upper q) (hu2 : 0 ≤ w₂.upper q)
    (hf1 : 0 ≤ w₁.fstLower) (hs2 : 0 ≤ w₂.sndLower) :
    0 ≤ w₁.J * w₁.Z * w₂.cov + w₂.J * w₂.Z * w₁.cov -
      (1 - q) * w₁.cov * w₂.cov - w₁.J * w₂.J * w₁.X * w₂.Y := by
  have hup1 : (1 - q) * w₁.cov ≤ w₁.J * w₁.Z := sub_nonneg.mp hu1
  have hup2 : (1 - q) * w₂.cov ≤ w₂.J * w₂.Z := sub_nonneg.mp hu2
  have hfl1 : w₁.J * w₁.X ≤ w₁.cov := by
    have : 0 ≤ w₁.cov - (w₁.W + w₁.U) * w₁.J := hf1
    unfold Law.X; linarith
  have hsl2 : w₂.J * w₂.Y ≤ w₂.cov := by
    have : 0 ≤ w₂.cov - (w₂.W + w₂.V) * w₂.J := hs2
    unfold Law.Y; linarith
  have hxy_le : w₁.J * w₂.J * w₁.X * w₂.Y ≤ w₁.cov * w₂.cov := by
    have : (w₁.J * w₁.X) * (w₂.J * w₂.Y) ≤ w₁.cov * w₂.cov :=
      mul_le_mul hfl1 hsl2 (mul_nonneg hJ2 hY2) hC1
    linarith
  by_cases hc1 : w₁.cov ≤ w₁.J * w₁.Z
  · nlinarith
  by_cases hc2 : w₂.cov ≤ w₂.J * w₂.Z
  · nlinarith
  push Not at hc1 hc2
  have hxy_zz : w₁.J * w₂.J * w₁.X * w₂.Y ≤ (w₁.J * w₁.Z) * (w₂.J * w₂.Z) := by
    have : (w₁.J * w₁.X) * (w₂.J * w₂.Y) ≤ (w₁.J * w₁.Z) * (w₂.J * w₂.Z) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hXZ1 hJ1) (mul_le_mul_of_nonneg_left hYZ2 hJ2)
        (mul_nonneg hJ2 hY2) (mul_nonneg hJ1 (hX1.trans hXZ1))
    linarith
  have hd1 : w₁.cov - w₁.J * w₁.Z ≤ q * w₁.cov := by linarith
  have hd2 : w₂.cov - w₂.J * w₂.Z ≤ q * w₂.cov := by linarith
  have hd_prod : (w₁.cov - w₁.J * w₁.Z) * (w₂.cov - w₂.J * w₂.Z) ≤ q ^ 2 * (w₁.cov * w₂.cov) := by
    have := mul_le_mul hd1 hd2 (sub_nonneg.mpr hc2.le) (mul_nonneg hq.le hC1)
    linarith
  have hq2 : q ^ 2 * (w₁.cov * w₂.cov) ≤ q * (w₁.cov * w₂.cov) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg hC1 hC2)
  linarith

theorem two_sep_same_pair_nonneg_of_bounds {E : Ed V} {u v : V} {S T : Finset V} {E₁ E₂ : Ed V}
    (h : TwoSep E u v S T E₁ E₂) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha0 : a 0 ∈ T) (ha1 : a 1 ∈ T) (ha2 : a 2 ∈ S) (ha3 : a 3 ∈ S)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E, 0 ≤ z e)
    (hC1 : 0 ≤ (readLaw E₁ z q ∅ u v (a 2) (a 3)).cov)
    (hC2 : 0 ≤ (readLaw E₂ z q ∅ (a 0) (a 1) u v).cov)
    (hu1 : 0 ≤ (readLaw E₁ z q ∅ u v (a 2) (a 3)).upper q)
    (hu2 : 0 ≤ (readLaw E₂ z q ∅ (a 0) (a 1) u v).upper q)
    (hf1 : 0 ≤ (readLaw E₁ z q ∅ u v (a 2) (a 3)).fstLower)
    (hs2 : 0 ≤ (readLaw E₂ z q ∅ (a 0) (a 1) u v).sndLower) :
    0 ≤ (baseLaw E z q a).cov := by
  have hz1 : ∀ e ∈ E₁, 0 ≤ z e := fun e he => hz e (h.union_E ▸ mem_union_left _ he)
  have hz2 : ∀ e ∈ E₂, 0 ≤ z e := fun e he => hz e (h.union_E ▸ mem_union_right _ he)
  let w₁ := readLaw E₁ z q ∅ u v (a 2) (a 3)
  let w₂ := readLaw E₂ z q ∅ (a 0) (a 1) u v
  have hD1 : 0 ≤ w₁.D := by dsimp only [w₁, readLaw]; exact μ_nonneg E₁ z q ∅ _ hq hz1
  have hU1 : 0 ≤ w₁.U := by dsimp only [w₁, readLaw]; exact μ_nonneg E₁ z q ∅ _ hq hz1
  have hV1 : 0 ≤ w₁.V := by dsimp only [w₁, readLaw]; exact μ_nonneg E₁ z q ∅ _ hq hz1
  have hW1 : 0 ≤ w₁.W := by dsimp only [w₁, readLaw]; exact μ_nonneg E₁ z q ∅ _ hq hz1
  have hJ1 : 0 ≤ w₁.J := by dsimp only [w₁, readLaw]; exact μ_nonneg E₁ z q ∅ _ hq hz1
  have hD2 : 0 ≤ w₂.D := by dsimp only [w₂, readLaw]; exact μ_nonneg E₂ z q ∅ _ hq hz2
  have hU2 : 0 ≤ w₂.U := by dsimp only [w₂, readLaw]; exact μ_nonneg E₂ z q ∅ _ hq hz2
  have hV2 : 0 ≤ w₂.V := by dsimp only [w₂, readLaw]; exact μ_nonneg E₂ z q ∅ _ hq hz2
  have hW2 : 0 ≤ w₂.W := by dsimp only [w₂, readLaw]; exact μ_nonneg E₂ z q ∅ _ hq hz2
  have hJ2 : 0 ≤ w₂.J := by dsimp only [w₂, readLaw]; exact μ_nonneg E₂ z q ∅ _ hq hz2
  have hpos := two_sep_cov_nonneg_of_bounds q w₁ w₂ hq hq' hJ1 hJ2 hC1 hC2
    (by unfold Law.X; linarith) (by unfold Law.Y; linarith)
    (by unfold Law.X Law.Z; linarith) (by unfold Law.Y Law.Z; linarith)
    hu1 hu2 hf1 hs2
  rw [← two_sep_same_pair_eq h z q a ha0 ha1 ha2 ha3] at hpos
  exact nonneg_of_mul_nonneg_right hpos (pow_pos hq _)

end TwoSepPair

section UpperAlgebra

theorem upper_fst_snd_implies_Q1 {R J E A B h : ℝ}
    (hJ : 0 ≤ J) (hE : 0 ≤ E) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAR : A ≤ R) (hBR : B ≤ R)
    (hup : h * E ≤ J * R) (hf : J * A ≤ E) (hs : J * B ≤ E) :
    0 ≤ 2 * R * J * E - h * E ^ 2 - J ^ 2 * (A - B) ^ 2 := by
  have habs_R : |A - B| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs_E : J * |A - B| ≤ E := by
    have hJA : 0 ≤ J * A := mul_nonneg hJ hA
    have hJB : 0 ≤ J * B := mul_nonneg hJ hB
    rw [← abs_of_nonneg hJ, ← abs_mul, mul_sub]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : J ^ 2 * (A - B) ^ 2 ≤ R * J * E := by
    have h1 : (J * |A - B|) ^ 2 = J ^ 2 * (A - B) ^ 2 := by rw [mul_pow, sq_abs]
    have h2 : (J * |A - B|) * (J * |A - B|) ≤ E * (J * R) :=
      mul_le_mul habs_E (mul_le_mul_of_nonneg_left habs_R hJ) (by positivity) hE
    nlinarith
  have hh : h * E ^ 2 ≤ R * J * E := by
    have := mul_le_mul_of_nonneg_right hup hE
    nlinarith
  linarith

theorem upper_fst_snd_implies_Q1_strict {R J E A B h : ℝ}
    (hJ : 0 ≤ J) (hE : 0 ≤ E) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAR : A ≤ R) (hBR : B ≤ R)
    (hup : h * E ≤ J * (R - J)) (hf : J * A ≤ E) (hs : J * B ≤ E) :
    0 ≤ 2 * R * J * E - h * E ^ 2 - J ^ 2 * (A - B) ^ 2 :=
  upper_fst_snd_implies_Q1 hJ hE hA hB hAR hBR (by nlinarith) hf hs

theorem upper_law_implies_sym_quartic_one {q : ℝ} (w : Law)
    (hq : 0 < q) (_hq' : q < 1)
    (hJ : 0 ≤ w.J) (hU : 0 ≤ w.U) (hW : 0 ≤ w.W) (hXZ : w.X ≤ w.Z)
    (hXY : w.X = w.Y)
    (hup : 0 ≤ w.upper q) (hf : 0 ≤ w.fstLower) :
    0 ≤ 2 * w.J * w.Z * w.cov - (1 - q) * w.cov ^ 2 -
      w.J ^ 2 * (w.X ^ 2 + w.Y ^ 2 + 2 * w.J * w.W - (1 - q) * w.W ^ 2) := by
  have hfact : 2 * w.J * w.Z * w.cov - (1 - q) * w.cov ^ 2 -
      w.J ^ 2 * (w.X ^ 2 + w.Y ^ 2 + 2 * w.J * w.W - (1 - q) * w.W ^ 2) =
      (w.cov - w.J * w.W) * (2 * w.J * (w.Z + w.J) - (1 - q) * (w.cov + w.J * w.W)) := by
    rw [Law.cov_eq, ← hXY]
    ring
  rw [hfact]
  have hWX : w.W ≤ w.X := by unfold Law.X; linarith
  have h1 : 0 ≤ w.cov - w.J * w.W := by
    have : 0 ≤ w.cov - (w.W + w.U) * w.J := hf
    nlinarith
  have h2 : 0 ≤ 2 * w.J * (w.Z + w.J) - (1 - q) * (w.cov + w.J * w.W) := by
    have hup' : 0 ≤ w.J * w.Z - (1 - q) * w.cov := hup
    have hWZ : (1 - q) * w.W ≤ w.Z := by nlinarith
    nlinarith
  exact mul_nonneg h1 h2

end UpperAlgebra
end RC.Hub
