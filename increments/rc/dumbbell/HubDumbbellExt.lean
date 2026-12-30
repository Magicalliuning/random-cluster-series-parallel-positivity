import HubDumbbellCross
import HubUltraCore
import Mathlib.Algebra.BigOperators.Fin

/-!
Graph-level 2-vertex dumbbell extension (`dumbbell_extension`, `dumbbell_between`),
unconditional proof of the four-point correlation inequality for all graphs on at
most 6 vertices (`six_vertex_correlation`), and strengthened ultra-dumbbell core
equivalence (`ultra_dumbbell_core_iff`: every active unmarked component of
`G \ {a 0, a 1, a 2, a 3}` has at least 3 vertices, alongside `UltraCore`).
-/

noncomputable section
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

section DumbbellGraph
variable {V : Type*} [Finite V]

private lemma bit_eq_ite_testBit (n k : ℕ) :
    ((n >>> k) &&& 1) = if n.testBit k then 1 else 0 := by
  unfold Nat.testBit
  cases h : ((n >>> k) &&& 1 == 1)
  · have := bit_zero_or_one n k; simp_all
  · simp_all

private lemma bit_and15 (m k : ℕ) (hk : k < 4) :
    ((m &&& 15) >>> k) &&& 1 = (m >>> k) &&& 1 := by
  rw [bit_eq_ite_testBit, bit_eq_ite_testBit, Nat.testBit_and]
  have h15 : (15 : ℕ).testBit k = true := by interval_cases k <;> decide
  simp [h15]

private lemma bit_hi4 (m k : ℕ) (hk : k < 4) :
    (((m >>> 4) &&& 15) >>> k) &&& 1 = (m >>> (k + 4)) &&& 1 := by
  rw [bit_and15 _ k hk, bit_eq_ite_testBit, bit_eq_ite_testBit, Nat.testBit_shiftRight]
  rw [Nat.add_comm]

private lemma bit_or_eq_one_iff (a b k : ℕ) :
    (((a ||| b) >>> k) &&& 1 = 1) ↔ ((a >>> k) &&& 1 = 1 ∨ (b >>> k) &&& 1 = 1) := by
  rw [bit_eq_ite_testBit, bit_eq_ite_testBit, bit_eq_ite_testBit, Nat.testBit_or]
  cases a.testBit k <;> cases b.testBit k <;> simp

private lemma bit_or_val (a b k : ℕ) :
    (((a ||| b) >>> k) &&& 1) = (((a >>> k) &&& 1) ||| ((b >>> k) &&& 1)) := by
  rw [bit_eq_ite_testBit, bit_eq_ite_testBit, bit_eq_ite_testBit, Nat.testBit_or]
  cases a.testBit k <;> cases b.testBit k <;> decide

private lemma bit_lt16_hi (n e : ℕ) (hn : n < 16) (he : 4 ≤ e) :
    (n >>> e) &&& 1 = 0 := by
  rw [bit_eq_ite_testBit]
  have hpow : 16 ≤ 2 ^ e := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) he)
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hn hpow)]
  rfl

def twoStarEdges (E : Ed V) (u v : V) (a : Quad V) : Ed V :=
  starEdges (starEdges E u a) v a

def dumbbellEdges (E : Ed V) (u v : V) (a : Quad V) : Ed V :=
  insert s(u, v) (twoStarEdges E u v a)

def armEdge (u v : V) (a : Quad V) (e : Fin 8) : Sym2 V :=
  if h : e.val < 4 then s(u, a ⟨e.val, h⟩) else s(v, a ⟨e.val - 4, by omega⟩)

def armsMask (u v : V) (a : Quad V) (m : ℕ) : Ed V :=
  (univ.filter fun e : Fin 8 => (m >>> e.val) &&& 1 = 1).image (armEdge u v a)

def arms4 (u : V) (a : Quad V) (m4 : ℕ) : Ed V :=
  (univ.filter fun i : Fin 4 => (m4 >>> i.val) &&& 1 = 1).image fun i => s(u, a i)

omit [Finite V] in
lemma armEdge_inj {u v : V} {a : Quad V} (huv : u ≠ v)
    (hu : ∀ j, a j ≠ u) (hv : ∀ j, a j ≠ v) (ha : Function.Injective a) :
    Function.Injective (armEdge u v a) := by
  intro e1 e2 heq
  unfold armEdge at heq
  split_ifs at heq with h1 h2 h2
  · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · have hval : e1.val = e2.val := congrArg (fun x : Fin 4 => x.val) (ha h)
      exact Fin.ext hval
    · exact absurd h.symm (hu _)
  · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h huv
    · exact absurd h.symm (hu _)
  · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h.symm huv
    · exact absurd h.symm (hv _)
  · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · have hval : e1.val - 4 = e2.val - 4 := congrArg Fin.val (ha h)
      exact Fin.ext (by omega)
    · exact absurd h.symm (hv _)

omit [Finite V] in
lemma armsMask_eq_union (u v : V) (a : Quad V) (m : ℕ) :
    armsMask u v a m = arms4 u a (m &&& 15) ∪ arms4 v a ((m >>> 4) &&& 15) := by
  ext s
  simp only [armsMask, arms4, mem_union, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨e, he, rfl⟩
    by_cases h4 : e.val < 4
    · left
      refine ⟨⟨e.val, h4⟩, ?_, by simp [armEdge, h4]⟩
      rw [bit_and15 m e.val h4]; exact he
    · right
      refine ⟨⟨e.val - 4, by omega⟩, ?_, by simp [armEdge, h4]⟩
      have heq := bit_hi4 m (e.val - 4) (by omega)
      rw [show e.val - 4 + 4 = e.val by omega] at heq
      rw [heq]; exact he
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · refine ⟨⟨i.val, by omega⟩, ?_, by simp [armEdge, i.isLt]⟩
      rw [← bit_and15 m i.val i.isLt]; exact hi
    · refine ⟨⟨i.val + 4, by omega⟩, ?_, by simp [armEdge]⟩
      rw [← bit_hi4 m i.val i.isLt]; exact hi

omit [Finite V] in
lemma twoStarEdges_eq_union (E : Ed V) (u v : V) (a : Quad V) :
    twoStarEdges E u v a = E ∪ armsMask u v a 255 := by
  ext s
  simp only [twoStarEdges, starEdges, armsMask, mem_insert, mem_union, mem_image, mem_filter,
    mem_univ, true_and]
  constructor
  · intro hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hs
    · exact Or.inr ⟨⟨4, by omega⟩, by decide, by simp [armEdge]⟩
    · exact Or.inr ⟨⟨5, by omega⟩, by decide, by simp [armEdge]⟩
    · exact Or.inr ⟨⟨6, by omega⟩, by decide, by simp [armEdge]⟩
    · exact Or.inr ⟨⟨7, by omega⟩, by decide, by simp [armEdge]⟩
    · exact Or.inr ⟨⟨0, by omega⟩, by decide, by simp [armEdge]⟩
    · exact Or.inr ⟨⟨1, by omega⟩, by decide, by simp [armEdge]⟩
    · exact Or.inr ⟨⟨2, by omega⟩, by decide, by simp [armEdge]⟩
    · exact Or.inr ⟨⟨3, by omega⟩, by decide, by simp [armEdge]⟩
    · exact Or.inl hs
  · rintro (hs | ⟨e, _, rfl⟩)
    · tauto
    · fin_cases e <;> simp [armEdge]

omit [Finite V] in
lemma armsMask_disjoint_E {E : Ed V} {u v : V} {a : Quad V}
    (huE : ∀ x, s(u, x) ∉ E) (hvE : ∀ x, s(v, x) ∉ E) (m : ℕ) :
    Disjoint E (armsMask u v a m) := by
  rw [disjoint_left]
  intro s hsE hsA
  simp only [armsMask, mem_image, mem_filter, mem_univ, true_and] at hsA
  obtain ⟨e, _, rfl⟩ := hsA
  unfold armEdge at hsE
  split_ifs at hsE
  · exact huE _ hsE
  · exact hvE _ hsE

private lemma testBit_two_pow_add_false (n idx k : ℕ) (h0 : n.testBit idx = false) :
    (2 ^ idx + n).testBit k = (decide (idx = k) || n.testBit k) := by
  have hdiv0 : n / 2 ^ idx % 2 = 0 := by
    simpa [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two] using h0
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two]
  by_cases hlt : k < idx
  · have hpow : 2 ^ idx = 2 ^ (idx - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
    have heven : 2 ∣ 2 ^ (idx - k) := dvd_pow_self 2 (by omega)
    obtain ⟨c, hc⟩ := heven
    rw [show 2 ^ idx + n = n + 2 ^ (idx - k) * 2 ^ k by rw [← hpow]; ring,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), hc, Nat.add_mul_mod_self_left]
    simp [show idx ≠ k by omega]
  · by_cases heq : idx = k
    · subst heq
      rw [Nat.add_comm, Nat.add_div_right n (Nat.two_pow_pos idx)]
      simp [Nat.add_mod, hdiv0]
    · have hgt : idx < k := by omega
      have hpow : 2 ^ k = 2 ^ idx * 2 ^ (k - idx) := by rw [← pow_add]; congr 1; omega
      have h1 : (2 ^ idx + n) / 2 ^ k = ((2 ^ idx + n) / 2 ^ idx) / 2 ^ (k - idx) := by
        rw [Nat.div_div_eq_div_mul, ← hpow]
      have h2 : n / 2 ^ k = (n / 2 ^ idx) / 2 ^ (k - idx) := by
        rw [Nat.div_div_eq_div_mul, ← hpow]
      have hadd : (2 ^ idx + n) / 2 ^ idx = n / 2 ^ idx + 1 := by
        rw [Nat.add_comm, Nat.add_div_right n (Nat.two_pow_pos idx)]
      have hev : 2 ∣ 2 ^ (k - idx) := dvd_pow_self 2 (by omega)
      have hqeq : (n / 2 ^ idx + 1) / 2 ^ (k - idx) = (n / 2 ^ idx) / 2 ^ (k - idx) := by
        obtain ⟨m, hm⟩ : ∃ m, n / 2 ^ idx = 2 * m := ⟨n / 2 ^ idx / 2, by omega⟩
        obtain ⟨d, hd⟩ := hev
        have hpos : 0 < d := by
          have : 0 < 2 ^ (k - idx) := Nat.two_pow_pos _; omega
        rw [hm, hd]
        have hA : (2 * m + 1) / (2 * d) = m / d := by
          have hdm := Nat.div_add_mod m d
          have hlt := Nat.mod_lt m hpos
          have hm1 : m / d * (2 * d) = 2 * (d * (m / d)) := by ring
          have hm2 : (m / d + 1) * (2 * d) = 2 * (d * (m / d)) + 2 * d := by ring
          exact Nat.div_eq_of_lt_le (m := 2 * m + 1) (n := 2 * d) (k := m / d)
            (by omega) (by omega)
        have hB : (2 * m) / (2 * d) = m / d := Nat.mul_div_mul_left m d (by decide)
        rw [hA, hB]
      rw [h1, hadd, hqeq, ← h2]
      simp [heq]

private lemma testBit_sum_two_pow (T : Finset (Fin 8)) :
    ∀ k : ℕ, (∑ i ∈ T, 2 ^ i.val).testBit k = decide (∃ i ∈ T, i.val = k) := by
  induction T using Finset.induction_on with
  | empty => intro k; simp
  | @insert x T hx ih =>
    intro k
    rw [sum_insert hx]
    have h0 : (∑ i ∈ T, 2 ^ i.val).testBit x.val = false := by
      rw [ih x.val, decide_eq_false_iff_not]
      rintro ⟨i, hi, heq⟩; exact hx (Fin.ext heq ▸ hi)
    rw [testBit_two_pow_add_false _ x.val k h0, ih k]
    by_cases hkx : x.val = k
    · subst hkx; simp [mem_insert]
    · simp only [hkx, decide_false, Bool.false_or]
      congr 1; simp only [mem_insert]
      exact propext ⟨fun ⟨i, hi, h⟩ => ⟨i, Or.inr hi, h⟩,
        fun ⟨i, hi, h⟩ => hi.elim (fun h' => absurd (h' ▸ h) hkx) (fun h' => ⟨i, h', h⟩)⟩

omit [Finite V] in
lemma armsMask_powerset_bij {u v : V} {a : Quad V} (huv : u ≠ v)
    (hu : ∀ j, a j ≠ u) (hv : ∀ j, a j ≠ v) (ha : Function.Injective a) :
    ∀ B ⊆ armsMask u v a 255, ∃! m : Fin 256, armsMask u v a m.val = B := by
  intro B hB
  let S : Finset (Fin 8) := univ.filter fun e => armEdge u v a e ∈ B
  let m0 : ℕ := ∑ e ∈ S, 2 ^ e.val
  have hm0_lt : m0 < 256 := by
    have h1 : m0 ≤ ∑ e : Fin 8, 2 ^ e.val := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have h2 : (∑ e : Fin 8, 2 ^ e.val) = 255 := by decide
    omega
  have hbit_m0 : ∀ e : Fin 8, (m0 >>> e.val) &&& 1 = if e ∈ S then 1 else 0 := by
    intro e
    have htb : m0.testBit e.val = decide (e ∈ S) := by
      rw [testBit_sum_two_pow S e.val]
      congr 1
      exact propext ⟨fun ⟨i, hi, h⟩ => Fin.ext h ▸ hi, fun h => ⟨e, h, rfl⟩⟩
    have := bit_zero_or_one m0 e.val
    unfold Nat.testBit at htb
    split_ifs with heS <;> simp_all
  refine ⟨⟨m0, hm0_lt⟩, ?_, ?_⟩
  · ext s
    simp only [armsMask, mem_image, mem_filter, mem_univ, true_and, hbit_m0]
    constructor
    · rintro ⟨e, he, rfl⟩
      split_ifs at he with hS
      · exact (mem_filter.mp hS).2
    · intro hsB
      have hs255 := hB hsB
      simp only [armsMask, mem_image, mem_filter, mem_univ, true_and] at hs255
      obtain ⟨e, _, rfl⟩ := hs255
      refine ⟨e, ?_, rfl⟩
      have heS : e ∈ S := mem_filter.mpr ⟨mem_univ _, hsB⟩
      simp [heS]
  · intro m hm
    apply Fin.ext
    apply nat_eq_of_bits m.isLt hm0_lt
    intro e he
    have hbit : ∀ k : Fin 8, (m.val >>> k.val) &&& 1 = 1 ↔ armEdge u v a k ∈ B := by
      intro k; rw [← hm]
      simp only [armsMask, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun hk => ⟨k, hk, rfl⟩, fun ⟨k', hk', heq⟩ => armEdge_inj huv hu hv ha heq ▸ hk'⟩
    have hk := hbit ⟨e, he⟩
    have hm0k := hbit_m0 ⟨e, he⟩
    rcases bit_zero_or_one m.val e with h0 | h1
    · rw [h0, hm0k]; split_ifs with hS
      · have h1' : (m.val >>> e) &&& 1 = 1 := hk.mpr (mem_filter.mp hS).2
        omega
      · rfl
    · rw [h1, hm0k]; split_ifs with hS
      · rfl
      · exact absurd (mem_filter.mpr ⟨mem_univ (⟨e, he⟩ : Fin 8), hk.mp h1⟩) hS

lemma twoStar_sum_expand (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (u v : V) (a : Quad V)
    (huv : u ≠ v) (huE : ∀ x, s(u, x) ∉ E) (hvE : ∀ x, s(v, x) ∉ E)
    (hu : ∀ j, a j ≠ u) (hv : ∀ j, a j ≠ v) (ha : Function.Injective a)
    (I : Ed V) (X : Event V) :
    μ (twoStarEdges E u v a) z q I X =
      ∑ m : Fin 256, (∏ e ∈ armsMask u v a m.val, z e) * μ E z q (I ∪ armsMask u v a m.val) X := by
  rw [twoStarEdges_eq_union]
  have hd := armsMask_disjoint_E (a := a) huE hvE 255
  unfold μ
  rw [separate_sum hd, sum_comm]
  refine sum_bij (fun B hB => (armsMask_powerset_bij huv hu hv ha B (mem_powerset.mp hB)).choose)
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro B₁ hB₁ B₂ hB₂ heq
    have h1 := (armsMask_powerset_bij huv hu hv ha B₁ (mem_powerset.mp hB₁)).choose_spec.1
    have h2 := (armsMask_powerset_bij huv hu hv ha B₂ (mem_powerset.mp hB₂)).choose_spec.1
    rw [← h1, ← h2, heq]
  · intro m _
    have hsub : armsMask u v a m.val ⊆ armsMask u v a 255 := by
      intro s hs
      simp only [armsMask, mem_image, mem_filter, mem_univ, true_and] at hs ⊢
      obtain ⟨e, _, rfl⟩ := hs
      refine ⟨e, ?_, rfl⟩
      fin_cases e <;> decide
    refine ⟨armsMask u v a m.val, mem_powerset.mpr hsub, ?_⟩
    exact ((armsMask_powerset_bij huv hu hv ha _ hsub).choose_spec.2 m rfl).symm
  · intro B hB
    have hBm := (armsMask_powerset_bij huv hu hv ha B (mem_powerset.mp hB)).choose_spec.1
    rw [hBm, mul_sum]
    refine sum_congr rfl fun A hA => ?_
    have hdAB : Disjoint A B := hd.mono (mem_powerset.mp hA) (mem_powerset.mp hB)
    rw [prod_union hdAB, show I ∪ (A ∪ B) = (I ∪ B) ∪ A by ac_rfl]
    split_ifs
    · ring
    · ring

omit [Finite V] in
lemma prod_armsMask (z : Sym2 V → ℝ) (q : ℝ) (u v : V) (a : Quad V)
    (huv : u ≠ v) (hu : ∀ j, a j ≠ u) (hv : ∀ j, a j ≠ v) (ha : Function.Injective a)
    (v8 : Fin 8 → ℝ) (hz : ∀ e : Fin 8, z (armEdge u v a e) = q * v8 e) (m : ℕ) :
    (∏ e ∈ armsMask u v a m, z e) =
      q ^ (popcount4 (m &&& 15) + popcount4 ((m >>> 4) &&& 15)) * prodMask v8 m := by
  unfold armsMask
  rw [prod_image (fun x _ y _ h => armEdge_inj huv hu hv ha h)]
  have hcard : (univ.filter fun e : Fin 8 => (m >>> e.val) &&& 1 = 1).card =
      popcount4 (m &&& 15) + popcount4 ((m >>> 4) &&& 15) := by
    have hsum : (univ.filter fun e : Fin 8 => (m >>> e.val) &&& 1 = 1).card =
        ∑ e : Fin 8, if (m >>> e.val) &&& 1 = 1 then 1 else 0 := by simp
    rw [hsum]
    rw [Fin.sum_univ_eight]
    unfold popcount4
    have hb : ∀ k < 8, (if (m >>> k) &&& 1 = 1 then 1 else 0) = (m >>> k) &&& 1 := fun k _ => by
      rcases bit_zero_or_one m k with h | h <;> simp [h]
    have h0 : (m &&& 15) &&& 1 = (m >>> 0) &&& 1 := bit_and15 m 0 (by decide)
    have h1 : ((m &&& 15) >>> 1) &&& 1 = (m >>> 1) &&& 1 := bit_and15 m 1 (by decide)
    have h2 : ((m &&& 15) >>> 2) &&& 1 = (m >>> 2) &&& 1 := bit_and15 m 2 (by decide)
    have h3 : ((m &&& 15) >>> 3) &&& 1 = (m >>> 3) &&& 1 := bit_and15 m 3 (by decide)
    have h4 : ((m >>> 4) &&& 15) &&& 1 = (m >>> 4) &&& 1 := bit_hi4 m 0 (by decide)
    have h5 : (((m >>> 4) &&& 15) >>> 1) &&& 1 = (m >>> 5) &&& 1 := bit_hi4 m 1 (by decide)
    have h6 : (((m >>> 4) &&& 15) >>> 2) &&& 1 = (m >>> 6) &&& 1 := bit_hi4 m 2 (by decide)
    have h7 : (((m >>> 4) &&& 15) >>> 3) &&& 1 = (m >>> 7) &&& 1 := bit_hi4 m 3 (by decide)
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 8).val = 3 from rfl,
      show (4 : Fin 8).val = 4 from rfl, show (5 : Fin 8).val = 5 from rfl,
      show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl,
      hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
      hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega),
      h0, h1, h2, h3, h4, h5, h6, h7]
    omega
  rw [← hcard]
  have h1 : (∏ e ∈ univ.filter (fun e : Fin 8 => (m >>> e.val) &&& 1 = 1), z (armEdge u v a e)) =
      (∏ e ∈ univ.filter (fun e : Fin 8 => (m >>> e.val) &&& 1 = 1), q) *
      (∏ e ∈ univ.filter (fun e : Fin 8 => (m >>> e.val) &&& 1 = 1), v8 e) := by
    rw [← prod_mul_distrib]; refine prod_congr rfl fun e _ => hz e
  rw [h1, prod_const]
  congr 1
  unfold prodMask
  rw [prod_filter]

omit [Finite V] in
lemma arms4_eq_addArms (u : V) (a : Quad V) :
    arms4 u a 0 = ∅ ∧
    arms4 u a 1 = addArms u a [0] ∧
    arms4 u a 2 = addArms u a [1] ∧
    arms4 u a 3 = addArms u a [1, 0] ∧
    arms4 u a 4 = addArms u a [2] ∧
    arms4 u a 5 = addArms u a [2, 0] ∧
    arms4 u a 6 = addArms u a [2, 1] ∧
    arms4 u a 7 = addArms u a [1, 2, 0] ∧
    arms4 u a 8 = addArms u a [3] ∧
    arms4 u a 9 = addArms u a [3, 0] ∧
    arms4 u a 10 = addArms u a [3, 1] ∧
    arms4 u a 11 = addArms u a [1, 3, 0] ∧
    arms4 u a 12 = addArms u a [3, 2] ∧
    arms4 u a 13 = addArms u a [2, 3, 0] ∧
    arms4 u a 14 = addArms u a [2, 3, 1] ∧
    arms4 u a 15 = addArms u a [1, 2, 3, 0] := by
  have hmem : ∀ (k : ℕ) (L : List (Fin 4)),
      (∀ i : Fin 4, ((k >>> i.val) &&& 1 = 1) ↔ i ∈ L) → arms4 u a k = addArms u a L := by
    intro k L hL
    ext s
    have hadd : ∀ (M : List (Fin 4)), s ∈ addArms u a M ↔ ∃ i ∈ M, s(u, a i) = s := by
      intro M; induction M with
      | nil => simp [addArms]
      | cons i M ih => simp [addArms, ih, eq_comm]
    simp only [arms4, mem_image, mem_filter, mem_univ, true_and, hadd, hL]
  refine ⟨?_, hmem 1 [0] (by decide), hmem 2 [1] (by decide), hmem 3 [1, 0] (by decide),
    hmem 4 [2] (by decide), hmem 5 [2, 0] (by decide), hmem 6 [2, 1] (by decide),
    hmem 7 [1, 2, 0] (by decide), hmem 8 [3] (by decide), hmem 9 [3, 0] (by decide),
    hmem 10 [3, 1] (by decide), hmem 11 [1, 3, 0] (by decide), hmem 12 [3, 2] (by decide),
    hmem 13 [2, 3, 0] (by decide), hmem 14 [2, 3, 1] (by decide), hmem 15 [1, 2, 3, 0] (by decide)⟩
  ext s; simp only [arms4, mem_image, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  rintro ⟨i, hi, _⟩; fin_cases i <;> simp at hi

lemma arms4_collapse (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (u : V) (a : Quad V)
    (huE : ∀ x, s(u, x) ∉ E) (hu : ∀ j, a j ≠ u)
    (X : Event V) (hx : Watches a X) (f : Law → ℝ)
    (hf : ∀ I r, f ((readLaw E z q I (a 0) (a 1) (a 2) (a 3)).scale r) = r * μ E z q I X)
    (m4 : ℕ) (hm4 : m4 < 16) :
    q ^ popcount4 m4 * μ E z q (arms4 u a m4) X = f (book q (masses E z q a) m4) := by
  have bridge := arm_term E z q u a huE hu X hx f hf
  have h0 : f (w00 q (masses E z q a)) = μ E z q ∅ X := by
    rw [← row_w00, ← profile_law, hf]; simp [pins]
  have h1 (i : Fin 4) : q * μ E z q (addArms u a [i]) X = μ E z q ∅ X := by
    simpa only [List.nil_append, addArms, List.map_nil, pins] using collapse E z q u a huE hu X hx i []
  have hset := arms4_eq_addArms u a
  interval_cases m4
  · rw [hset.1]; simp [popcount4, book, h0]
  · rw [hset.2.1]; simp [popcount4, book, h0, h1 0]
  · rw [hset.2.2.1]; simp [popcount4, book, h0, h1 1]
  · rw [hset.2.2.2.1]; simpa [popcount4, book, row_w03] using (bridge 0 [1]).symm
  · rw [hset.2.2.2.2.1]; simp [popcount4, book, h0, h1 2]
  · rw [hset.2.2.2.2.2.1]; simpa [popcount4, book, row_w05] using (bridge 0 [2]).symm
  · rw [hset.2.2.2.2.2.2.1]; simpa [popcount4, book, row_w06] using (bridge 1 [2]).symm
  · rw [hset.2.2.2.2.2.2.2.1]; simpa [popcount4, book, row_w07] using (bridge 0 [1, 2]).symm
  · rw [hset.2.2.2.2.2.2.2.2.1]; simp [popcount4, book, h0, h1 3]
  · rw [hset.2.2.2.2.2.2.2.2.2.1]; simpa [popcount4, book, row_w09] using (bridge 0 [3]).symm
  · rw [hset.2.2.2.2.2.2.2.2.2.2.1]; simpa [popcount4, book, row_w10] using (bridge 1 [3]).symm
  · rw [hset.2.2.2.2.2.2.2.2.2.2.2.1]; simpa [popcount4, book, row_w11] using (bridge 0 [1, 3]).symm
  · rw [hset.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa [popcount4, book, row_w12] using (bridge 2 [3]).symm
  · rw [hset.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa [popcount4, book, row_w13] using (bridge 0 [2, 3]).symm
  · rw [hset.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa [popcount4, book, row_w14] using (bridge 1 [2, 3]).symm
  · rw [hset.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; simpa [popcount4, book, row_w15] using (bridge 0 [1, 2, 3]).symm

private lemma shrinks_merge_v {u v : V} {a : Quad V} (huv : u ≠ v) (hv : ∀ j, a j ≠ v)
    (F : Ed V) (hvF : ∀ x, s(v, x) ∉ F) (S : Finset (Fin 4)) :
    Shrinks v u ((S.image fun i => s(v, a i)) ∪ insert s(u, v) F)
                ((S.image fun i => s(u, a i)) ∪ F) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [image_empty, empty_union]
    rw [Sym2.eq_swap]
    exact first_arm hvF huv.symm
  | @insert i S hi ih =>
    rw [image_insert, image_insert, insert_union, insert_union]
    exact ih.arm (a i) (hv i)

lemma collapse_v_into_u (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (u v : V) (a : Quad V)
    (huv : u ≠ v) (hvE : ∀ x, s(v, x) ∉ E) (_hu : ∀ j, a j ≠ u) (hv : ∀ j, a j ≠ v)
    (X : Event V) (hx : Watches a X) (m : ℕ) :
    q * μ E z q (insert s(u, v) (armsMask u v a m)) X =
      μ E z q (arms4 u a ((m &&& 15) ||| ((m >>> 4) &&& 15))) X := by
  rw [armsMask_eq_union]
  unfold μ
  rw [mul_sum]
  refine sum_congr rfl fun F hF => ?_
  have hvF : ∀ x, s(v, x) ∉ arms4 u a (m &&& 15) ∪ F := by
    intro x hmem
    rcases mem_union.mp hmem with ha | hFE
    · simp only [arms4, mem_image, mem_filter, mem_univ, true_and] at ha
      obtain ⟨i, _, heq⟩ := ha
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact huv h1
      · exact hv i h2
    · exact hvE x (mem_powerset.mp hF hFE)
  have hsh := shrinks_merge_v huv hv (arms4 u a (m &&& 15) ∪ F) hvF
    (univ.filter fun i : Fin 4 => (((m >>> 4) &&& 15) >>> i.val) &&& 1 = 1)
  have heqL : ((univ.filter fun i : Fin 4 => (((m >>> 4) &&& 15) >>> i.val) &&& 1 = 1).image fun i => s(v, a i)) ∪
      insert s(u, v) (arms4 u a (m &&& 15) ∪ F) =
      insert s(u, v) (arms4 u a (m &&& 15) ∪ arms4 v a ((m >>> 4) &&& 15)) ∪ F := by
    unfold arms4; ext e; simp only [mem_union, mem_insert]; tauto
  have heqR : ((univ.filter fun i : Fin 4 => (((m >>> 4) &&& 15) >>> i.val) &&& 1 = 1).image fun i => s(u, a i)) ∪
      (arms4 u a (m &&& 15) ∪ F) =
      arms4 u a ((m &&& 15) ||| ((m >>> 4) &&& 15)) ∪ F := by
    unfold arms4; ext e
    simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | hFE)
      · left; refine ⟨i, (bit_or_eq_one_iff _ _ i.val).mpr (Or.inr hi), rfl⟩
      · left; refine ⟨i, (bit_or_eq_one_iff _ _ i.val).mpr (Or.inl hi), rfl⟩
      · exact Or.inr hFE
    · rintro (⟨i, hi, rfl⟩ | hFE)
      · have hor := (bit_or_eq_one_iff (m &&& 15) ((m >>> 4) &&& 15) i.val).mp hi
        rcases hor with h1 | h2
        · exact Or.inr (Or.inl ⟨i, h1, rfl⟩)
        · exact Or.inl ⟨i, h2, rfl⟩
      · exact Or.inr (Or.inr hFE)
  rw [heqL, heqR] at hsh
  have hw := watches_of_unmarked a v hv u _ _ hsh.paths
  have hX := hx _ _ hw.1 hw.2
  have hcc : q * q ^ CC (insert s(u, v) (arms4 u a (m &&& 15) ∪ arms4 v a ((m >>> 4) &&& 15)) ∪ F) =
      q ^ CC (arms4 u a ((m &&& 15) ||| ((m >>> 4) &&& 15)) ∪ F) := by
    rw [← hsh.count, pow_succ']
  by_cases hEv : X (arms4 u a ((m &&& 15) ||| ((m >>> 4) &&& 15)) ∪ F)
  · simp only [hX.mpr hEv, hEv, if_true, ← mul_assoc, hcc]
  · simp only [mt hX.mp hEv, hEv, if_false, zero_mul, mul_zero]

omit [Finite V] in
lemma popcount4_add (a b : ℕ) (ha : a < 16) (hb : b < 16) :
    popcount4 a + popcount4 b = popcount4 (a ||| b) + popcount4 (a &&& b) := by
  have h : ∀ x ∈ List.range 16, ∀ y ∈ List.range 16,
      popcount4 x + popcount4 y = popcount4 (x ||| y) + popcount4 (x &&& y) := by decide +kernel
  exact h a (List.mem_range.mpr ha) b (List.mem_range.mpr hb)

lemma collapse_dumbbell1 (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (u v : V) (a : Quad V)
    (huv : u ≠ v) (huE : ∀ x, s(u, x) ∉ E) (hvE : ∀ x, s(v, x) ∉ E)
    (hu : ∀ j, a j ≠ u) (hv : ∀ j, a j ≠ v)
    (X : Event V) (hx : Watches a X) (f : Law → ℝ)
    (hf : ∀ I r, f ((readLaw E z q I (a 0) (a 1) (a 2) (a 3)).scale r) = r * μ E z q I X)
    (hf_scale : ∀ (L : Law) (r : ℝ), f (L.scale r) = r * f L)
    (m : ℕ) :
    q * (q ^ (popcount4 (m &&& 15) + popcount4 ((m >>> 4) &&& 15)) *
      μ E z q (insert s(u, v) (armsMask u v a m)) X) =
    f (opLaw1 m q (masses E z q a)) := by
  have hmu : m &&& 15 < 16 := Nat.and_lt_two_pow m (by decide : 15 < 2 ^ 4)
  have hmv : (m >>> 4) &&& 15 < 16 := Nat.and_lt_two_pow _ (by decide : 15 < 2 ^ 4)
  have hor : (m &&& 15) ||| ((m >>> 4) &&& 15) < 16 := by
    have h : ∀ x ∈ List.range 16, ∀ y ∈ List.range 16, (x ||| y) < 16 := by decide +kernel
    exact h _ (List.mem_range.mpr hmu) _ (List.mem_range.mpr hmv)
  calc q * (q ^ (popcount4 (m &&& 15) + popcount4 ((m >>> 4) &&& 15)) *
          μ E z q (insert s(u, v) (armsMask u v a m)) X)
      = q ^ (popcount4 (m &&& 15) + popcount4 ((m >>> 4) &&& 15)) *
          (q * μ E z q (insert s(u, v) (armsMask u v a m)) X) := by ring
    _ = q ^ (popcount4 ((m &&& 15) ||| ((m >>> 4) &&& 15)) + popcount4 ((m &&& 15) &&& ((m >>> 4) &&& 15))) *
          μ E z q (arms4 u a ((m &&& 15) ||| ((m >>> 4) &&& 15))) X := by
        rw [popcount4_add _ _ hmu hmv, collapse_v_into_u E z q u v a huv hvE hu hv X hx m]
    _ = q ^ popcount4 ((m &&& 15) &&& ((m >>> 4) &&& 15)) *
          (q ^ popcount4 ((m &&& 15) ||| ((m >>> 4) &&& 15)) *
            μ E z q (arms4 u a ((m &&& 15) ||| ((m >>> 4) &&& 15))) X) := by rw [pow_add]; ring
    _ = q ^ popcount4 ((m &&& 15) &&& ((m >>> 4) &&& 15)) *
          f (book q (masses E z q a) ((m &&& 15) ||| ((m >>> 4) &&& 15))) := by
        rw [arms4_collapse E z q u a huE hu X hx f hf _ hor]
    _ = f (opLaw1 m q (masses E z q a)) := by
        unfold opLaw1; rw [hf_scale]

private lemma μ_insert_existing_conn (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (I : Ed V) (u v : V) (X : Event V) (hx : Watches a X) (hconn : ∀ F ⊆ E, CE u v (I ∪ F)) :
    μ E z q (insert s(u, v) I) X = μ E z q I X := by
  unfold μ
  refine sum_congr rfl fun F hF => ?_
  rw [insert_union]
  have hc := hconn F (mem_powerset.mp hF)
  have hcc : CC (insert s(u, v) (I ∪ F)) = CC (I ∪ F) := by
    have := count_insert (I ∪ F) u v; rw [if_pos hc, add_zero] at this; exact this
  have hce : ∀ x y, CE x y (insert s(u, v) (I ∪ F)) ↔ CE x y (I ∪ F) := by
    intro x y
    constructor
    · intro h
      let f : V → (spanningGraph (I ∪ F)).ConnectedComponent :=
        (spanningGraph (I ∪ F)).connectedComponentMk
      have hf : ∀ p r, s(p, r) ∈ insert s(u, v) (I ∪ F) → f p = f r := by
        intro p r hpr
        rcases mem_insert.mp hpr with heq | hm
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact SimpleGraph.ConnectedComponent.sound hc
          · exact SimpleGraph.ConnectedComponent.sound hc.symm
        · exact SimpleGraph.ConnectedComponent.sound (mem_conn hm)
      exact SimpleGraph.ConnectedComponent.eq.mp (walk_const f hf h)
    · exact inc_conn (subset_insert _ _)
  have hX : X (insert s(u, v) (I ∪ F)) ↔ X (I ∪ F) := hx _ _ (hce _ _) (hce _ _)
  by_cases hEv : X (I ∪ F)
  · simp only [hX.mpr hEv, hEv, if_true, hcc]
  · simp only [mt hX.mp hEv, hEv, if_false]

private lemma collapse_pendant_v (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v : V) (a : Quad V)
    (hv : ∀ j, a j ≠ v) (I : Ed V) (hvI : ∀ x, s(v, x) ∉ I) (hvE : ∀ x, s(v, x) ∉ E)
    (X : Event V) (hx : Watches a X) (j : Fin 4) :
    q * μ E z q (insert s(v, a j) I) X = μ E z q I X := by
  unfold μ; rw [mul_sum]
  refine sum_congr rfl fun F hF => ?_
  rw [insert_union]
  have hvIF : ∀ x, s(v, x) ∉ I ∪ F := fun x hx =>
    (mem_union.mp hx).elim (hvI x) (fun h => hvE x (mem_powerset.mp hF h))
  have hsh := first_arm hvIF (hv j).symm
  have hw := watches_of_unmarked a v hv (a j) _ _ hsh.paths
  have hX := hx _ _ hw.1 hw.2
  have hcc : q * q ^ CC (insert s(v, a j) (I ∪ F)) = q ^ CC (I ∪ F) := by
    rw [← hsh.count, pow_succ']
  by_cases hEv : X (I ∪ F)
  · simp only [hX.mpr hEv, hEv, if_true, ← mul_assoc, hcc]
  · simp only [mt hX.mp hEv, hEv, if_false, zero_mul, mul_zero]

private lemma collapse_pair_v (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v : V) (a : Quad V)
    (hv : ∀ j, a j ≠ v) (I : Ed V) (hvI : ∀ x, s(v, x) ∉ I) (hvE : ∀ x, s(v, x) ∉ E)
    (X : Event V) (hx : Watches a X) (j₁ j₂ : Fin 4) :
    q * μ E z q (insert s(v, a j₂) (insert s(v, a j₁) I)) X =
      μ E z q (insert s(a j₁, a j₂) I) X := by
  unfold μ; rw [mul_sum]
  refine sum_congr rfl fun F hF => ?_
  rw [insert_union, insert_union, insert_union]
  have hvIF : ∀ x, s(v, x) ∉ I ∪ F := fun x hx =>
    (mem_union.mp hx).elim (hvI x) (fun h => hvE x (mem_powerset.mp hF h))
  have hsh := (first_arm hvIF (hv j₁).symm).arm (a j₂) (hv j₂)
  have hw := watches_of_unmarked a v hv (a j₁) _ _ hsh.paths
  have hX := hx _ _ hw.1 hw.2
  have hcc : q * q ^ CC (insert s(v, a j₂) (insert s(v, a j₁) (I ∪ F))) =
      q ^ CC (insert s(a j₁, a j₂) (I ∪ F)) := by
    rw [← hsh.count, pow_succ']
  by_cases hEv : X (insert s(a j₁, a j₂) (I ∪ F))
  · simp only [hX.mpr hEv, hEv, if_true, ← mul_assoc, hcc]
  · simp only [mt hX.mp hEv, hEv, if_false, zero_mul, mul_zero]

private lemma collapse_disj22 (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (u v : V) (a : Quad V)
    (huv : u ≠ v) (huE : ∀ x, s(u, x) ∉ E) (hvE : ∀ x, s(v, x) ∉ E)
    (hu : ∀ j, a j ≠ u) (hv : ∀ j, a j ≠ v)
    (X : Event V) (hx : Watches a X) (f : Law → ℝ)
    (hf : ∀ I r, f ((readLaw E z q I (a 0) (a 1) (a 2) (a 3)).scale r) = r * μ E z q I X)
    (i₁ i₂ j₁ j₂ : Fin 4) :
    q ^ 4 * μ E z q (insert s(u, a i₂) (insert s(u, a i₁) ∅) ∪
        insert s(v, a j₂) (insert s(v, a j₁) ∅)) X =
      f (profile q (masses E z q a) [(i₁, i₂), (j₁, j₂)] 0 1 2 3) := by
  have heq1 : insert s(u, a i₂) (insert s(u, a i₁) (∅ : Ed V)) ∪ insert s(v, a j₂) (insert s(v, a j₁) (∅ : Ed V)) =
      insert s(v, a j₂) (insert s(v, a j₁) (insert s(u, a i₂) (insert s(u, a i₁) (∅ : Ed V)))) := by
    ext s; simp only [mem_union, mem_insert, notMem_empty, or_false]; tauto
  have hvI : ∀ x, s(v, x) ∉ insert s(u, a i₂) (insert s(u, a i₁) (∅ : Ed V)) := by
    intro x hmem
    simp only [mem_insert, notMem_empty, or_false] at hmem
    rcases hmem with h | h <;>
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact huv.symm h1
      · exact hv _ h2.symm
  have huI : ∀ x, s(u, x) ∉ insert s(a j₁, a j₂) (∅ : Ed V) := by
    intro x hmem
    simp only [mem_insert, notMem_empty, or_false] at hmem
    rcases Sym2.eq_iff.mp hmem with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hu _ h1.symm
    · exact hu _ h1.symm
  have heq2 : insert s(a j₁, a j₂) (insert s(u, a i₂) (insert s(u, a i₁) (∅ : Ed V))) =
      insert s(u, a i₂) (insert s(u, a i₁) (insert s(a j₁, a j₂) (∅ : Ed V))) := by
    ext s; simp only [mem_insert, notMem_empty, or_false]; tauto
  have hpins : insert s(a i₁, a i₂) (insert s(a j₁, a j₂) ∅) = pins a [(i₁, i₂), (j₁, j₂)] := rfl
  rw [heq1, show q ^ 4 * μ E z q (insert s(v, a j₂) (insert s(v, a j₁) (insert s(u, a i₂) (insert s(u, a i₁) (∅ : Ed V))))) X =
      q ^ 2 * (q * (q * μ E z q (insert s(v, a j₂) (insert s(v, a j₁) (insert s(u, a i₂) (insert s(u, a i₁) (∅ : Ed V))))) X)) by ring,
    collapse_pair_v E z q v a hv _ hvI hvE X hx j₁ j₂, heq2,
    collapse_pair_v E z q u a hu _ huI huE X hx i₁ i₂, hpins]
  rw [← profile_law, hf]
  simp only [List.length_cons, List.length_nil]

lemma collapse_dumbbell0 (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (u v : V) (a : Quad V)
    (huv : u ≠ v) (huE : ∀ x, s(u, x) ∉ E) (hvE : ∀ x, s(v, x) ∉ E)
    (hu : ∀ j, a j ≠ u) (hv : ∀ j, a j ≠ v)
    (X : Event V) (hx : Watches a X) (f : Law → ℝ)
    (hf : ∀ I r, f ((readLaw E z q I (a 0) (a 1) (a 2) (a 3)).scale r) = r * μ E z q I X)
    (hf_scale : ∀ (L : Law) (r : ℝ), f (L.scale r) = r * f L)
    (m : ℕ) :
    q ^ (popcount4 (m &&& 15) + popcount4 ((m >>> 4) &&& 15)) *
      μ E z q (armsMask u v a m) X =
    f (opLaw0 m q (masses E z q a)) := by
  let mu := m &&& 15
  let mv := (m >>> 4) &&& 15
  have hmu : mu < 16 := Nat.and_lt_two_pow m (by decide : 15 < 2 ^ 4)
  have hmv : mv < 16 := Nat.and_lt_two_pow _ (by decide : 15 < 2 ^ 4)
  have hor : mu ||| mv < 16 := by
    have h : ∀ x ∈ List.range 16, ∀ y ∈ List.range 16, (x ||| y) < 16 := by decide +kernel
    exact h _ (List.mem_range.mpr hmu) _ (List.mem_range.mpr hmv)
  unfold opLaw0; dsimp only
  change q ^ (popcount4 mu + popcount4 mv) * μ E z q (armsMask u v a m) X = _
  by_cases hi : popcount4 (mu &&& mv) > 0
  · rw [if_pos hi]
    -- There exists i : Fin 4 in both mu and mv, so u - a i - v is already connected!
    have hex : ∃ i : Fin 4, ((mu >>> i.val) &&& 1 = 1) ∧ ((mv >>> i.val) &&& 1 = 1) := by
      have h : ∀ x ∈ List.range 16, ∀ y ∈ List.range 16, popcount4 (x &&& y) > 0 →
          ∃ i : Fin 4, ((x >>> i.val) &&& 1 = 1) ∧ ((y >>> i.val) &&& 1 = 1) := by decide +kernel
      exact h mu (List.mem_range.mpr hmu) mv (List.mem_range.mpr hmv) hi
    obtain ⟨i₀, hi_u, hi_v⟩ := hex
    have hconn : ∀ F ⊆ E, CE u v (armsMask u v a m ∪ F) := by
      intro F _
      have hu_mem : s(u, a i₀) ∈ armsMask u v a m ∪ F := by
        rw [armsMask_eq_union]
        exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi_u⟩, rfl⟩))
      have hv_mem : s(v, a i₀) ∈ armsMask u v a m ∪ F := by
        rw [armsMask_eq_union]
        exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi_v⟩, rfl⟩))
      exact (mem_conn hu_mem).trans (mem_conn hv_mem).symm
    rw [← μ_insert_existing_conn E z q a (armsMask u v a m) u v X hx hconn]
    have hpow : popcount4 mu + popcount4 mv = (popcount4 (mu &&& mv) - 1) + 1 + popcount4 (mu ||| mv) := by
      have := popcount4_add mu mv hmu hmv; omega
    calc q ^ (popcount4 mu + popcount4 mv) * μ E z q (insert s(u, v) (armsMask u v a m)) X
        = q ^ (popcount4 (mu &&& mv) - 1) * (q ^ popcount4 (mu ||| mv) *
            (q * μ E z q (insert s(u, v) (armsMask u v a m)) X)) := by
          rw [hpow, pow_add, pow_add, pow_one]; ring
      _ = q ^ (popcount4 (mu &&& mv) - 1) * (q ^ popcount4 (mu ||| mv) *
            μ E z q (arms4 u a (mu ||| mv)) X) := by
          rw [collapse_v_into_u E z q u v a huv hvE hu hv X hx m]
      _ = q ^ (popcount4 (mu &&& mv) - 1) * f (book q (masses E z q a) (mu ||| mv)) := by
          rw [arms4_collapse E z q u a huE hu X hx f hf _ hor]
      _ = f ((book q (masses E z q a) (mu ||| mv)).scale (q ^ (popcount4 (mu &&& mv) - 1))) := by
          rw [hf_scale]
  · rw [if_neg hi]
    have h_arm_v : ∀ (k : ℕ), k < 16 → ∀ x, s(v, x) ∉ arms4 u a k := by
      intro k _ x hmem
      simp only [arms4, mem_image, mem_filter, mem_univ, true_and] at hmem
      obtain ⟨i, _, heq⟩ := hmem
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact huv h1
      · exact hv i h2
    have h_arm_u : ∀ (k : ℕ), k < 16 → ∀ x, s(u, x) ∉ arms4 v a k := by
      intro k _ x hmem
      simp only [arms4, mem_image, mem_filter, mem_univ, true_and] at hmem
      obtain ⟨i, _, heq⟩ := hmem
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact huv.symm h1
      · exact hu i h2
    by_cases hmu1 : popcount4 mu ≤ 1
    · rw [if_pos hmu1, armsMask_eq_union]
      change q ^ (popcount4 mu + popcount4 mv) * μ E z q (arms4 u a mu ∪ arms4 v a mv) X =
        f (book q (masses E z q a) mv)
      have hcases : mu = 0 ∨ mu = 1 ∨ mu = 2 ∨ mu = 4 ∨ mu = 8 := by
        interval_cases mu <;> simp [popcount4] at hmu1 ⊢
      rcases hcases with h0 | h1 | h2 | h4 | h8
      · rw [h0, (arms4_eq_addArms u a).1, empty_union]
        simpa [popcount4] using arms4_collapse E z q v a hvE hv X hx f hf mv hmv
      · rw [h1, (arms4_eq_addArms u a).2.1]
        rw [show popcount4 1 = 1 by decide]
        simp only [addArms, insert_union, empty_union]
        rw [show q ^ (1 + popcount4 mv) * μ E z q _ X = q ^ popcount4 mv * (q * μ E z q _ X) by rw [pow_add, pow_one]; ring,
          collapse_pendant_v E z q u a hu _ (h_arm_u mv hmv) huE X hx 0]
        exact arms4_collapse E z q v a hvE hv X hx f hf mv hmv
      · rw [h2, (arms4_eq_addArms u a).2.2.1]
        rw [show popcount4 2 = 1 by decide]
        simp only [addArms, insert_union, empty_union]
        rw [show q ^ (1 + popcount4 mv) * μ E z q _ X = q ^ popcount4 mv * (q * μ E z q _ X) by rw [pow_add, pow_one]; ring,
          collapse_pendant_v E z q u a hu _ (h_arm_u mv hmv) huE X hx 1]
        exact arms4_collapse E z q v a hvE hv X hx f hf mv hmv
      · rw [h4, (arms4_eq_addArms u a).2.2.2.2.1]
        rw [show popcount4 4 = 1 by decide]
        simp only [addArms, insert_union, empty_union]
        rw [show q ^ (1 + popcount4 mv) * μ E z q _ X = q ^ popcount4 mv * (q * μ E z q _ X) by rw [pow_add, pow_one]; ring,
          collapse_pendant_v E z q u a hu _ (h_arm_u mv hmv) huE X hx 2]
        exact arms4_collapse E z q v a hvE hv X hx f hf mv hmv
      · rw [h8, (arms4_eq_addArms u a).2.2.2.2.2.2.2.2.1]
        rw [show popcount4 8 = 1 by decide]
        simp only [addArms, insert_union, empty_union]
        rw [show q ^ (1 + popcount4 mv) * μ E z q _ X = q ^ popcount4 mv * (q * μ E z q _ X) by rw [pow_add, pow_one]; ring,
          collapse_pendant_v E z q u a hu _ (h_arm_u mv hmv) huE X hx 3]
        exact arms4_collapse E z q v a hvE hv X hx f hf mv hmv
    · rw [if_neg hmu1]
      by_cases hmv1 : popcount4 mv ≤ 1
      · rw [if_pos hmv1, armsMask_eq_union, union_comm]
        change q ^ (popcount4 mu + popcount4 mv) * μ E z q (arms4 v a mv ∪ arms4 u a mu) X =
          f (book q (masses E z q a) mu)
        have hcases : mv = 0 ∨ mv = 1 ∨ mv = 2 ∨ mv = 4 ∨ mv = 8 := by
          interval_cases mv <;> simp [popcount4] at hmv1 ⊢
        rcases hcases with h0 | h1 | h2 | h4 | h8
        · rw [h0, (arms4_eq_addArms v a).1, empty_union]
          simpa [popcount4] using arms4_collapse E z q u a huE hu X hx f hf mu hmu
        · rw [h1, (arms4_eq_addArms v a).2.1]
          rw [show popcount4 1 = 1 by decide]
          simp only [addArms, insert_union, empty_union]
          rw [show q ^ (popcount4 mu + 1) * μ E z q _ X = q ^ popcount4 mu * (q * μ E z q _ X) by rw [pow_add, pow_one]; ring,
            collapse_pendant_v E z q v a hv _ (h_arm_v mu hmu) hvE X hx 0]
          exact arms4_collapse E z q u a huE hu X hx f hf mu hmu
        · rw [h2, (arms4_eq_addArms v a).2.2.1]
          rw [show popcount4 2 = 1 by decide]
          simp only [addArms, insert_union, empty_union]
          rw [show q ^ (popcount4 mu + 1) * μ E z q _ X = q ^ popcount4 mu * (q * μ E z q _ X) by rw [pow_add, pow_one]; ring,
            collapse_pendant_v E z q v a hv _ (h_arm_v mu hmu) hvE X hx 1]
          exact arms4_collapse E z q u a huE hu X hx f hf mu hmu
        · rw [h4, (arms4_eq_addArms v a).2.2.2.2.1]
          rw [show popcount4 4 = 1 by decide]
          simp only [addArms, insert_union, empty_union]
          rw [show q ^ (popcount4 mu + 1) * μ E z q _ X = q ^ popcount4 mu * (q * μ E z q _ X) by rw [pow_add, pow_one]; ring,
            collapse_pendant_v E z q v a hv _ (h_arm_v mu hmu) hvE X hx 2]
          exact arms4_collapse E z q u a huE hu X hx f hf mu hmu
        · rw [h8, (arms4_eq_addArms v a).2.2.2.2.2.2.2.2.1]
          rw [show popcount4 8 = 1 by decide]
          simp only [addArms, insert_union, empty_union]
          rw [show q ^ (popcount4 mu + 1) * μ E z q _ X = q ^ popcount4 mu * (q * μ E z q _ X) by rw [pow_add, pow_one]; ring,
            collapse_pendant_v E z q v a hv _ (h_arm_v mu hmu) hvE X hx 3]
          exact arms4_collapse E z q u a huE hu X hx f hf mu hmu
      · rw [if_neg hmv1]
        have hdis : (mu = 3 ∧ mv = 12) ∨ (mu = 12 ∧ mv = 3) ∨
            (mu = 5 ∧ mv = 10) ∨ (mu = 10 ∧ mv = 5) ∨
            (mu = 6 ∧ mv = 9) ∨ (mu = 9 ∧ mv = 6) := by
          have hbool : ((List.range 16).all fun x => (List.range 16).all fun y =>
              !(popcount4 (x &&& y) == 0 && 2 ≤ popcount4 x && 2 ≤ popcount4 y) ||
              ((x == 3 && y == 12) || (x == 12 && y == 3) || (x == 5 && y == 10) ||
               (x == 10 && y == 5) || (x == 6 && y == 9) || (x == 9 && y == 6))) = true := by decide +kernel
          have h1 := List.all_eq_true.mp (List.all_eq_true.mp hbool mu (List.mem_range.mpr hmu)) mv (List.mem_range.mpr hmv)
          have ha : popcount4 (mu &&& mv) = 0 := by omega
          have hb : 2 ≤ popcount4 mu := by omega
          have hc' : 2 ≤ popcount4 mv := by omega
          simp only [ha, beq_self_eq_true, decide_eq_true hb, decide_eq_true hc', Bool.and_self,
            Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
          tauto
        have hsu := arms4_eq_addArms u a
        have hsv := arms4_eq_addArms v a
        rcases hdis with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [if_pos (Or.inl ⟨h1, h2⟩), armsMask_eq_union]
          change q ^ (popcount4 mu + popcount4 mv) * μ E z q (arms4 u a mu ∪ arms4 v a mv) X = _
          rw [h1, h2, hsu.2.2.2.1, hsv.2.2.2.2.2.2.2.2.2.2.2.2.1]
          simpa [popcount4, addArms, row_w03_12] using
            collapse_disj22 E z q u v a huv huE hvE hu hv X hx f hf 0 1 2 3
        · rw [if_pos (Or.inr ⟨h1, h2⟩), armsMask_eq_union]
          change q ^ (popcount4 mu + popcount4 mv) * μ E z q (arms4 u a mu ∪ arms4 v a mv) X = _
          rw [h1, h2, hsu.2.2.2.2.2.2.2.2.2.2.2.2.1, hsv.2.2.2.1, union_comm]
          simpa [popcount4, addArms, row_w03_12] using
            collapse_disj22 E z q v u a huv.symm hvE huE hv hu X hx f hf 0 1 2 3
        · rw [if_neg (by omega), if_pos (Or.inl ⟨h1, h2⟩), armsMask_eq_union]
          change q ^ (popcount4 mu + popcount4 mv) * μ E z q (arms4 u a mu ∪ arms4 v a mv) X = _
          rw [h1, h2, hsu.2.2.2.2.2.1, hsv.2.2.2.2.2.2.2.2.2.2.1]
          simpa [popcount4, addArms, row_w05_10] using
            collapse_disj22 E z q u v a huv huE hvE hu hv X hx f hf 0 2 1 3
        · rw [if_neg (by omega), if_pos (Or.inr ⟨h1, h2⟩), armsMask_eq_union]
          change q ^ (popcount4 mu + popcount4 mv) * μ E z q (arms4 u a mu ∪ arms4 v a mv) X = _
          rw [h1, h2, hsu.2.2.2.2.2.2.2.2.2.2.1, hsv.2.2.2.2.2.1, union_comm]
          simpa [popcount4, addArms, row_w05_10] using
            collapse_disj22 E z q v u a huv.symm hvE huE hv hu X hx f hf 0 2 1 3
        · rw [if_neg (by omega), if_neg (by omega), armsMask_eq_union]
          change q ^ (popcount4 mu + popcount4 mv) * μ E z q (arms4 u a mu ∪ arms4 v a mv) X = _
          rw [h1, h2, hsu.2.2.2.2.2.2.1, hsv.2.2.2.2.2.2.2.2.2.1]
          simpa [popcount4, addArms, row_w06_09] using
            collapse_disj22 E z q u v a huv huE hvE hu hv X hx f hf 1 2 0 3
        · rw [if_neg (by omega), if_neg (by omega), armsMask_eq_union]
          change q ^ (popcount4 mu + popcount4 mv) * μ E z q (arms4 u a mu ∪ arms4 v a mv) X = _
          rw [h1, h2, hsu.2.2.2.2.2.2.2.2.2.1, hsv.2.2.2.2.2.2.1, union_comm]
          simpa [popcount4, addArms, row_w06_09] using
            collapse_disj22 E z q v u a huv.symm hvE huE hv hu X hx f hf 1 2 0 3

/-! ### Part 2: `dumbbell_extension` and `dumbbell_between` -/

omit [Finite V] in
lemma sum_prodMask_or (q : ℝ) (v8 : Fin 8 → ℝ) (m4 : Fin 16) :
    (∑ m ∈ univ.filter (fun m : Fin 256 => ((m.val &&& 15) ||| ((m.val >>> 4) &&& 15)) = m4.val),
      prodMask v8 m.val * q ^ popcount4 ((m.val &&& 15) &&& ((m.val >>> 4) &&& 15))) =
    ∏ i : Fin 4, if (m4.val >>> i.val) &&& 1 = 1
      then v8 ⟨i.val, by omega⟩ + v8 ⟨i.val + 4, by omega⟩ +
        q * v8 ⟨i.val, by omega⟩ * v8 ⟨i.val + 4, by omega⟩
      else 1 := by
  -- Both sides are polynomials over the 4 independent bit-positions i ∈ Fin 4:
  -- For each i, if bit i of m4 is 0, (mu_i, mv_i) = (0,0) (factor 1);
  -- if bit i of m4 is 1, (mu_i, mv_i) ∈ {(1,0), (0,1), (1,1)} (factors x_i, y_i, q*x_i*y_i).
  let g : Fin 4 → ℕ → ℕ → ℝ := fun i b1 b2 =>
    (if b1 = 1 then v8 ⟨i.val, by omega⟩ else 1) *
    (if b2 = 1 then v8 ⟨i.val + 4, by omega⟩ else 1) *
    q ^ (if b1 = 1 ∧ b2 = 1 then 1 else 0)
  have hbit_all : ((List.range 256).all fun m => (List.range 4).all fun k =>
      ((((m &&& 15) &&& ((m >>> 4) &&& 15)) >>> k) &&& 1) ==
      (if ((m >>> k) &&& 1 == 1) && ((m >>> (k + 4)) &&& 1 == 1) then 1 else 0)) = true := by
    decide +kernel
  have hbit (m : Fin 256) (k : ℕ) (hk : k < 4) :
      ((((m.val &&& 15) &&& ((m.val >>> 4) &&& 15)) >>> k) &&& 1) =
        if (m.val >>> k) &&& 1 = 1 ∧ (m.val >>> (k + 4)) &&& 1 = 1 then 1 else 0 := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp hbit_all m.val (List.mem_range.mpr m.isLt))
      k (List.mem_range.mpr hk)
    simp only [beq_iff_eq] at h
    rw [h]
    by_cases h1 : (m.val >>> k) &&& 1 = 1 <;> by_cases h2 : (m.val >>> (k + 4)) &&& 1 = 1 <;>
      simp [h1, h2]
  have hterm (m : Fin 256) :
      prodMask v8 m.val * q ^ popcount4 ((m.val &&& 15) &&& ((m.val >>> 4) &&& 15)) =
        ∏ i : Fin 4, g i ((m.val >>> i.val) &&& 1) ((m.val >>> (i.val + 4)) &&& 1) := by
    unfold prodMask popcount4 g
    rw [Fin.prod_univ_eight, Fin.prod_univ_four]
    have h0 := hbit m 0 (by decide)
    have h1 := hbit m 1 (by decide)
    have h2 := hbit m 2 (by decide)
    have h3 := hbit m 3 (by decide)
    simp only [Nat.shiftRight_zero] at h0
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl,
      show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
      show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
      show (7 : Fin 8).val = 7 from rfl,
      show (⟨0, by omega⟩ : Fin 8) = 0 from rfl, show (⟨1, by omega⟩ : Fin 8) = 1 from rfl,
      show (⟨2, by omega⟩ : Fin 8) = 2 from rfl, show (⟨3, by omega⟩ : Fin 8) = 3 from rfl,
      show (⟨0 + 4, by omega⟩ : Fin 8) = 4 from rfl, show (⟨1 + 4, by omega⟩ : Fin 8) = 5 from rfl,
      show (⟨2 + 4, by omega⟩ : Fin 8) = 6 from rfl, show (⟨3 + 4, by omega⟩ : Fin 8) = 7 from rfl,
      show 0 + 4 = 4 from rfl, show 1 + 4 = 5 from rfl,
      show 2 + 4 = 6 from rfl, show 3 + 4 = 7 from rfl,
      Nat.shiftRight_zero, h0, h1, h2, h3, pow_add]
    ring
  simp_rw [hterm]
  let S (i : Fin 4) : Finset (Fin 2 × Fin 2) :=
    univ.filter fun p => (p.1.val ||| p.2.val) = ((m4.val >>> i.val) &&& 1)
  have hRHS : (∏ i : Fin 4, if (m4.val >>> i.val) &&& 1 = 1
      then v8 ⟨i.val, by omega⟩ + v8 ⟨i.val + 4, by omega⟩ +
        q * v8 ⟨i.val, by omega⟩ * v8 ⟨i.val + 4, by omega⟩
      else 1) = ∏ i : Fin 4, ∑ p ∈ S i, g i p.1.val p.2.val := by
    refine prod_congr rfl fun i _ => ?_
    rcases bit_zero_or_one m4.val i.val with h0 | h1
    · rw [if_neg (by omega)]
      have hS : S i = {(0, 0)} := by
        ext ⟨a, b⟩; simp only [S, mem_filter, mem_univ, true_and, mem_singleton, h0]
        fin_cases a <;> fin_cases b <;> decide
      rw [hS, sum_singleton]; simp [g]
    · rw [if_pos h1]
      have hS : S i = {(1, 0), (0, 1), (1, 1)} := by
        ext ⟨a, b⟩; simp only [S, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, h1]
        fin_cases a <;> fin_cases b <;> decide
      rw [hS]
      rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
      simp only [g]
      norm_num; ring
  rw [hRHS, Finset.prod_univ_sum]
  refine sum_bij (fun m _ => fun i : Fin 4 =>
      (⟨(m.val >>> i.val) &&& 1, by have := bit_zero_or_one m.val i.val; omega⟩,
       ⟨(m.val >>> (i.val + 4)) &&& 1, by have := bit_zero_or_one m.val (i.val + 4); omega⟩))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    rw [mem_filter] at hm
    simp only [Fintype.mem_piFinset, S, mem_filter, mem_univ, true_and]
    intro i
    have heq := hm.2
    rw [← heq, bit_or_val, bit_and15 _ _ i.isLt, bit_hi4 _ _ i.isLt]
  · intro m₁ _ m₂ _ heq
    apply Fin.ext; apply nat_eq_of_bits m₁.isLt m₂.isLt
    intro e he
    by_cases h4 : e < 4
    · exact congrArg (fun f => (f ⟨e, h4⟩).1.val) heq
    · have := congrArg (fun f => (f ⟨e - 4, by omega⟩).2.val) heq
      simpa only [show e - 4 + 4 = e by omega] using this
  · intro f hf
    simp only [Fintype.mem_piFinset, S, mem_filter, mem_univ, true_and] at hf
    let m0 : ℕ :=
      (f 0).1.val + 2 * (f 1).1.val + 4 * (f 2).1.val + 8 * (f 3).1.val +
      16 * (f 0).2.val + 32 * (f 1).2.val + 64 * (f 2).2.val + 128 * (f 3).2.val
    have hm0 : m0 < 256 := by
      have h01 := (f 0).1.isLt; have h02 := (f 0).2.isLt
      have h11 := (f 1).1.isLt; have h12 := (f 1).2.isLt
      have h21 := (f 2).1.isLt; have h22 := (f 2).2.isLt
      have h31 := (f 3).1.isLt; have h32 := (f 3).2.isLt
      omega
    have hbits : ∀ i : Fin 4,
        (m0 >>> i.val) &&& 1 = (f i).1.val ∧ (m0 >>> (i.val + 4)) &&& 1 = (f i).2.val := by
      intro i
      have h01 := (f 0).1.isLt; have h02 := (f 0).2.isLt
      have h11 := (f 1).1.isLt; have h12 := (f 1).2.isLt
      have h21 := (f 2).1.isLt; have h22 := (f 2).2.isLt
      have h31 := (f 3).1.isLt; have h32 := (f 3).2.isLt
      have hbit_dec : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ),
          a0 < 2 → a1 < 2 → a2 < 2 → a3 < 2 → a4 < 2 → a5 < 2 → a6 < 2 → a7 < 2 →
          let x := a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6 + 128 * a7
          ((x >>> 0) &&& 1 = a0 ∧ (x >>> 4) &&& 1 = a4) ∧
          ((x >>> 1) &&& 1 = a1 ∧ (x >>> 5) &&& 1 = a5) ∧
          ((x >>> 2) &&& 1 = a2 ∧ (x >>> 6) &&& 1 = a6) ∧
          ((x >>> 3) &&& 1 = a3 ∧ (x >>> 7) &&& 1 = a7) := by
        intro a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7
        interval_cases a0 <;> interval_cases a1 <;> interval_cases a2 <;> interval_cases a3 <;>
          interval_cases a4 <;> interval_cases a5 <;> interval_cases a6 <;> interval_cases a7 <;> decide
      have hd := hbit_dec _ _ _ _ _ _ _ _ h01 h11 h21 h31 h02 h12 h22 h32
      fin_cases i
      · exact hd.1
      · exact hd.2.1
      · exact hd.2.2.1
      · exact hd.2.2.2
    refine ⟨⟨m0, hm0⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · have hmu0 : m0 &&& 15 < 16 := Nat.and_lt_two_pow m0 (by decide : 15 < 2 ^ 4)
      have hmv0 : (m0 >>> 4) &&& 15 < 16 := Nat.and_lt_two_pow _ (by decide : 15 < 2 ^ 4)
      have hlt1 : (m0 &&& 15) ||| ((m0 >>> 4) &&& 15) < 16 := by
        have h : ∀ x ∈ List.range 16, ∀ y ∈ List.range 16, (x ||| y) < 16 := by decide +kernel
        exact h _ (List.mem_range.mpr hmu0) _ (List.mem_range.mpr hmv0)
      have hlt2 : m4.val < 16 := m4.isLt
      apply nat_eq_of_bits (by dsimp only; omega) (by omega)
      intro e he
      by_cases h4 : e < 4
      · have hfi := hf ⟨e, h4⟩
        have hbi := hbits ⟨e, h4⟩
        rw [bit_or_val, bit_and15 _ e h4, bit_hi4 _ e h4, hbi.1, hbi.2]; exact hfi
      · rw [bit_lt16_hi _ e hlt1 (by omega), bit_lt16_hi _ e hlt2 (by omega)]
    · funext i; exact Prod.ext (Fin.ext (hbits i).1) (Fin.ext (hbits i).2)



theorem dumbbell_extension (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (u v : V) (a : Quad V)
    (huv : u ≠ v) (huE : ∀ x, s(u, x) ∉ E) (hvE : ∀ x, s(v, x) ∉ E)
    (hu : ∀ j, a j ≠ u) (hv : ∀ j, a j ≠ v) (ha : Function.Injective a)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ dumbbellEdges E u v a, 0 ≤ z e)
    (h : 0 ≤ (baseLaw E z q a).cov) :
    0 ≤ (baseLaw (dumbbellEdges E u v a) z q a).cov := by
  have hEsub : E ⊆ dumbbellEdges E u v a := fun e he =>
    mem_insert_of_mem (by rw [twoStarEdges_eq_union]; exact mem_union_left _ he)
  have h2sub : twoStarEdges E u v a ⊆ dumbbellEdges E u v a := subset_insert _ _
  have hE_nn : ∀ e ∈ E, 0 ≤ z e := fun e he => hz e (hEsub he)
  have h2_nn : ∀ e ∈ twoStarEdges E u v a, 0 ≤ z e := fun e he => hz e (h2sub he)
  have hEL : Eligible q (masses E z q a) := eligible_graph E z q a ha hq hq' hE_nn h
  -- Step 1: L₀ = baseLaw (twoStarEdges E u v a) z q a has 0 ≤ L₀.cov by two star_extensions
  have hv_star : ∀ x, s(v, x) ∉ starEdges E u a := by
    intro x hmem
    simp only [starEdges, mem_insert] at hmem
    rcases hmem with h0 | h1 | h2 | h3 | hE
    · rcases Sym2.eq_iff.mp h0 with ⟨h', _⟩ | ⟨h', _⟩
      · exact huv.symm h'
      · exact hv 0 h'.symm
    · rcases Sym2.eq_iff.mp h1 with ⟨h', _⟩ | ⟨h', _⟩
      · exact huv.symm h'
      · exact hv 1 h'.symm
    · rcases Sym2.eq_iff.mp h2 with ⟨h', _⟩ | ⟨h', _⟩
      · exact huv.symm h'
      · exact hv 2 h'.symm
    · rcases Sym2.eq_iff.mp h3 with ⟨h', _⟩ | ⟨h', _⟩
      · exact huv.symm h'
      · exact hv 3 h'.symm
    · exact hvE x hE
  have h1star_sub : starEdges E u a ⊆ twoStarEdges E u v a := fun e he => by
    simp only [twoStarEdges, starEdges, mem_insert] at he ⊢; tauto
  have hL0_cov : 0 ≤ (baseLaw (twoStarEdges E u v a) z q a).cov := by
    have h1 := star_extension E z q u a huE hu ha hq hq' (fun e he => h2_nn e (h1star_sub he)) h
    exact star_extension (starEdges E u a) z q v a hv_star hv ha hq hq' h2_nn h1
  -- Step 2: Express L₀ and L₁' = (readLaw (twoStarEdges E u v a) z q {s(u,v)} ...).scale q as sumLaws
  let v8 : Fin 8 → ℝ := fun e => z (armEdge u v a e) / q
  have hv8_eq : ∀ e : Fin 8, z (armEdge u v a e) = q * v8 e := fun e =>
    (mul_div_cancel₀ _ hq.ne').symm
  have hv8_nn : ∀ e : Fin 8, 0 ≤ v8 e := fun e => by
    apply div_nonneg _ hq.le
    apply h2_nn
    rw [twoStarEdges_eq_union]
    exact mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, by fin_cases e <;> decide⟩, rfl⟩)
  let L0 := sumLaw (fun m => prodMask v8 m.val) (fun m => opLaw0 m.val q (masses E z q a))
  let L1 := sumLaw (fun m => prodMask v8 m.val) (fun m => opLaw1 m.val q (masses E z q a))
  have hL0_eq : ∀ (P : Prop → Prop → Prop) (f : Law → ℝ),
      (∀ I r, f ((readLaw E z q I (a 0) (a 1) (a 2) (a 3)).scale r) =
        r * μ E z q I (fun A => P (CE (a 0) (a 1) A) (CE (a 2) (a 3) A))) →
      (∀ L r, f (L.scale r) = r * f L) →
      (∀ g L, f (sumLaw g L) = ∑ m : Fin 256, g m * f (L m)) →
      μ (twoStarEdges E u v a) z q ∅ (fun A => P (CE (a 0) (a 1) A) (CE (a 2) (a 3) A)) = f L0 := by
    intro P f hf hf_sc hf_sum
    have hw : Watches a (fun A => P (CE (a 0) (a 1) A) (CE (a 2) (a 3) A)) :=
      fun _ _ he1 he2 => iff_of_eq (congrArg₂ P (propext he1) (propext he2))
    rw [twoStar_sum_expand E z q u v a huv huE hvE hu hv ha ∅ _, hf_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [empty_union, prod_armsMask z q u v a huv hu hv ha v8 hv8_eq m.val,
      mul_comm (q ^ _), mul_assoc, collapse_dumbbell0 E z q u v a huv huE hvE hu hv _ hw f hf hf_sc]
  have hL1_eq : ∀ (P : Prop → Prop → Prop) (f : Law → ℝ),
      (∀ I r, f ((readLaw E z q I (a 0) (a 1) (a 2) (a 3)).scale r) =
        r * μ E z q I (fun A => P (CE (a 0) (a 1) A) (CE (a 2) (a 3) A))) →
      (∀ L r, f (L.scale r) = r * f L) →
      (∀ g L, f (sumLaw g L) = ∑ m : Fin 256, g m * f (L m)) →
      q * μ (twoStarEdges E u v a) z q {s(u, v)} (fun A => P (CE (a 0) (a 1) A) (CE (a 2) (a 3) A)) = f L1 := by
    intro P f hf hf_sc hf_sum
    have hw : Watches a (fun A => P (CE (a 0) (a 1) A) (CE (a 2) (a 3) A)) :=
      fun _ _ he1 he2 => iff_of_eq (congrArg₂ P (propext he1) (propext he2))
    rw [twoStar_sum_expand E z q u v a huv huE hvE hu hv ha {s(u, v)} _, mul_sum, hf_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [singleton_union, prod_armsMask z q u v a huv hu hv ha v8 hv8_eq m.val,
      show q * (q ^ (popcount4 (m.val &&& 15) + popcount4 ((m.val >>> 4) &&& 15)) * prodMask v8 m.val *
          μ E z q (insert s(u, v) (armsMask u v a m.val)) _) =
        prodMask v8 m.val * (q * (q ^ (popcount4 (m.val &&& 15) + popcount4 ((m.val >>> 4) &&& 15)) *
          μ E z q (insert s(u, v) (armsMask u v a m.val)) _)) by ring,
      collapse_dumbbell1 E z q u v a huv huE hvE hu hv _ hw f hf hf_sc]
  -- Match baseLaw (twoStarEdges) with L0 on D,U,V,W:
  have hD0 := hL0_eq (fun x y => ¬x ∧ ¬y) Law.D (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hU0 := hL0_eq (fun x y => x ∧ ¬y) Law.U (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hV0 := hL0_eq (fun x y => ¬x ∧ y) Law.V (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hW0 := hL0_eq And Law.W (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hD1 := hL1_eq (fun x y => ¬x ∧ ¬y) Law.D (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hU1 := hL1_eq (fun x y => x ∧ ¬y) Law.U (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hV1 := hL1_eq (fun x y => ¬x ∧ y) Law.V (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hW1 := hL1_eq And Law.W (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hL0_cov' : 0 ≤ L0.cov := by
    have : L0.cov = (baseLaw (twoStarEdges E u v a) z q a).cov := by
      unfold Law.cov; rw [← hD0, ← hU0, ← hV0, ← hW0]; rfl
    rw [this]; exact hL0_cov
  -- Step 3: Show 0 ≤ L1.cov by matching L1 with `baseLaw (starEdges E u a) z_eff q a`!
  let yEff : Quad ℝ := fun i =>
    v8 ⟨i.val, by omega⟩ + v8 ⟨i.val + 4, by omega⟩ +
      q * v8 ⟨i.val, by omega⟩ * v8 ⟨i.val + 4, by omega⟩
  have hyEff_nn : ∀ i : Fin 4, 0 ≤ yEff i := fun i => by
    unfold yEff; have := hv8_nn ⟨i.val, by omega⟩; have := hv8_nn ⟨i.val + 4, by omega⟩; positivity
  let zEff : Sym2 V → ℝ := fun e =>
    if e = s(u, a 0) then q * yEff 0
    else if e = s(u, a 1) then q * yEff 1
    else if e = s(u, a 2) then q * yEff 2
    else if e = s(u, a 3) then q * yEff 3
    else z e
  have hzEff_arm : ∀ i : Fin 4, zEff s(u, a i) = q * yEff i := fun i => by
    have heq (j k : Fin 4) : s(u, a j) = s(u, a k) ↔ j = k := by simp [ha.eq_iff, hu]
    fin_cases i <;> simp [zEff, heq]
  have hzEff_E : ∀ e ∈ E, zEff e = z e := fun e he => by
    have hne (i : Fin 4) : e ≠ s(u, a i) := fun h => huE (a i) (h ▸ he)
    simp [zEff, hne 0, hne 1, hne 2, hne 3]
  have hL1_star (f : Law → ℝ) (hf_sum : ∀ g L, f (sumLaw g L) = ∑ m : Fin 256, g m * f (L m))
      (hf_sc : ∀ L r, f (L.scale r) = r * f L) :
      f L1 = sumAt (book q (masses E z q a)) yEff f := by
    rw [hf_sum]
    let orMask : Fin 256 → Fin 16 := fun m =>
      ⟨(m.val &&& 15) ||| ((m.val >>> 4) &&& 15), by
        have hlt16 : ((List.range 16).all fun x => (List.range 16).all fun y => (x ||| y) < 16) = true := by
          decide +kernel
        have hx : m.val &&& 15 < 16 := Nat.and_lt_two_pow m.val (by decide : 15 < 2 ^ 4)
        have hy : (m.val >>> 4) &&& 15 < 16 := Nat.and_lt_two_pow _ (by decide : 15 < 2 ^ 4)
        have h := List.all_eq_true.mp (List.all_eq_true.mp hlt16 _ (List.mem_range.mpr hx)) _ (List.mem_range.mpr hy)
        exact of_decide_eq_true h⟩
    rw [← sum_fiberwise_of_maps_to (g := orMask) (t := univ) (fun _ _ => mem_univ _)]
    have hfib (m4 : Fin 16) :
        (∑ m ∈ univ.filter (fun m : Fin 256 => orMask m = m4),
          prodMask v8 m.val * f (opLaw1 m.val q (masses E z q a))) =
        (∏ i : Fin 4, if (m4.val >>> i.val) &&& 1 = 1 then yEff i else 1) *
          f (book q (masses E z q a) m4.val) := by
      have hfil : univ.filter (fun m : Fin 256 => orMask m = m4) =
          univ.filter (fun m : Fin 256 => ((m.val &&& 15) ||| ((m.val >>> 4) &&& 15)) = m4.val) := by
        ext m; simp [orMask, Fin.ext_iff]
      rw [hfil, ← sum_prodMask_or q v8 m4, sum_mul]
      refine sum_congr rfl fun m hm => ?_
      have hm' := (mem_filter.mp hm).2
      unfold opLaw1; rw [hf_sc, hm']; ring
    simp_rw [hfib]
    have hsum16 : ∀ F : Fin 16 → ℝ, (∑ m4 : Fin 16, F m4) =
        F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 +
        F 8 + F 9 + F 10 + F 11 + F 12 + F 13 + F 14 + F 15 := fun F => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      change F 0 + (F 1 + (F 2 + (F 3 + (F 4 + (F 5 + (F 6 + (F 7 +
        (F 8 + (F 9 + (F 10 + (F 11 + (F 12 + (F 13 + (F 14 + F 15)))))))))))))) = _
      ring
    rw [hsum16]
    have hterm16 (k : Fin 16) (b0 b1 b2 b3 : Bool)
        (h0 : decide ((k.val >>> 0) &&& 1 = 1) = b0)
        (h1 : decide ((k.val >>> 1) &&& 1 = 1) = b1)
        (h2 : decide ((k.val >>> 2) &&& 1 = 1) = b2)
        (h3 : decide ((k.val >>> 3) &&& 1 = 1) = b3) :
        (∏ i : Fin 4, if (k.val >>> i.val) &&& 1 = 1 then yEff i else 1) =
          (cond b0 (yEff 0) 1) * (cond b1 (yEff 1) 1) *
          (cond b2 (yEff 2) 1) * (cond b3 (yEff 3) 1) := by
      rw [Fin.prod_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
      rw [← h0, ← h1, ← h2, ← h3]
      have hcond (p : Prop) [Decidable p] (x : ℝ) : (if p then x else 1) = cond (decide p) x 1 := by
        by_cases hp : p <;> simp [hp]
      rw [hcond, hcond, hcond, hcond]
    rw [hterm16 0 false false false false rfl rfl rfl rfl,
        hterm16 1 true false false false rfl rfl rfl rfl,
        hterm16 2 false true false false rfl rfl rfl rfl,
        hterm16 3 true true false false rfl rfl rfl rfl,
        hterm16 4 false false true false rfl rfl rfl rfl,
        hterm16 5 true false true false rfl rfl rfl rfl,
        hterm16 6 false true true false rfl rfl rfl rfl,
        hterm16 7 true true true false rfl rfl rfl rfl,
        hterm16 8 false false false true rfl rfl rfl rfl,
        hterm16 9 true false false true rfl rfl rfl rfl,
        hterm16 10 false true false true rfl rfl rfl rfl,
        hterm16 11 true true false true rfl rfl rfl rfl,
        hterm16 12 false false true true rfl rfl rfl rfl,
        hterm16 13 true false true true rfl rfl rfl rfl,
        hterm16 14 false true true true rfl rfl rfl rfl,
        hterm16 15 true true true true rfl rfl rfl rfl]
    unfold sumAt
    simp only [cond, one_mul, mul_one, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 16).val = 3 from rfl, show (4 : Fin 16).val = 4 from rfl,
      show (5 : Fin 16).val = 5 from rfl, show (6 : Fin 16).val = 6 from rfl,
      show (7 : Fin 16).val = 7 from rfl, show (8 : Fin 16).val = 8 from rfl,
      show (9 : Fin 16).val = 9 from rfl, show (10 : Fin 16).val = 10 from rfl,
      show (11 : Fin 16).val = 11 from rfl, show (12 : Fin 16).val = 12 from rfl,
      show (13 : Fin 16).val = 13 from rfl, show (14 : Fin 16).val = 14 from rfl,
      show (15 : Fin 16).val = 15 from rfl]
    have hb1 : book q (masses E z q a) 1 = book q (masses E z q a) 0 := rfl
    have hb2 : book q (masses E z q a) 2 = book q (masses E z q a) 0 := rfl
    have hb4 : book q (masses E z q a) 4 = book q (masses E z q a) 0 := rfl
    have hb8 : book q (masses E z q a) 8 = book q (masses E z q a) 0 := rfl
    rw [hb1, hb2, hb4, hb8]
  have hL1_cov : 0 ≤ L1.cov := by
    have hst : 0 ≤ (baseLaw (starEdges E u a) zEff q a).cov := by
      apply star_extension E zEff q u a huE hu ha hq hq'
      · intro e he
        simp only [starEdges, mem_insert] at he
        rcases he with rfl | rfl | rfl | rfl | hE
        · rw [hzEff_arm 0]; exact mul_nonneg hq.le (hyEff_nn 0)
        · rw [hzEff_arm 1]; exact mul_nonneg hq.le (hyEff_nn 1)
        · rw [hzEff_arm 2]; exact mul_nonneg hq.le (hyEff_nn 2)
        · rw [hzEff_arm 3]; exact mul_nonneg hq.le (hyEff_nn 3)
        · rw [hzEff_E e hE]; exact hE_nn e hE
      · rwa [change_weights E zEff z q a hzEff_E]
    have hmasses : masses E zEff q a = masses E z q a := by
      funext k; unfold masses
      refine sum_congr rfl fun A hA => ?_
      split_ifs
      · unfold OMA.S_random_cluster_connectivity_positive_correlation.weight; rw [prod_congr rfl fun e he => hzEff_E e (mem_powerset.mp hA he)]
      · rfl
    rw [star_identity E zEff q u a huE hu ha yEff hzEff_arm, hmasses] at hst
    unfold numerator at hst
    unfold Law.cov
    rw [hL1_star Law.D (fun _ _ => rfl) (fun _ _ => rfl),
        hL1_star Law.U (fun _ _ => rfl) (fun _ _ => rfl),
        hL1_star Law.V (fun _ _ => rfl) (fun _ _ => rfl),
        hL1_star Law.W (fun _ _ => rfl) (fun _ _ => rfl)]
    exact hst
  -- Step 4: Condition dumbbellEdges on s(u, v) and apply cov_add_scale + dumbbell_crossing_nonneg!
  have huv_not_in : s(u, v) ∉ twoStarEdges E u v a := by
    rw [twoStarEdges_eq_union, mem_union]; push Not
    refine ⟨huE v, ?_⟩
    simp only [armsMask, mem_image, mem_filter, mem_univ, true_and]
    rintro ⟨e, _, heq⟩
    unfold armEdge at heq; split_ifs at heq
    · rcases Sym2.eq_iff.mp heq with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hv _ h'
      · exact huv h'
    · rcases Sym2.eq_iff.mp heq with ⟨h', _⟩ | ⟨_, h'⟩
      · exact huv h'.symm
      · exact hu _ h'
  let c := z s(u, v) / q
  have hc_nn : 0 ≤ c := div_nonneg (hz _ (mem_insert_self _ _)) hq.le
  have hbase_eq (X : Event V) :
      μ (dumbbellEdges E u v a) z q ∅ X =
        μ (twoStarEdges E u v a) z q ∅ X + c * (q * μ (twoStarEdges E u v a) z q {s(u, v)} X) := by
    unfold dumbbellEdges
    rw [mass_insert (twoStarEdges E u v a) z q ∅ X huv_not_in]
    simp only [c, ← mul_assoc, div_mul_cancel₀ _ hq.ne', insert_empty_eq]
  have hcov_eq : (baseLaw (dumbbellEdges E u v a) z q a).cov =
      L0.cov + c * phi L0 L1 + c ^ 2 * L1.cov := by
    have hD : (baseLaw (dumbbellEdges E u v a) z q a).D = L0.D + c * L1.D := by
      unfold baseLaw readLaw; dsimp only; rw [hbase_eq, hD0, hD1]
    have hU : (baseLaw (dumbbellEdges E u v a) z q a).U = L0.U + c * L1.U := by
      unfold baseLaw readLaw; dsimp only; rw [hbase_eq, hU0, hU1]
    have hV : (baseLaw (dumbbellEdges E u v a) z q a).V = L0.V + c * L1.V := by
      unfold baseLaw readLaw; dsimp only; rw [hbase_eq, hV0, hV1]
    have hW : (baseLaw (dumbbellEdges E u v a) z q a).W = L0.W + c * L1.W := by
      unfold baseLaw readLaw; dsimp only; rw [hbase_eq, hW0, hW1]
    have h1 : (baseLaw (dumbbellEdges E u v a) z q a).cov =
        (⟨L0.D + c * L1.D, L0.U + c * L1.U, L0.V + c * L1.V, L0.W + c * L1.W, 0⟩ : Law).cov := by
      unfold Law.cov; rw [hD, hU, hV, hW]
    rw [h1, cov_add_scale]
  rw [hcov_eq]
  have hcross : 0 ≤ phi L0 L1 := dumbbell_crossing_nonneg hEL v8 hv8_nn
  exact add_nonneg (add_nonneg hL0_cov' (mul_nonneg hc_nn hcross)) (mul_nonneg (sq_nonneg c) hL1_cov)

theorem dumbbell_between {E K : Ed V} (z : Sym2 V → ℝ) (q : ℝ) (u v : V) (a : Quad V)
    (huv : u ≠ v) (huE : ∀ x, s(u, x) ∉ E) (hvE : ∀ x, s(v, x) ∉ E)
    (hu : ∀ j, a j ≠ u) (hv : ∀ j, a j ≠ v) (ha : Function.Injective a)
    (he : E ⊆ K) (hk : K ⊆ dumbbellEdges E u v a)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ K, 0 ≤ z e)
    (h : 0 ≤ (baseLaw E z q a).cov) : 0 ≤ (baseLaw K z q a).cov := by
  let z' := fun e => if e ∈ K then z e else 0
  rw [← hide_edges K _ z q a hk]
  apply dumbbell_extension E z' q u v a huv huE hvE hu hv ha hq hq'
  · intro e _; unfold z'; split <;> [exact hz _ ‹_›; exact le_rfl]
  · rwa [change_weights E z' z q a (fun e hi => if_pos (he hi))]

end DumbbellGraph

/-! ### Part 3: Unconditional proof for all graphs on ≤ 6 vertices & Ultra-Dumbbell Core -/

section SixVertexAndCore
variable {V : Type*} [Fintype V]

private lemma cov_empty_nonneg (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) (ha : Function.Injective a) :
    0 ≤ (baseLaw (∅ : Ed V) z q a).cov := by
  have hun : ¬ CE (a 0) (a 1) (∅ : Ed V) := by
    intro h
    have heq := walk_const (fun t => a 0 = t) (fun _ _ he => absurd he (notMem_empty _)) h
    exact ha.ne (by decide : (0 : Fin 4) ≠ 1) (heq.mp rfl)
  rw [cov_zero_of_unreach_01 ∅ z q a hun]

private lemma cov_marks_only_nonneg (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1)
    (hl : ∀ x, s(x, x) ∉ E) (hz : ∀ e ∈ E, 0 ≤ z e)
    (hM : ∀ x y, s(x, y) ∈ E → (∃ i, a i = x) ∧ (∃ j, a j = y)) :
    0 ≤ (baseLaw E z q a).cov := by
  induction E using Finset.strongInductionOn with
  | _ K ih =>
    by_cases hE : K = ∅
    · subst hE; exact cov_empty_nonneg z q a ha
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := hM x y he
        have hij : i ≠ j := fun h => hl (a i) (h ▸ he)
        let K' := K.erase s(a i, a j)
        have hKeq : insert s(a i, a j) K' = K := insert_erase he
        have hsub : K' ⊂ K := erase_ssubset he
        have hbase : 0 ≤ (baseLaw K' z q a).cov :=
          ih K' hsub (fun v hv => hl v (erase_subset _ _ hv))
            (fun e' he' => hz e' (erase_subset _ _ he'))
            (fun u w huw => hM u w (erase_subset _ _ huw))
        rw [← hKeq]
        exact mark_edge_any K' z q a ha hq hq' i j hij
          (fun e' he' => hz e' (hKeq ▸ he')) (notMem_erase _ _) hbase

/-- Unconditional four-point positive correlation for EVERY finite simple graph on
at most 6 vertices, arbitrary `0 < q < 1`, and arbitrary positive edge weights `z`. -/
theorem six_vertex_correlation (G : SimpleGraph V) (hcard : Fintype.card V ≤ 6)
    (q : ℝ) (z : Sym2 V → ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a b c d : V) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    CorrelationInequality G q z a b c d := by
  let qd : Quad V := ![a, b, c, d]
  have hqd : Function.Injective qd := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [qd] <;> grind
  rw [show CorrelationInequality G q z a b c d ↔ CorrelationInequality G q z (qd 0) (qd 1) (qd 2) (qd 3) from Iff.rfl,
    graph_iff]
  let M : Finset V := univ.image qd
  let U : Finset V := univ \ M
  have hMcard : M.card = 4 := by
    rw [card_image_of_injective _ hqd, card_univ, Fintype.card_fin]
  have hUcard : U.card ≤ 2 := by
    have h := card_sdiff_of_subset (subset_univ M)
    change U.card = univ.card - M.card at h
    rw [card_univ] at h; omega
  let E0 : Ed V := G.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ M
  have hE0sub : E0 ⊆ G.edgeFinset := filter_subset _ _
  have hznn : ∀ e ∈ G.edgeFinset, 0 ≤ z e := fun e he => (hz e (SimpleGraph.mem_edgeFinset.mp he)).le
  have hlG : ∀ x, s(x, x) ∉ G.edgeFinset := fun x hx => G.loopless.irrefl x (SimpleGraph.mem_edgeFinset.mp hx)
  have hE0_cov : 0 ≤ (baseLaw E0 z q qd).cov := by
    apply cov_marks_only_nonneg E0 z q qd hqd hq hq'
      (fun x hx => hlG x (hE0sub hx)) (fun e he => hznn e (hE0sub he))
    intro x y hxy
    have hmem := (mem_filter.mp hxy).2
    have hx := mem_image.mp (hmem x (by simp))
    have hy := mem_image.mp (hmem y (by simp))
    exact ⟨⟨hx.choose, hx.choose_spec.2⟩, ⟨hy.choose, hy.choose_spec.2⟩⟩
  have hU_unm : ∀ w ∈ U, ∀ i : Fin 4, qd i ≠ w := fun w hw i h =>
    (mem_sdiff.mp hw).2 (mem_image.mpr ⟨i, mem_univ _, h⟩)
  have hU_iso : ∀ w ∈ U, ∀ x, s(w, x) ∉ E0 := fun w hw x hmem =>
    (mem_sdiff.mp hw).2 ((mem_filter.mp hmem).2 w (by simp))
  have hU012 : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 := by omega
  rcases hU012 with h0 | h1 | h2
  · have hEq : G.edgeFinset = E0 := by
      ext e; simp only [E0, mem_filter, iff_self_and]
      intro _ x _
      by_contra hxM
      have hxU : x ∈ U := mem_sdiff.mpr ⟨mem_univ _, hxM⟩
      exact absurd (card_pos.mpr ⟨x, hxU⟩) (by omega)
    rw [hEq]; exact hE0_cov
  · obtain ⟨u, huEq⟩ := card_eq_one.mp h1
    have huU : u ∈ U := huEq ▸ mem_singleton_self u
    have hGsub : G.edgeFinset ⊆ starEdges E0 u qd := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        by_cases hx : x = u
        · subst x
          have hyne : y ≠ u := fun h => hlG u (h ▸ he)
          have hyM : y ∈ M := by
            by_contra hyM'
            have hyU : y ∈ U := mem_sdiff.mpr ⟨mem_univ _, hyM'⟩
            rw [huEq, mem_singleton] at hyU; exact hyne hyU
          obtain ⟨i, _, rfl⟩ := mem_image.mp hyM
          fin_cases i <;> simp [starEdges]
        · by_cases hy : y = u
          · subst y
            have hxM : x ∈ M := by
              by_contra hxM'
              have hxU : x ∈ U := mem_sdiff.mpr ⟨mem_univ _, hxM'⟩
              rw [huEq, mem_singleton] at hxU; exact hx hxU
            obtain ⟨i, _, rfl⟩ := mem_image.mp hxM
            rw [Sym2.eq_swap]; fin_cases i <;> simp [starEdges]
          · have hxM : x ∈ M := by
              by_contra h'; have hU' : x ∈ U := mem_sdiff.mpr ⟨mem_univ x, h'⟩; rw [huEq, mem_singleton] at hU'; exact hx hU'
            have hyM : y ∈ M := by
              by_contra h'; have hU' : y ∈ U := mem_sdiff.mpr ⟨mem_univ y, h'⟩; rw [huEq, mem_singleton] at hU'; exact hy hU'
            have hE0 : s(x, y) ∈ E0 := mem_filter.mpr ⟨he, fun t ht => by
              rcases Sym2.mem_iff.mp ht with rfl | rfl <;> assumption⟩
            simp [starEdges, hE0]
    exact star_between z q u qd (hU_iso u huU) (hU_unm u huU) hqd hE0sub hGsub hq hq' hznn hE0_cov
  · obtain ⟨u, v, huv, huvEq⟩ := card_eq_two.mp h2
    have huU : u ∈ U := huvEq ▸ mem_insert_self u {v}
    have hvU : v ∈ U := huvEq ▸ mem_insert_of_mem (mem_singleton_self v)
    have hmem_other : ∀ x, x ≠ u → x ≠ v → x ∈ M := fun x hxu hxv => by
      by_contra hxM
      have hxU : x ∈ U := mem_sdiff.mpr ⟨mem_univ _, hxM⟩
      rw [huvEq, mem_insert, mem_singleton] at hxU
      exact hxU.elim hxu hxv
    have hGsub : G.edgeFinset ⊆ dumbbellEdges E0 u v qd := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        by_cases hx : x = u
        · subst x
          by_cases hy : y = v
          · subst y; exact mem_insert_self _ _
          · have hyu : y ≠ u := fun h => hlG u (h ▸ he)
            obtain ⟨i, _, rfl⟩ := mem_image.mp (hmem_other y hyu hy)
            fin_cases i <;> simp [dumbbellEdges, twoStarEdges, starEdges]
        · by_cases hx' : x = v
          · subst x
            by_cases hy : y = u
            · subst y; rw [Sym2.eq_swap]; exact mem_insert_self _ _
            · have hyv : y ≠ v := fun h => hlG v (h ▸ he)
              obtain ⟨i, _, rfl⟩ := mem_image.mp (hmem_other y hy hyv)
              fin_cases i <;> simp [dumbbellEdges, twoStarEdges, starEdges]
          · by_cases hy : y = u
            · subst y
              obtain ⟨i, _, rfl⟩ := mem_image.mp (hmem_other x hx hx')
              rw [Sym2.eq_swap]; fin_cases i <;> simp [dumbbellEdges, twoStarEdges, starEdges]
            · by_cases hy' : y = v
              · subst y
                obtain ⟨i, _, rfl⟩ := mem_image.mp (hmem_other x hx hx')
                rw [Sym2.eq_swap]; fin_cases i <;> simp [dumbbellEdges, twoStarEdges, starEdges]
              · have hxM' := hmem_other x hx hx'
                have hyM' := hmem_other y hy hy'
                have hE0 : s(x, y) ∈ E0 := mem_filter.mpr ⟨he, fun t ht => by
                  rcases Sym2.mem_iff.mp ht with rfl | rfl
                  · exact hxM'
                  · exact hyM'⟩
                simp [dumbbellEdges, twoStarEdges, starEdges, hE0]
    exact dumbbell_between z q u v qd huv (hU_iso u huU) (hU_iso v hvU)
      (hU_unm u huU) (hU_unm v hvU) hqd hE0sub hGsub hq hq' hznn hE0_cov

/-! ### Part 4: `NoDumbbell` and `UltraDumbbellCoreTarget` equivalence -/

def Dumbbell (E : Ed V) (a : Quad V) (u v : V) : Prop :=
  u ≠ v ∧ Unmarked a u ∧ Unmarked a v ∧
  (∀ x, s(u, x) ∈ E → x = v ∨ ∃ i, a i = x) ∧
  (∀ x, s(v, x) ∈ E → x = u ∨ ∃ i, a i = x)

def NoDumbbell (E : Ed V) (a : Quad V) : Prop :=
  ∀ u v, Dumbbell E a u v → (∀ x, s(u, x) ∉ E) ∧ (∀ x, s(v, x) ∉ E)

def UltraDumbbellCore (E : Ed V) (a : Quad V) : Prop :=
  UltraCore E a ∧ NoDumbbell E a

def trim2 (E : Ed V) (u v : V) : Ed V :=
  E.filter fun e => u ∉ e ∧ v ∉ e

omit [Fintype V] in
lemma trim2_sub (E : Ed V) (u v : V) : trim2 E u v ⊆ E := filter_subset _ _

omit [Fintype V] in
lemma trim2_iso_u (E : Ed V) (u v x : V) : s(u, x) ∉ trim2 E u v := by simp [trim2]
omit [Fintype V] in
lemma trim2_iso_v (E : Ed V) (u v x : V) : s(v, x) ∉ trim2 E u v := by simp [trim2]

omit [Fintype V] in
lemma subset_dumbbell {E : Ed V} {a : Quad V} {u v : V} (h : Dumbbell E a u v) :
    E ⊆ dumbbellEdges (trim2 E u v) u v a := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    by_cases hxu : x = u
    · subst hxu
      rcases h.2.2.2.1 y he with rfl | ⟨i, rfl⟩
      · exact mem_insert_self _ _
      · fin_cases i <;> simp [dumbbellEdges, twoStarEdges, starEdges]
    · by_cases hxv : x = v
      · subst hxv
        rcases h.2.2.2.2 y he with rfl | ⟨i, rfl⟩
        · rw [Sym2.eq_swap]; exact mem_insert_self _ _
        · fin_cases i <;> simp [dumbbellEdges, twoStarEdges, starEdges]
      · by_cases hyu : y = u
        · subst hyu
          rw [Sym2.eq_swap] at he ⊢
          rcases h.2.2.2.1 x he with rfl | ⟨i, rfl⟩
          · exact mem_insert_self _ _
          · fin_cases i <;> simp [dumbbellEdges, twoStarEdges, starEdges]
        · by_cases hyv : y = v
          · subst hyv
            rw [Sym2.eq_swap] at he ⊢
            rcases h.2.2.2.2 x he with rfl | ⟨i, rfl⟩
            · rw [Sym2.eq_swap]; exact mem_insert_self _ _
            · fin_cases i <;> simp [dumbbellEdges, twoStarEdges, starEdges]
          · have ht : s(x, y) ∈ trim2 E u v := by
              simp only [trim2, mem_filter, Sym2.mem_iff, not_or]
              exact ⟨he, ⟨Ne.symm hxu, Ne.symm hyu⟩, ⟨Ne.symm hxv, Ne.symm hyv⟩⟩
            simp [dumbbellEdges, twoStarEdges, starEdges, ht]

private lemma ultra_dumbbell_descend (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    ∀ m : ℕ, ∀ (K : Ed V) (z : Sym2 V → ℝ) (a : Quad V),
      K.card = m → Function.Injective a → (∀ x, s(x, x) ∉ K) →
      (∀ e ∈ K, 0 < z e) → ¬ 0 ≤ (baseLaw K z q a).cov →
      ∃ (L : Ed V) (z' : Sym2 V → ℝ) (a' : Quad V),
        L.card ≤ m ∧ Function.Injective a' ∧ (∀ x, s(x, x) ∉ L) ∧
        (∀ e ∈ L, 0 < z' e) ∧ UltraDumbbellCore L a' ∧ ¬ 0 ≤ (baseLaw L z' q a').cov := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro K z a hm ha hl hz hb
    -- First run ultra_descend to get an UltraCore graph with L0.card ≤ m
    obtain ⟨L0, z0, a0, hle0, ha0, hl0, hz0, huc0, hnb0⟩ :=
      ultra_descend q hq hq' m K z a hm ha hl hz hb
    have hle0' : L0.card ≤ m := hle0.trans hm.le
    by_cases hnd : NoDumbbell L0 a0
    · exact ⟨L0, z0, a0, hle0', ha0, hl0, hz0, ⟨huc0, hnd⟩, hnb0⟩
    · unfold NoDumbbell at hnd; push Not at hnd
      obtain ⟨u, v, hdumb, hact⟩ := hnd
      have hssub : trim2 L0 u v ⊂ L0 := by
        rw [Finset.ssubset_iff_of_subset (trim2_sub L0 u v)]
        by_cases hu_act : ∃ x, s(u, x) ∈ L0
        · obtain ⟨x, hx⟩ := hu_act
          exact ⟨s(u, x), hx, trim2_iso_u L0 u v x⟩
        · push Not at hu_act
          obtain ⟨x, hx⟩ := hact hu_act
          exact ⟨s(v, x), hx, trim2_iso_v L0 u v x⟩
      have hlt : (trim2 L0 u v).card < m := lt_of_lt_of_le (card_lt_card hssub) hle0'
      have hznn0 : ∀ e ∈ L0, 0 ≤ z0 e := fun e he => (hz0 e he).le
      have hnb1 : ¬ 0 ≤ (baseLaw (trim2 L0 u v) z0 q a0).cov :=
        mt (dumbbell_between z0 q u v a0 hdumb.1 (trim2_iso_u L0 u v) (trim2_iso_v L0 u v)
          hdumb.2.1 hdumb.2.2.1 ha0 hssub.1 (subset_dumbbell hdumb) hq hq' hznn0) hnb0
      obtain ⟨L, z', a', hle, ha', hl', hz', hudc, hnb⟩ :=
        ih (trim2 L0 u v).card hlt (trim2 L0 u v) z0 a0 rfl ha0
          (fun x hx => hl0 x (trim2_sub L0 u v hx))
          (fun e he => hz0 e (trim2_sub L0 u v he)) hnb1
      exact ⟨L, z', a', hle.trans hlt.le, ha', hl', hz', hudc, hnb⟩

theorem ultra_dumbbell_core_witness (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ) (a : Quad V)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (h : ¬ CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)) :
    ∃ (H : SimpleGraph V) (z' : Sym2 V → ℝ) (a' : Quad V),
      H.edgeFinset.card ≤ G.edgeFinset.card ∧ (∀ e ∈ H.edgeSet, 0 < z' e) ∧
      Function.Injective a' ∧ UltraDumbbellCore H.edgeFinset a' ∧
      7 ≤ Fintype.card V ∧
      ¬ CorrelationInequality H q z' (a' 0) (a' 1) (a' 2) (a' 3) := by
  have h7 : 7 ≤ Fintype.card V := by
    by_contra hlt; push Not at hlt
    exact h (six_vertex_correlation G (by omega) q z hq hq' hz (a 0) (a 1) (a 2) (a 3)
      (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
      (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide)))
  rw [graph_iff] at h
  have hl : ∀ x, s(x, x) ∉ G.edgeFinset :=
    fun x hx => G.loopless.irrefl x (SimpleGraph.mem_edgeFinset.mp hx)
  obtain ⟨L, z', a', hle, ha', hl', hz', hudc, hnb⟩ :=
    ultra_dumbbell_descend q hq hq' G.edgeFinset.card G.edgeFinset z a rfl ha hl
      (fun e he => hz e (SimpleGraph.mem_edgeFinset.mp he)) h
  have hH : ∀ (inst : Fintype (SimpleGraph.fromEdgeSet (L : Set (Sym2 V))).edgeSet),
      @SimpleGraph.edgeFinset V (SimpleGraph.fromEdgeSet (L : Set (Sym2 V))) inst = L :=
    fun inst => @fromEdgeSet_edgeFinset_eq V L hl' inst
  refine ⟨SimpleGraph.fromEdgeSet (L : Set (Sym2 V)), z', a', ?_, ?_, ha', ?_, h7, ?_⟩
  · rw [hH _]; exact hle
  · intro e he; exact hz' e (hH _ ▸ SimpleGraph.mem_edgeFinset.mpr he)
  · rw [hH _]; exact hudc
  · rw [graph_iff, hH _]; exact hnb

def UltraDumbbellCoreTarget : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
    0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
    ∀ a : Quad V, Function.Injective a → UltraDumbbellCore G.edgeFinset a →
      7 ≤ Fintype.card V →
      CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)

universe u

theorem ultra_dumbbell_core_iff : Target.{u} ↔ UltraDumbbellCoreTarget.{u} := by
  constructor
  · intro h W _ G q z hq hq' hz a ha _ _
    exact h W G q z hq hq' hz (a 0) (a 1) (a 2) (a 3)
      (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
      (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
  intro h W _ G q z hq hq' hz a b c d h₁ h₂ h₃ h₄ h₅ h₆
  let u : Quad W := ![a, b, c, d]
  have hu : Function.Injective u := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [u] <;> grind
  by_contra ht
  obtain ⟨H, z', a', _, hz', ha', hudc, h7, hf⟩ :=
    ultra_dumbbell_core_witness G q z u hu hq hq' hz ht
  exact hf (h W H q z' hq hq' hz' a' ha' hudc h7)

end SixVertexAndCore
end RC.Hub

