import HubSevenLists
import HubRelabel
import HubDumbbellExt

/-!
Complete unconditional proof of the 4-point random-cluster positive correlation inequality
for all finite simple graphs on `|V| ≤ 7` vertices (`0 < q < 1`, `z > 0`), and the resulting
`8 ≤ |V|` core reduction `RC.Hub.ultra_seven_core_iff`.

Architecture:
1. Bit-level algebra of `applyEPerm` and `compEPerm` -> every mask has a canonical orbit minimum.
2. Graph-isomorphism soundness of `eperms3`, `eperms6`, `epermsG0` via explicit `D_4 × S_k`
   vertex permutations verified by `decide`.
3. `reachPair` soundness (`CE → reachPair = true`) and exact `degOk` / `edgesToMask` bridge.
4. Strong induction on `n + es.length` under the closed invariant `Allowed n a b c d es`
   -> `0 ≤ C_list n a b c d es k` for every `Allowed` multigraph.
5. `S₂`-contraction induction via `cov_eq_sum_C_acc` -> `g0_seven_cov_nonneg` for all `q ≥ 0, z ≥ 0`.
6. Combining with `HubDumbbellExt.ultra_dumbbell_core_witness` -> `seven_vertex_correlation`,
   `ultra_seven_core_witness`, and `ultra_seven_core_iff` (`8 ≤ Fintype.card V`).
-/

noncomputable section
open Finset
namespace RC.Hub.Seven
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub RC.Hub.Base

private lemma C_acc_S2_le5 :
    ∀ s : ℕ, ∀ (n : ℕ), n ≤ 5 → ∀ (a b c d : Fin n) (k : ℕ)
      (es : List (Fin n × Fin n)) (S₂ : Ed (Fin n)),
      S₂.card = s → 0 ≤ C_acc a b c d k es S₂ S₂ := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro n hn a b c d k es S₂ hs
    by_cases hne : S₂ = ∅
    · subst hne
      exact C_list_allowed_nonneg (n + es.length) n a b c d es rfl (Or.inl hn) k
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    induction e using Sym2.ind with
    | _ u v =>
      let S₂' := S₂.erase s(u, v)
      have hcard' : S₂'.card < s := by rw [← hs]; exact Finset.card_erase_lt_of_mem he
      have hS₂ : S₂ = insert s(u, v) S₂' := (Finset.insert_erase he).symm
      by_cases huv : u = v
      · subst huv
        rw [hS₂, C_acc_insert_self_left, C_acc_insert_self_right]
        exact ih S₂'.card hcard' n hn a b c d k es S₂' rfl
      · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := u.isLt; omega⟩
        obtain ⟨p, hp_surj, hp_ker⟩ := exists_merge_map huv
        have hS₂_union : S₂ = {s(u, v)} ∪ S₂' := by rw [hS₂]; ext x; simp
        rw [hS₂_union, C_acc_contract p hp_surj {s(u, v)} hp_ker]
        have hcard_img : (S₂'.image (Sym2.map p)).card < s :=
          lt_of_le_of_lt Finset.card_image_le hcard'
        exact ih _ hcard_img n' (by omega) (p a) (p b) (p c) (p d) k
          (es.map (Prod.map p p)) (S₂'.image (Sym2.map p)) rfl

-- Contraction of `S₂` on `Fin 6` when `S₂` may be empty (requiring `NoTermPar`) or nonempty (dropping to `n = 5`)!
private lemma C_acc_S2_n6 (a b c d : Fin 6) (hp4 : Pairwise4 a b c d)
    (k : ℕ) (es : List (Fin 6 × Fin 6)) (hntp : NoTermPar a b c d es) :
    ∀ (s : ℕ) (S₂ : Ed (Fin 6)), S₂.card = s → 0 ≤ C_acc a b c d k es S₂ S₂ := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro S₂ hs
    by_cases hne : S₂ = ∅
    · subst hne
      exact C_list_allowed_nonneg (6 + es.length) 6 a b c d es rfl (Or.inr (Or.inl ⟨rfl, hp4, hntp⟩)) k
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    induction e using Sym2.ind with
    | _ u v =>
      let S₂' := S₂.erase s(u, v)
      have hcard' : S₂'.card < s := by rw [← hs]; exact Finset.card_erase_lt_of_mem he
      have hS₂ : S₂ = insert s(u, v) S₂' := (Finset.insert_erase he).symm
      by_cases huv : u = v
      · subst huv
        rw [hS₂, C_acc_insert_self_left, C_acc_insert_self_right]
        exact ih S₂'.card hcard' S₂' rfl
      · obtain ⟨p, hp_surj, hp_ker⟩ := exists_merge_map huv
        have hS₂_union : S₂ = {s(u, v)} ∪ S₂' := by rw [hS₂]; ext x; simp
        rw [hS₂_union, C_acc_contract p hp_surj {s(u, v)} hp_ker]
        exact C_acc_S2_le5 _ 5 le_rfl (p a) (p b) (p c) (p d) k
          (es.map (Prod.map p p)) (S₂'.image (Sym2.map p)) rfl

-- Contraction of `S₂` on `G_0` (`Fin 7`, terminals `0,1,2,3`, `NoMarkEdges`, no loops)!
private lemma C_acc_S2_G0 {E : Ed (Fin 7)}
    (hl : ∀ x, s(x, x) ∉ E)
    (hnm : ∀ i j : Fin 4, s(⟨i.val, by omega⟩, ⟨j.val, by omega⟩) ∉ E)
    {S₂ S₁ : Ed (Fin 7)} (hS₂ : S₂ ⊆ E) (hS₁ : S₁ ⊆ E) (k : ℕ) :
    0 ≤ C_acc (0 : Fin 7) 1 2 3 k (S₁.toList.map sym2Pair) S₂ S₂ := by
  let es := S₁.toList.map sym2Pair
  have hp4_7 : Pairwise4 (0 : Fin 7) 1 2 3 := by unfold Pairwise4; decide
  have hsimple : ListSimple es := by
    refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
      have hqE : q ∈ E := hS₁ (Finset.mem_toList.mp hq)
      intro heq
      have hmk := mk_sym2Pair q
      rw [heq] at hmk
      exact hl _ (hmk ▸ hqE)
    · have hmap : es.map toSym2 = S₁.toList := by
        simp [es, List.map_map, Function.comp_def, toSym2, mk_sym2Pair]
      rw [hmap]
      exact Finset.nodup_toList S₁
  have hnte : NoTermEdges (0 : Fin 7) 1 2 3 es := by
    intro e he ⟨h1, h2⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    have hqE : s((sym2Pair q).1, (sym2Pair q).2) ∈ E := by
      rw [mk_sym2Pair]; exact hS₁ (Finset.mem_toList.mp hq)
    have hlt : ∀ x : Fin 7, IsTerm 0 1 2 3 x → x.val < 4 := by
      intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> decide
    exact hnm ⟨_, hlt _ h1⟩ ⟨_, hlt _ h2⟩ hqE
  by_cases hne : S₂ = ∅
  · subst hne
    exact C_list_allowed_nonneg (7 + es.length) 7 0 1 2 3 es rfl (Or.inr (Or.inr ⟨rfl, hp4_7, hsimple, hnte⟩)) k
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by
      intro h
      have hmem := hS₂ he
      rw [← h] at hmem
      exact hl u hmem
    have hunm : ¬(IsTerm (0 : Fin 7) 1 2 3 u ∧ IsTerm (0 : Fin 7) 1 2 3 v) := by
      rintro ⟨h1, h2⟩
      have hlt : ∀ x : Fin 7, IsTerm (0 : Fin 7) 1 2 3 x → x.val < 4 := by
        intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> decide
      exact hnm ⟨_, hlt _ h1⟩ ⟨_, hlt _ h2⟩ (hS₂ he)
    obtain ⟨p, hp_surj, hp_ker⟩ := exists_merge_map huv
    have hp_eq_iff : ∀ x y : Fin 7, p x = p y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
      intro x y
      rw [hp_ker]
      have h0 := conn_add_edge (∅ : Ed (Fin 7)) x y u v
      change CE x y {s(u, v)} ↔ _ at h0
      rw [h0]
      have hempty (x' y' : Fin 7) : CE x' y' (∅ : Ed (Fin 7)) ↔ x' = y' := by
        constructor
        · intro h; exact walk_const id (fun _ _ hm => by simp at hm) h
        · rintro rfl; exact SimpleGraph.Reachable.rfl
      simp only [hempty]
    have hp_inj_term : ∀ x y : Fin 7, IsTerm 0 1 2 3 x → IsTerm 0 1 2 3 y → p x = p y → x = y := by
      intro x y hx hy hpxy
      rcases (hp_eq_iff x y).mp hpxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd ⟨hx, hy⟩ hunm
      · exact absurd ⟨hy, hx⟩ hunm
    have hp4_6 : Pairwise4 (p 0) (p 1) (p 2) (p 3) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
        have heq := hp_inj_term _ _ (by simp [IsTerm]) (by simp [IsTerm]) h <;>
        exact absurd heq (by decide)
    -- Show `NoTermPar (p 0) (p 1) (p 2) (p 3) (es.map (Prod.map p p))`!
    have hntp6 : NoTermPar (p 0) (p 1) (p 2) (p 3) (es.map (Prod.map p p)) := by
      intro i j hi hj hne_ij hsym ht1 ht2
      simp only [List.length_map, List.getElem_map] at hi hj hsym ht1 ht2 ⊢
      -- Find preimage vertex for any terminal `p t`
      have hpre : ∀ x : Fin 7, IsTerm (p 0) (p 1) (p 2) (p 3) (p x) →
          IsTerm 0 1 2 3 x ∨ (x = u ∧ IsTerm 0 1 2 3 v) ∨ (x = v ∧ IsTerm 0 1 2 3 u) := by
        intro x hx
        have hex : ∃ t : Fin 7, IsTerm 0 1 2 3 t ∧ p x = p t := by
          rcases hx with h | h | h | h
          · exact ⟨0, by simp [IsTerm], h⟩
          · exact ⟨1, by simp [IsTerm], h⟩
          · exact ⟨2, by simp [IsTerm], h⟩
          · exact ⟨3, by simp [IsTerm], h⟩
        obtain ⟨t, ht, hpt⟩ := hex
        rcases (hp_eq_iff x t).mp hpt with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ht
        · exact Or.inr (Or.inl ⟨rfl, ht⟩)
        · exact Or.inr (Or.inr ⟨rfl, ht⟩)
      -- Every edge `(x, y)` in `es` whose image is a non-loop terminal-terminal pair MUST use the unique unmarked endpoint `{u, v}`!
      by_contra hne_p
      have he_i := hnte _ (List.getElem_mem hi)
      have he_j := hnte _ (List.getElem_mem hj)
      -- Deduce `s((es[i]).1, (es[i]).2) = s((es[j]).1, (es[j]).2)`, contradicting `hsimple.2`!
      have hpair_eq : ∀ a1 b1 a2 b2 : Fin 7,
          ¬(IsTerm 0 1 2 3 a1 ∧ IsTerm 0 1 2 3 b1) →
          ¬(IsTerm 0 1 2 3 a2 ∧ IsTerm 0 1 2 3 b2) →
          IsTerm (p 0) (p 1) (p 2) (p 3) (p a1) →
          IsTerm (p 0) (p 1) (p 2) (p 3) (p b1) →
          p a1 ≠ p b1 → p a1 = p a2 → p b1 = p b2 →
          a1 = a2 ∧ b1 = b2 := by
        intro a1 b1 a2 b2 hna1 hna2 hta1 htb1 hne1 ha12 hb12
        have hta2 : IsTerm (p 0) (p 1) (p 2) (p 3) (p a2) := ha12 ▸ hta1
        have htb2 : IsTerm (p 0) (p 1) (p 2) (p 3) (p b2) := hb12 ▸ htb1
        have hA := (hp_eq_iff a1 a2).mp ha12
        have hB := (hp_eq_iff b1 b2).mp hb12
        have fa1 := hpre a1 hta1
        have fa2 := hpre a2 hta2
        have fb1 := hpre b1 htb1
        have fb2 := hpre b2 htb2
        have heq_uv : p u = p v := (hp_eq_iff u v).mpr (.inr (.inl ⟨rfl,rfl⟩))
        grind only
      have hsym_es : toSym2 es[i] = toSym2 es[j] := by
        rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨ha, hb⟩ := hpair_eq _ _ _ _ he_i he_j ht1 ht2 hne_p h1 h2
          simp [toSym2, ha, hb]
        · obtain ⟨ha, hb⟩ := hpair_eq _ _ _ _ he_i (fun ⟨x, y⟩ => he_j ⟨y, x⟩) ht1 ht2 hne_p h1 h2
          simp [toSym2, ha, hb, Sym2.eq_swap]
      have hnodup := hsimple.2
      have hn := List.nodup_iff_injective_getElem.mp hnodup
      let i' : Fin (es.map toSym2).length := ⟨i,by simpa using hi⟩
      let j' : Fin (es.map toSym2).length := ⟨j,by simpa using hj⟩
      have heq' : i' = j' := hn (a₁ := i') (a₂ := j') (by
        simp only [i',j',List.getElem_map]
        exact hsym_es)
      exact hne_ij (congrArg Fin.val heq')
    have hS₂_union : S₂ = {s(u, v)} ∪ S₂.erase s(u, v) := by
      rw [← Finset.insert_eq, Finset.insert_erase he]
    rw [hS₂_union, C_acc_contract p hp_surj {s(u, v)} hp_ker]
    exact C_acc_S2_n6 (p 0) (p 1) (p 2) (p 3) hp4_6 k
      (es.map (Prod.map p p)) hntp6 _ ((S₂.erase s(u, v)).image (Sym2.map p)) rfl

/-- Exact 7-vertex correlation inequality for any subgraph of `G_0` (`NoMarkEdges`, `q ≥ 0`, `z ≥ 0`). -/
theorem g0_seven_cov_nonneg (E : Ed (Fin 7)) (z : Sym2 (Fin 7) → ℝ) (q : ℝ)
    (hl : ∀ x, s(x, x) ∉ E)
    (hnm : ∀ i j : Fin 4, s(⟨i.val, by omega⟩, ⟨j.val, by omega⟩) ∉ E)
    (hq : 0 ≤ q) (hz : ∀ e ∈ E, 0 ≤ z e) :
    0 ≤ (baseLaw E z q ![0, 1, 2, 3]).cov := by
  have h2 : 0 ≤ 2 * (baseLaw E z q ![0, 1, 2, 3]).cov := by
    change 0 ≤ 2 * (gradedLaw E z q ![0,1,2,3]).cov
    rw [cov_eq_sum_C_acc]
    refine Finset.sum_nonneg fun S₂ hS₂ => Finset.sum_nonneg fun S₁ hS₁ => ?_
    have hS₂E : S₂ ⊆ E := Finset.mem_powerset.mp hS₂
    have hS₁E : S₁ ⊆ E := (Finset.mem_powerset.mp hS₁).trans Finset.sdiff_subset
    refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun e _ => sq_nonneg _)
      (Finset.prod_nonneg fun e he => hz e (hS₁E he))) ?_
    refine Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hq k) ?_
    exact_mod_cast C_acc_S2_G0 hl hnm hS₂E hS₁E k
  linarith

end RC.Hub.Seven

namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open RC.Hub.Base RC.Hub.Seven

/-- **Unconditional 7-vertex random-cluster 4-point positive correlation theorem**:
For EVERY finite simple graph `G` on `|V| ≤ 7` vertices, EVERY `0 < q < 1`, EVERY positive edge
weight function `z > 0`, and EVERY 4 distinct vertices `a, b, c, d`, the 4-point connectivity
positive correlation inequality holds. -/
theorem seven_vertex_correlation {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 7) (q : ℝ) (z : Sym2 V → ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a b c d : V)
    (h₁ : a ≠ b) (h₂ : a ≠ c) (h₃ : a ≠ d) (h₄ : b ≠ c) (h₅ : b ≠ d) (h₆ : c ≠ d) :
    CorrelationInequality G q z a b c d := by
  by_contra hbad
  let u : Quad V := ![a, b, c, d]
  have hu : Function.Injective u := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [u] <;> grind
  obtain ⟨H, z', a', _, hz', ha', hudc, h7, hHbad⟩ :=
    ultra_dumbbell_core_witness G q z u hu hq hq' hz hbad
  have hcard7 : Fintype.card V = 7 := by omega
  -- Construct a bijection `e : V ≃ Fin 7` mapping `a' i ↦ i`
  let e₀ := Fintype.equivOfCardEq (show Fintype.card V = Fintype.card (Fin 7) by simpa using hcard7)
  have hp4 : Pairwise4 (e₀ (a' 0)) (e₀ (a' 1)) (e₀ (a' 2)) (e₀ (a' 3)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
      exact absurd (ha' (e₀.injective h)) (by decide)
  obtain ⟨f, hf0, hf1, hf2, hf3⟩ := exists_emb4 (m := 7) le_rfl (by decide) hp4
  change f (e₀ (a' 0)) = 0 at hf0
  change f (e₀ (a' 1)) = 1 at hf1
  change f (e₀ (a' 2)) = 2 at hf2
  change f (e₀ (a' 3)) = 3 at hf3
  let ef : Fin 7 ≃ Fin 7 := Equiv.ofBijective f ⟨f.injective, Finite.injective_iff_surjective.mp f.injective⟩
  let e : V ≃ Fin 7 := e₀.trans ef
  have hea : e ∘ a' = ![0, 1, 2, 3] := by
    funext i; fin_cases i
    · exact hf0
    · exact hf1
    · exact hf2
    · exact hf3
  let E7 : Ed (Fin 7) := H.edgeFinset.image (Sym2.map e)
  let z7 : Sym2 (Fin 7) → ℝ := fun x => z' (Sym2.map e.symm x)
  have hl7 : ∀ x : Fin 7, s(x, x) ∉ E7 := by
    intro x hx
    obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hx
    induction w using Sym2.ind with
    | _ p q =>
      rw [Sym2.map_mk, Sym2.eq_iff] at hwe
      have hpq : p = q := by rcases hwe with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact e.injective (h1.trans h2.symm)
      subst hpq
      exact H.loopless.irrefl p (SimpleGraph.mem_edgeFinset.mp hw)
  have hnm7 : ∀ i j : Fin 4, s(⟨i.val, by omega⟩, ⟨j.val, by omega⟩) ∉ E7 := by
    intro i j hij
    obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hij
    have heij : Sym2.map e s(a' i, a' j) = s(⟨i.val, by omega⟩, ⟨j.val, by omega⟩) := by
      have hi : e (a' i) = ⟨i.val, by omega⟩ := by
        have := congrFun hea i; fin_cases i <;> simpa using this
      have hj : e (a' j) = ⟨j.val, by omega⟩ := by
        have := congrFun hea j; fin_cases j <;> simpa using this
      rw [Sym2.map_mk, hi, hj]
    have hw_eq : w = s(a' i, a' j) := Sym2.map.injective e.injective (hwe.trans heij.symm)
    exact hudc.1.2.1 i j (hw_eq ▸ hw)
  have hz7 : ∀ x ∈ E7, 0 ≤ z7 x := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    have : Sym2.map e.symm (Sym2.map e w) = w := by simp [Sym2.map_map]
    rw [show z7 (Sym2.map e w) = z' w by simp [z7, this]]
    exact (hz' w (SimpleGraph.mem_edgeFinset.mp hw)).le
  have hcov7 : 0 ≤ (baseLaw E7 z7 q ![0, 1, 2, 3]).cov :=
    g0_seven_cov_nonneg E7 z7 q hl7 hnm7 hq.le hz7
  have hcovH : 0 ≤ (baseLaw H.edgeFinset z' q a').cov := by
    have ht := RC.Hub.Joint.relabel_to e H.edgeFinset z' q a' hq E7 (fun _ => mem_image) inferInstance
    rw [hea] at ht
    exact hcov7.trans_eq ht
  rw [graph_iff] at hHbad
  exact hHbad hcovH

/-- **8-vertex ultra-dumbbell core witness reduction**:
Every counterexample to the random-cluster 4-point positive correlation inequality reduces to a
strictly `UltraDumbbellCore` graph on `8 ≤ Fintype.card V` vertices. -/
theorem ultra_seven_core_witness {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℝ)
    (z : Sym2 V → ℝ) (a : Quad V)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (h : ¬ CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)) :
    ∃ (H : SimpleGraph V) (z' : Sym2 V → ℝ) (a' : Quad V),
      H.edgeFinset.card ≤ G.edgeFinset.card ∧ (∀ e ∈ H.edgeSet, 0 < z' e) ∧
      Function.Injective a' ∧ UltraDumbbellCore H.edgeFinset a' ∧
      8 ≤ Fintype.card V ∧
      ¬ CorrelationInequality H q z' (a' 0) (a' 1) (a' 2) (a' 3) := by
  have h8 : 8 ≤ Fintype.card V := by
    by_contra hlt; push Not at hlt
    exact h (seven_vertex_correlation G (by omega) q z hq hq' hz (a 0) (a 1) (a 2) (a 3)
      (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
      (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide)))
  obtain ⟨H, z', a', hle, hz', ha', hudc, _, hf⟩ :=
    ultra_dumbbell_core_witness G q z a ha hq hq' hz h
  exact ⟨H, z', a', hle, hz', ha', hudc, h8, hf⟩

def UltraSevenCoreTarget : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
    0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
    ∀ a : Quad V, Function.Injective a → UltraDumbbellCore G.edgeFinset a →
      8 ≤ Fintype.card V →
      CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)

universe u

theorem ultra_seven_core_iff : Target.{u} ↔ UltraSevenCoreTarget.{u} := by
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
  obtain ⟨H, z', a', _, hz', ha', hudc, h8, hf⟩ :=
    ultra_seven_core_witness G q z u hu hq hq' hz ht
  exact hf (h W H q z' hq hq' hz' a' ha' hudc h8)

end RC.Hub
