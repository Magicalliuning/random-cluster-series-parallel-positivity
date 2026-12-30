import HubSevenMasks
import Mathlib.Logic.Equiv.Fintype

noncomputable section
open Finset
namespace RC.Hub.Seven
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub RC.Hub.Base

def IsTerm {n : ℕ} (a b c d x : Fin n) : Prop := x = a ∨ x = b ∨ x = c ∨ x = d

def Pairwise4 {n : ℕ} (a b c d : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def ListSimple {n : ℕ} (es : List (Fin n × Fin n)) : Prop :=
  (∀ e ∈ es, e.1 ≠ e.2) ∧ (es.map toSym2).Nodup

def NoTermEdges {n : ℕ} (a b c d : Fin n) (es : List (Fin n × Fin n)) : Prop :=
  ∀ e ∈ es, ¬(IsTerm a b c d e.1 ∧ IsTerm a b c d e.2)

def NoTermPar {n : ℕ} (a b c d : Fin n) (es : List (Fin n × Fin n)) : Prop :=
  ∀ i j (hi : i < es.length) (hj : j < es.length), i ≠ j →
    s((es[i]).1, (es[i]).2) = s((es[j]).1, (es[j]).2) →
    IsTerm a b c d (es[i]).1 → IsTerm a b c d (es[i]).2 →
    (es[i]).1 = (es[i]).2

def Allowed (n : ℕ) (a b c d : Fin n) (es : List (Fin n × Fin n)) : Prop :=
  n ≤ 5 ∨
  (n = 6 ∧ Pairwise4 a b c d ∧ NoTermPar a b c d es) ∨
  (n = 7 ∧ Pairwise4 a b c d ∧ ListSimple es ∧ NoTermEdges a b c d es)

/-- Extend the mark correspondence to an arbitrary embedding using
a permutation of the larger vertex set. -/
lemma align_marks {n m r : ℕ} (hn : n ≤ m) (hr : r ≤ m)
    (p : Fin r → Fin n) (hp : Function.Injective p) :
    ∃ f : Fin n ↪ Fin m, ∀ j, f (p j) = Fin.castLE hr j := by
  have hin {k : ℕ} (h : k ≤ m) : Function.Injective (Fin.castLE h) :=
    fun _ _ he => Fin.ext (congrArg (Fin.val : Fin m → ℕ) he)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castLE hn ∘ p) (Fin.castLE hr) ((hin hn).comp hp) (hin hr)
  exact ⟨⟨σ ∘ Fin.castLE hn,σ.injective.comp (hin hn)⟩,hσ⟩

lemma exists_emb3 {n m : ℕ} (hnm : n ≤ m) (hm : 3 ≤ m) {a b d : Fin n}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ f : Fin n ↪ Fin m, f a = ⟨0, by omega⟩ ∧ f b = ⟨1, by omega⟩ ∧ f d = ⟨2, by omega⟩ := by
  have hi : Function.Injective (![a,b,d] : Fin 3 → Fin n) := by
    intro i j;fin_cases i <;> fin_cases j <;> simp <;> grind
  obtain ⟨f,hf⟩ := align_marks hnm hm _ hi
  exact ⟨f,hf 0,hf 1,hf 2⟩

lemma exists_emb4 {n m : ℕ} (hnm : n ≤ m) (hm : 4 ≤ m)
    {a b c d : Fin n} (hp : Pairwise4 a b c d) :
    ∃ f : Fin n ↪ Fin m,
      f a = ⟨0, by omega⟩ ∧ f b = ⟨1, by omega⟩ ∧ f c = ⟨2, by omega⟩ ∧ f d = ⟨3, by omega⟩ := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hp
  have hi : Function.Injective (![a,b,c,d] : Fin 4 → Fin n) := by
    intro i j;fin_cases i <;> fin_cases j <;> simp <;> grind
  obtain ⟨f,hf⟩ := align_marks hnm hm _ hi
  exact ⟨f,hf 0,hf 1,hf 2,hf 3⟩

private lemma pad_standard {n : ℕ} (a b c d : Fin n)
    (es : List (Fin n × Fin n)) (k r : ℕ) :
    let f := Fin.castLE (Nat.le_add_right n r)
    C_list (f a) (f b) (f c) (f d) (es.map (Prod.map f f)) (k + 2*r) =
      C_list a b c d es k := by
  induction r with
  | zero =>
    have hmap : Prod.map (Fin.castLE (Nat.le_add_right n 0)) (Fin.castLE (Nat.le_add_right n 0)) =
        (id : (Fin n × Fin n) → _) := by funext ⟨x,y⟩;rfl
    dsimp only
    rw [hmap,List.map_id]
    rfl
  | succ r ih =>
    let f := Fin.castLE (Nat.le_add_right n r)
    have hmap : es.map (Prod.map (Fin.castLE (Nat.le_add_right n (r+1)))
        (Fin.castLE (Nat.le_add_right n (r+1)))) =
        (es.map (Prod.map f f)).map (Prod.map Fin.castSucc Fin.castSucc) := by
      rw [List.map_map];rfl
    dsimp only
    rw [hmap]
    change C_list (f a).castSucc (f b).castSucc (f c).castSucc (f d).castSucc _ _ = _
    rw [C_list_deg0,if_pos (by omega),show k+2*(r+1)-2 = k+2*r by omega]
    exact ih

lemma C_list_emb_pad {n m : ℕ} (f : Fin n ↪ Fin m) (a b c d : Fin n)
    (es : List (Fin n × Fin n)) (k : ℕ) :
    C_list (f a) (f b) (f c) (f d) (es.map (Prod.map f f)) (k + 2 * (m - n)) =
      C_list a b c d es k := by
  have hnm : n ≤ m := by simpa using Fintype.card_le_of_injective f f.injective
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hnm
  let g := Fin.castLE (Nat.le_add_right n r)
  have hg : Function.Injective g := fun _ _ he => Fin.ext (congrArg (Fin.val : Fin (n+r) → ℕ) he)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair g f hg f.injective
  have hmap : es.map (Prod.map f f) = (es.map (Prod.map g g)).map (Prod.map σ σ) := by
    rw [List.map_map]
    refine List.map_congr_left ?_
    rintro ⟨x,y⟩ _
    exact Prod.ext (hσ x).symm (hσ y).symm
  rw [hmap,← hσ a,← hσ b,← hσ c,← hσ d,Nat.add_sub_cancel_left,C_list_equiv]
  exact pad_standard a b c d es k r

lemma CE_map_emb {n m : ℕ} (f : Fin n ↪ Fin m) (es : List (Fin n × Fin n)) (x y : Fin n)
    (h : CE x y (listEd es)) :
    CE (f x) (f y) (listEd (es.map (Prod.map f f))) := by
  apply SimpleGraph.ConnectedComponent.exact
  refine walk_const (fun v : Fin n => (spanningGraph (listEd (es.map (Prod.map f f)))).connectedComponentMk (f v))
    (fun u v hm => ?_) h
  apply SimpleGraph.ConnectedComponent.sound
  apply mem_conn
  simp only [listEd, List.mem_toFinset, List.mem_map] at hm ⊢
  obtain ⟨p, hp, hpuv⟩ := hm
  refine ⟨(f p.1, f p.2), ⟨p, hp, rfl⟩, ?_⟩
  rcases Sym2.eq_iff.mp hpuv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Sym2.eq_swap

lemma degInList_map_emb {n m : ℕ} (f : Fin n ↪ Fin m) (es : List (Fin n × Fin n)) (y : Fin m) :
    degInList y (es.map (Prod.map f f)) =
      if h : ∃ x : Fin n, f x = y then degInList (Classical.choose h) es else 0 := by
  unfold degInList
  rw [List.countP_map]
  split_ifs with h
  · have hx := Classical.choose_spec h
    congr 1; funext e
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,decide_eq_true_eq]
    change (f e.1 = y ∨ f e.2 = y) ↔ _
    exact or_congr (show f e.1 = y ↔ e.1 = Classical.choose h from
      ⟨fun hh => f.injective (hh.trans hx.symm),fun hh => (congrArg f hh).trans hx⟩)
      (show f e.2 = y ↔ e.2 = Classical.choose h from
      ⟨fun hh => f.injective (hh.trans hx.symm),fun hh => (congrArg f hh).trans hx⟩)
  · rw [List.countP_eq_zero]
    intro e _
    simp only [Function.comp_apply, decide_eq_true_eq, not_or]
    exact ⟨fun he => h ⟨e.1, he⟩, fun he => h ⟨e.2, he⟩⟩

-- Helper to move an unmarked vertex `v : Fin (n' + 1)` to `Fin.last n'` via `Equiv.swap v (Fin.last n')`.
lemma lift_edges_not_incident {n' : ℕ} (es : List (Fin (n' + 1) × Fin (n' + 1)))
    (h : ∀ e ∈ es, e.1 ≠ Fin.last n' ∧ e.2 ≠ Fin.last n') :
    ∃ es' : List (Fin n' × Fin n'),
      es'.length = es.length ∧
      es = es'.map (Prod.map Fin.castSucc Fin.castSucc) := by
  induction es with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    have hp := h (u, v) List.mem_cons_self
    have hu : u.val < n' := by
      have hne : u ≠ Fin.last n' := hp.1
      have hn : u.val ≠ n' := fun i => hne (Fin.ext i)
      omega
    have hv : v.val < n' := by
      have hne : v ≠ Fin.last n' := hp.2
      have hn : v.val ≠ n' := fun i => hne (Fin.ext i)
      omega
    obtain ⟨rest', hlen, hrest⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    refine ⟨(⟨u.val, hu⟩, ⟨v.val, hv⟩) :: rest', by simp [hlen], ?_⟩
    simp only [List.map_cons, Prod.map_apply, ← hrest]
    rfl

-- Helper to extract all edges incident to `v` (assuming no loops).
lemma split_incident {n : ℕ} (v : Fin n) (es : List (Fin n × Fin n))
    (hnl : ∀ e ∈ es, e.1 ≠ e.2) :
    ∃ (nbrs : List (Fin n)) (rest : List (Fin n × Fin n)),
      nbrs.length = degInList v es ∧
      (∀ w ∈ nbrs, w ≠ v) ∧
      (∀ e ∈ rest, e.1 ≠ v ∧ e.2 ≠ v) ∧
      (es.map toSym2).Perm (((nbrs.map fun w => (v, w)) ++ rest).map toSym2) := by
  induction es with
  | nil => exact ⟨[], [], rfl, by simp, by simp, List.Perm.refl _⟩
  | cons e rest ih =>
    rcases e with ⟨x, y⟩
    have hxy : x ≠ y := hnl (x, y) List.mem_cons_self
    obtain ⟨nbrs, rest', hlen, hnw, hnr, hperm⟩ := ih (fun p hp => hnl p (List.mem_cons_of_mem _ hp))
    by_cases hxv : x = v
    · subst hxv
      refine ⟨y :: nbrs, rest', ?_, ?_, hnr, ?_⟩
      · simp [degInList, hlen]
      · intro w hw; rcases List.mem_cons.mp hw with rfl | hw
        · exact hxy.symm
        · exact hnw w hw
      · simpa [toSym2] using hperm.cons s(x, y)
    · by_cases hyv : y = v
      · subst hyv
        refine ⟨x :: nbrs, rest', ?_, ?_, hnr, ?_⟩
        · simp [degInList, hlen]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw
          · exact hxy
          · exact hnw w hw
        · have hsw : toSym2 (x, y) = toSym2 (y, x) := Sym2.eq_swap
          simp only [List.map_cons,List.cons_append,hsw]
          exact hperm.cons _
      · refine ⟨nbrs, (x, y) :: rest', ?_, hnw, ?_, ?_⟩
        · simp [degInList, hxv, hyv, hlen]
        · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hxv, hyv⟩
          · exact hnr p hp
        · have hp1 := hperm.cons (toSym2 (x, y))
          have hp2 : (toSym2 (x, y) :: ((nbrs.map fun w => (v, w)) ++ rest').map toSym2).Perm
              (((nbrs.map fun w => (v, w)) ++ (x, y) :: rest').map toSym2) := by
            simp only [List.map_append, List.map_cons]
            exact List.perm_middle.symm
          exact hp1.trans hp2

lemma NoTermPar_of_sublist_perm {n : ℕ} {a b c d : Fin n}
    {es₁ es₂ : List (Fin n × Fin n)} (h : NoTermPar a b c d es₁)
    (hp : (es₂.map toSym2).Sublist (es₁.map toSym2) ∨ (es₁.map toSym2).Perm (es₂.map toSym2)) :
    NoTermPar a b c d es₂ := by
  -- Use count of any terminal-terminal non-loop `Sym2` edge is ≤ 1!
  have hiff : ∀ es : List (Fin n × Fin n), NoTermPar a b c d es ↔
      ∀ x y : Fin n, x ≠ y → IsTerm a b c d x → IsTerm a b c d y →
        (es.map toSym2).count s(x, y) ≤ 1 := by
    intro es
    constructor
    · intro hnt x y hxy hx hy
      by_contra hgt
      have hge2 : 2 ≤ (es.map toSym2).count s(x, y) := by omega
      -- Find two distinct indices with `toSym2 es[i] = s(x, y)`
      have hex : ∀ l : List (Sym2 (Fin n)), 2 ≤ l.count s(x, y) →
          ∃ i j, ∃ hi : i < l.length, ∃ hj : j < l.length, i ≠ j ∧ l[i] = s(x, y) ∧ l[j] = s(x, y) := by
        intro l
        induction l with
        | nil => intro h0; simp at h0
        | cons z tl ihl =>
          intro h2
          by_cases hz : z = s(x, y)
          · subst hz
            rw [List.count_cons_self] at h2
            have hmem : s(x, y) ∈ tl := List.count_pos_iff.mp (by omega)
            obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
            exact ⟨0, j + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hj, by omega, rfl, hjeq⟩
          · rw [List.count_cons_of_ne hz] at h2
            obtain ⟨i, j, hi, hj, hne, hei, hej⟩ := ihl h2
            exact ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, by omega, hei, hej⟩
      obtain ⟨i, j, hi, hj, hne, hei, hej⟩ := hex (es.map toSym2) hge2
      simp only [List.length_map, List.getElem_map, toSym2] at hi hj hei hej
      have hterm : IsTerm a b c d (es[i]).1 ∧ IsTerm a b c d (es[i]).2 ∧ (es[i]).1 ≠ (es[i]).2 := by
        rcases Sym2.eq_iff.mp hei with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ hx, h2 ▸ hy, h1 ▸ h2 ▸ hxy⟩
        · exact ⟨h1 ▸ hy, h2 ▸ hx, h1 ▸ h2 ▸ hxy.symm⟩
      exact hterm.2.2 (hnt i j hi hj hne (hei.trans hej.symm) hterm.1 hterm.2.1)
    · intro hcnt i j hi hj hne heq h1 h2
      by_contra hne_uv
      have hge2 : 2 ≤ (es.map toSym2).count s((es[i]).1, (es[i]).2) := by
        -- Indices `i ≠ j` both equal `s((es[i]).1, (es[i]).2)`
        have hsub : ∀ (l : List (Sym2 (Fin n))) (a0 b0 : ℕ) (ha0 : a0 < l.length) (hb0 : b0 < l.length),
            a0 ≠ b0 → l[a0] = l[b0] → 2 ≤ l.count l[a0] := by
          intro l
          induction l with
          | nil => intro _ _ ha0; exact absurd ha0 (Nat.not_lt_zero _)
          | cons z tl ihl =>
            intro a0 b0 ha0 hb0 hab0 heq0
            cases a0 with
            | zero =>
              cases b0 with
              | zero => exact absurd rfl hab0
              | succ b1 =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq0 ⊢
                rw [List.count_cons_self]
                have hm : z ∈ tl := heq0 ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hb0)
                have hp := List.count_pos_iff.mpr hm
                omega
            | succ a1 =>
              cases b0 with
              | zero =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq0 ⊢
                rw [heq0, List.count_cons_self]
                have hm : z ∈ tl := heq0 ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ ha0)
                have hp := List.count_pos_iff.mpr hm
                omega
              | succ b1 =>
                simp only [List.getElem_cons_succ] at heq0 ⊢
                have htl := ihl a1 b1 (Nat.lt_of_succ_lt_succ ha0) (Nat.lt_of_succ_lt_succ hb0) (by omega) heq0
                have ha1 : a1 < tl.length := Nat.lt_of_succ_lt_succ ha0
                have hle : tl.count tl[a1] ≤ (z :: tl).count tl[a1] := by
                  rw [List.count_cons]; omega
                omega
        have := hsub (es.map toSym2) i j (by simpa using hi) (by simpa using hj) hne (by simpa [toSym2] using heq)
        simpa [toSym2] using this
      have := hcnt (es[i]).1 (es[i]).2 hne_uv h1 h2
      omega
  rw [hiff] at h ⊢
  intro x y hxy hx hy
  rcases hp with hsub | hperm
  · exact le_trans (hsub.count_le _) (h x y hxy hx hy)
  · rw [← hperm.count_eq]; exact h x y hxy hx hy

end RC.Hub.Seven
