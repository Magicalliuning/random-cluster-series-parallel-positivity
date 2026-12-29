import SwitchStar

/-!
A finite evaluator with one-sided edge restrictions. Adapted from @0thomas,
rank_scan, reduction R2 (#351913, blob 1c5de3e722083e64ee2c92fb4b964fe62477c7d6).
All evaluations in this module and its applications are by kernel reduction.
-/
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Switch
open RC.Rank

variable {n : ℕ}

def updateLabel (p : Fin n → ℕ) (e : Port (Fin n)) (i : Fin n) :=
  if p i = p e.1 then p e.2 else p i

def gain (p : Fin n → ℕ) (e : Port (Fin n)) :=
  if p e.1 = p e.2 then 0 else 1

def endValue (x y : Port (Fin n)) (m : ℕ) (r b : Fin n → ℕ) (t : ℕ) : ℤ :=
  if t = m then
    ((if r x.1 = r x.2 then 1 else 0) - (if b x.1 = b x.2 then 1 else 0)) *
    ((if r y.1 = r y.2 then 1 else 0) - (if b y.1 = b y.2 then 1 else 0))
  else 0

def countStep (allow : Sym2 (Fin n) → Bool) (e : Port (Fin n))
    (g : (Fin n → ℕ) → (Fin n → ℕ) → ℕ → ℤ) (r b : Fin n → ℕ) (t : ℕ) : ℤ :=
  g r (updateLabel b e) (t + gain b e) +
    if allow (edge e) then g (updateLabel r e) b (t + gain r e) else 0

def countList (es : List (Port (Fin n))) (x y : Port (Fin n)) (allow : Sym2 (Fin n) → Bool) :=
  es.foldr (countStep allow) (endValue x y es.length) Fin.val Fin.val 0

noncomputable section
def scanValue (x y : Port (Fin n)) (m : ℕ) (R B : Edges (Fin n)) : ℤ :=
  if 2*n - (componentCount R + componentCount B) = m then sign R B x y else 0

lemma labels_update (p : Fin n → ℕ) (e : Port (Fin n)) (H : Edges (Fin n))
    (hp : ∀ i j, connectivityEvent i j H ↔ p i = p j) :
    ∀ i j, connectivityEvent i j (insert (edge e) H) ↔ updateLabel p e i = updateLabel p e j := by
  intro i j
  simp only [updateLabel,edge,conn_add_edge,hp]
  split_ifs <;> grind

lemma labels_empty (i j : Fin n) : connectivityEvent i j ∅ ↔ i.val = j.val := by
  constructor
  · exact fun h => congrArg Fin.val (walk_const id (by simp) h)
  · intro h
    rw [Fin.ext h]
    exact SimpleGraph.Reachable.rfl

lemma count_bound (R : Edges (Fin n)) : componentCount R ≤ n := by
  simpa [k_empty] using count_anti (empty_subset R)

lemma scan_correct (x y : Port (Fin n)) (m : ℕ) (allow : Sym2 (Fin n) → Bool)
    (es : List (Port (Fin n))) (hn : (es.map edge).Nodup)
    (R B : Edges (Fin n)) (r b : Fin n → ℕ)
    (hr : ∀ i j, connectivityEvent i j R ↔ r i = r j)
    (hb : ∀ i j, connectivityEvent i j B ↔ b i = b j) :
    let K := (es.map edge).toFinset
    (∑ A ∈ K.powerset, if ∀ e ∈ A, allow e = true
      then scanValue x y m (R ∪ A) (B ∪ (K \ A)) else 0) =
      es.foldr (countStep allow) (endValue x y m) r b (2*n - (componentCount R + componentCount B)) := by
  induction es generalizing R B r b with
  | nil => simp [scanValue,sign,bit,endValue,hr,hb]
  | cons e es ih =>
    intro H
    have hi := List.nodup_cons.mp (show (edge e :: es.map edge).Nodup from hn)
    let K := (es.map edge).toFinset
    have he : edge e ∉ K := fun h => hi.1 (List.mem_toFinset.mp h)
    have hk : H = insert (edge e) K := List.toFinset_cons
    have h₁ := count_insert R e.1 e.2
    have h₂ := count_insert B e.1 e.2
    simp only [hr] at h₁
    simp only [hb] at h₂
    have rt : 2*n - (componentCount (insert (edge e) R) + componentCount B) =
        2*n - (componentCount R + componentCount B) + gain r e := by
      have := count_bound R
      have := count_bound B
      dsimp only [edge,gain]
      omega
    have bt : 2*n - (componentCount R + componentCount (insert (edge e) B)) =
        2*n - (componentCount R + componentCount B) + gain b e := by
      have := count_bound R
      have := count_bound B
      dsimp only [edge,gain]
      omega
    have cr := ih hi.2 (insert (edge e) R) B (updateLabel r e) b (labels_update _ _ _ hr) hb
    have cb := ih hi.2 R (insert (edge e) B) r (updateLabel b e) hr (labels_update _ _ _ hb)
    dsimp only at cr cb
    rw [rt] at cr
    rw [bt] at cb
    rw [hk,split_at he (fun A C => if ∀ f ∈ A, allow f = true
      then scanValue x y m (R ∪ A) (B ∪ C) else 0),List.foldr_cons,countStep,
      ← cr,← cb,sum_add_distrib]
    cases hh : allow (edge e) <;> simp [hh,union_insert,insert_union,K]

def restricted (H : Edges (Fin n)) (x y : Port (Fin n)) (allow : Sym2 (Fin n) → Bool) : ℤ :=
  ∑ F ∈ H.powerset, if ∀ e ∈ F, allow e = true then raw x y F (H \ F) else 0

theorem restricted_eq (es : List (Port (Fin n))) (hn : (es.map edge).Nodup)
    (x y : Port (Fin n)) (allow : Sym2 (Fin n) → Bool) :
    restricted (es.map edge).toFinset x y allow = countList es x y allow := by
  have h := scan_correct x y es.length allow es hn ∅ ∅ Fin.val Fin.val labels_empty labels_empty
  simp only [empty_union,k_empty,Nat.card_fin,two_mul,Nat.sub_self] at h
  rw [countList,← h,restricted]
  refine sum_congr rfl fun F hF => ?_
  let K := (es.map edge).toFinset
  have hs : (K \ F).card + F.card = K.card := card_sdiff_add_card_eq_card (mem_powerset.mp hF)
  have hk : K.card = es.length := by rw [List.toFinset_card_of_nodup hn,List.length_map]
  have h₁ := rank_le F
  have h₂ := rank_le (K \ F)
  have h₃ := count_bound F
  have h₄ := count_bound (K \ F)
  rw [Nat.card_fin] at h₁ h₂
  have hiff : Forest F ∧ Forest (K \ F) ↔
      2*n - (componentCount F + componentCount (K \ F)) = es.length := by
    simp only [Forest,Nat.card_fin]
    omega
  simp only [raw,scanValue,hiff,K]

theorem coeff_count (es : List (Port (Fin n))) (hn : (es.map edge).Nodup)
    (x y : Port (Fin n)) :
    coeff (es.map edge).toFinset x y = countList es x y (fun _ => true) := by
  rw [← restricted_eq _ hn]
  simp [restricted,coeff]

end
end RC.Switch
