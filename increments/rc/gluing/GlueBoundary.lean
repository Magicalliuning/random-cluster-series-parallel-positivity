import Graph
import Rank

/-!
Reachability and exterior replacement adapted from @0thomas, R2,
Left to Solve #351913, Git blob 1c5de3e722083e64ee2c92fb4b964fe62477c7d6.
The boundary below may have any size.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace RC.Glue
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Rank
variable {V : Type*}

-- The three reachability lemmas are adapted from @0thomas, reduction R2 #351913.
lemma conn_equiv {K : Finset (Sym2 V)} {a b : V} (h : connectivityEvent a b K) (x : V) :
    connectivityEvent x a K ↔ connectivityEvent x b K :=
  ⟨fun hc => SimpleGraph.Reachable.trans hc h,
   fun hc => SimpleGraph.Reachable.trans hc (SimpleGraph.Reachable.symm h)⟩

section
variable [DecidableEq V]
lemma meets_end {K : Finset (Sym2 V)} {a b u v : V} (hn : ¬ connectivityEvent a b K)
    (h : connectivityEvent a b (insert s(u,v) K)) :
    connectivityEvent a u K ∨ connectivityEvent a v K := by
  by_contra! hne
  have he := walk_const (fun t => connectivityEvent a t K) (by
    intro x y he
    rcases mem_insert.mp he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hne.1,hne.2]
    · exact propext (conn_equiv (mem_conn he) a)) h
  exact hn (he.mp SimpleGraph.Reachable.rfl)

lemma conn_add_edge (H : Finset (Sym2 V)) (a b u v : V) :
    connectivityEvent a b (insert s(u,v) H) ↔
      connectivityEvent a b H ∨
      connectivityEvent a u H ∧ connectivityEvent b v H ∨
      connectivityEvent a v H ∧ connectivityEvent b u H := by
  constructor
  · intro h
    by_cases hn : connectivityEvent a b H
    · exact Or.inl hn
    have hn' : ¬ connectivityEvent b a H := fun he => hn (SimpleGraph.Reachable.symm he)
    have h₁ := meets_end hn h
    have h₂ := meets_end hn' (SimpleGraph.Reachable.symm h)
    rcases h₁ with ha | ha <;> rcases h₂ with hb | hb
    · exact (hn (SimpleGraph.Reachable.trans ha (SimpleGraph.Reachable.symm hb))).elim
    · exact Or.inr (Or.inl ⟨ha,hb⟩)
    · exact Or.inr (Or.inr ⟨ha,hb⟩)
    · exact (hn (SimpleGraph.Reachable.trans ha (SimpleGraph.Reachable.symm hb))).elim
  · have hs : H ⊆ insert s(u,v) H := subset_insert _ _
    have hu := mem_conn (show s(u,v) ∈ insert s(u,v) H from mem_insert_self _ _)
    rintro (h | ⟨ha,hb⟩ | ⟨ha,hb⟩)
    · exact inc_conn hs h
    · exact SimpleGraph.Reachable.trans (inc_conn hs ha)
        (SimpleGraph.Reachable.trans hu (SimpleGraph.Reachable.symm (inc_conn hs hb)))
    · exact SimpleGraph.Reachable.trans (inc_conn hs ha)
        (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hu)
          (SimpleGraph.Reachable.symm (inc_conn hs hb)))

end

section
variable [Finite V] [DecidableEq V]
/-- Replacing a subgraph by another with the same partition on the
exposed vertices preserves every exterior query. The change in component
count is independent of every edge added on the exterior. -/
lemma exterior_replace (O : Finset V) (A I B : Finset (Sym2 V))
    (h : ∀ x ∈ O, ∀ y ∈ O, CE x y A ↔ CE x y I)
    (hb : ∀ x y, s(x,y) ∈ B → x ∈ O ∧ y ∈ O) :
    CC (A ∪ B) + CC I = CC (I ∪ B) + CC A ∧
    ∀ x ∈ O, ∀ y ∈ O, CE x y (A ∪ B) ↔ CE x y (I ∪ B) := by
  induction B using Finset.induction_on with
  | empty => rw [union_empty,union_empty,add_comm]; exact ⟨rfl,h⟩
  | @insert e B _ ih =>
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu,hv⟩ := hb u v (mem_insert_self _ _)
      obtain ⟨hk,he⟩ := ih (fun x y hx => hb x y (mem_insert_of_mem hx))
      rw [union_insert,union_insert]
      constructor
      · have h₀ := count_insert (A ∪ B) u v
        have h₁ := count_insert (I ∪ B) u v
        rw [he u hu v hv] at h₀
        omega
      · intro x hx y hy
        rw [conn_add_edge,conn_add_edge,he x hx y hy,he x hx u hu,he y hy v hv,
          he x hx v hv,he y hy u hu]

omit [Finite V] in
lemma boundary_only (O T : Finset V) (A : Finset (Sym2 V))
    (ha : ∀ x y, s(x,y) ∈ A → x ∈ O → x ∈ T)
    {x y : V} (hx : x ∈ O) (hy : y ∈ O) (hne : x ≠ y) (h : CE x y A) :
    x ∈ T ∧ y ∈ T := by
  have hg (u v : V) (hu : u ∈ O) (hn : u ≠ v) (hw : CE u v A) : u ∈ T := by
    by_contra ht
    apply hn
    have hh : (u = u) = (v = u) := walk_const (fun t => t = u) (by
      intro i j hi
      have h₁ : i ≠ u := fun h' => ht (h' ▸ ha i j hi (h'.symm ▸ hu))
      have h₂ : j ≠ u := fun h' => ht (h' ▸ ha j i (Sym2.eq_swap ▸ hi) (h'.symm ▸ hu))
      simp [h₁,h₂]) hw
    exact (hh.mp rfl).symm
  exact ⟨hg x y hx hne h,hg y x hy (Ne.symm hne) (SimpleGraph.Reachable.symm h)⟩
end

def Inside (L : Finset V) (A : Cfg V) := ∀ x y, s(x,y) ∈ A → x ∈ L ∧ y ∈ L

lemma Inside.weaken {L L' : Finset V} {A A' : Cfg V} (h : Inside L A)
    (hL : L ⊆ L') (hA : A' ⊆ A) : Inside L' A' := by
  intro u v he
  exact ⟨hL (h u v (hA he)).1,hL (h u v (hA he)).2⟩

/-- Encode the boundary partition by all pairs connected in the piece.
Reflexive pairs may occur. They do not change the component count. -/
def clip (D : Finset V) (A : Cfg V) : Cfg V :=
  ((D ×ˢ D).filter fun z => CE z.1 z.2 A).image (fun z => s(z.1,z.2))

lemma clip_mem {D : Finset V} {A : Cfg V} {x y : V} :
    s(x,y) ∈ clip D A ↔ x ∈ D ∧ y ∈ D ∧ CE x y A := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,h',he⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h'
    obtain ⟨hu,hv⟩ := mem_product.mp h₁
    change s(u,v) = s(x,y) at he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hu,hv,h₂⟩
    · exact ⟨hv,hu,h₂.symm⟩
  · rintro ⟨hx,hy,h⟩
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩,rfl⟩

lemma clip_inside (D : Finset V) (A : Cfg V) : Inside D (clip D A) :=
  fun _ _ h => ⟨(clip_mem.mp h).1,(clip_mem.mp h).2.1⟩

lemma clip_sound {D : Finset V} {A : Cfg V} {x y : V} (h : CE x y (clip D A)) :
    CE x y A := by
  apply SimpleGraph.ConnectedComponent.exact
  apply walk_const (spanningGraph A).connectedComponentMk _ h
  exact fun _ _ he => SimpleGraph.ConnectedComponent.sound (clip_mem.mp he).2.2

lemma exposed {L R : Finset V} {A : Cfg V} (ha : Inside L A)
    {D : Finset V} (hd : L ∩ R ⊆ D) :
    ∀ x ∈ R, ∀ y ∈ R, CE x y A ↔ CE x y (clip D A) := by
  intro x hx y hy
  refine ⟨fun h => ?_,clip_sound⟩
  by_cases hxy : x = y
  · subst y; exact SimpleGraph.Reachable.rfl
  obtain ⟨h₁,h₂⟩ := boundary_only R D A
    (fun u v he hu => hd (mem_inter.mpr ⟨(ha _ _ he).1,hu⟩)) hx hy hxy h
  exact mem_conn (clip_mem.mpr ⟨h₁,h₂,h⟩)

variable [Fintype V]

/-- The exact component correction and the recovered partition on
the exposed set. L and R need not cover isolated vertices. -/
theorem boundary_formula {L R : Finset V} {A B : Cfg V}
    (ha : Inside L A) (hb : Inside R B) :
    let D := L ∩ R
    let U := clip D A
    let W := clip D B
    CC (A ∪ B) + CC U + CC W = CC (U ∪ W) + CC A + CC B ∧
    ∀ x ∈ D, ∀ y ∈ D, CE x y (A ∪ B) ↔ CE x y (U ∪ W) := by
  intro D U W
  obtain ⟨h₀,h₁⟩ := exterior_replace R A U B (exposed ha (Subset.refl _)) hb
  have hi : Inside L U := (clip_inside D A).weaken inter_subset_left (Subset.refl _)
  have he : R ∩ L ⊆ D := by rw [inter_comm]
  obtain ⟨h₂,h₃⟩ := exterior_replace L B W U (exposed hb he) hi
  rw [union_comm B,union_comm W] at h₂ h₃
  refine ⟨by omega,?_⟩
  intro x hx y hy
  exact (h₁ x (mem_inter.mp hx).2 y (mem_inter.mp hy).2).trans
    (h₃ x (mem_inter.mp hx).1 y (mem_inter.mp hy).1)

/-- The additive correction to the negative component count. -/
def correction (U W : Cfg V) : ℝ :=
  (CC U : ℝ) + CC W - CC (U ∪ W)

theorem correction_exact {L R : Finset V} {A B : Cfg V}
    (ha : Inside L A) (hb : Inside R B) :
    -(CC (A ∪ B) : ℝ) =
      correction (clip (L ∩ R) A) (clip (L ∩ R) B) + -(CC A : ℝ) + -(CC B : ℝ) := by
  let U := clip (L ∩ R) A
  let W := clip (L ∩ R) B
  have h : (CC (A ∪ B) : ℝ) + CC U + CC W = CC (U ∪ W) + (CC A : ℝ) + CC B := by
    exact_mod_cast (boundary_formula ha hb).1
  change _ = correction U W + _ + _
  unfold correction
  linarith

end RC.Glue
