import HubOrdered

/-!
When both exterior pairs connect without ordered witnesses, one
child is pivotal and the other has the same obstruction.
The right child is read in reverse order.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming connectivityEvent → CE
namespace RC.Ordered
open RC.Mirror (Conf Mode active hit hit_nn jump jump_nn jump_kill)
open RC.Bridge (left right link halves join full hit_l hit_r)
universe u
variable {V W : Type u} {A F : Conf V} {B H : Conf W}

lemma full_sub {c d : V × W} (ha : F ⊆ A) (hb : H ⊆ B) : full F H c d ⊆ full A B c d :=
  insert_subset_insert _ (insert_subset_insert _
    (union_subset_union (map_subset_map.mpr ha) (map_subset_map.mpr hb)))

lemma inside_link {P : V ⊕ W → Prop} {F : Conf (V ⊕ W)} {e : V × W}
    (hf : Inside F P) (hu : P (.inl e.1)) (hv : P (.inr e.2)) :
    Inside (insert (link e) F) P := by
  intro i hi x hx
  rcases mem_insert.mp hi with rfl|hi
  · change x ∈ s(Sum.inl e.1,Sum.inr e.2) at hx
    rcases Sym2.mem_iff.mp hx with h|h
    · exact h ▸ hu
    · exact h ▸ hv
  exact hf i hi x hx

lemma full_inside {U : V → Prop} {T : W → Prop} {c d : V × W}
    (h₁ : Inside A U) (h₂ : Inside B T)
    (hc : U c.1) (hd : U d.1) (hc' : T c.2) (hd' : T d.2) :
    Inside (full A B c d) (Sum.elim U T) :=
  inside_link (P := Sum.elim U T) (e := d)
    (inside_link (P := Sum.elim U T) (e := c)
      (by
        intro i hi
        rcases mem_union.mp hi with h|h
        · exact inside_map h₁ Function.Embedding.inl (Sum.elim U T) (fun _ t => t) i h
        · exact inside_map h₂ Function.Embedding.inr (Sum.elim U T) (fun _ t => t) i h) hc hc') hd hd'

lemma hit_of {a b : V} (h : CE a b A) : hit a b A = 1 := if_pos h
lemma miss_of {a b : V} (h : ¬ CE a b A) : hit a b A = 0 := if_neg h

lemma jump_binary (a b c d : V) (K : Conf V) :
    jump a b c d K = 0 ∨ jump a b c d K = 1 := by
  by_cases h : CE c d K
  · have hp := RC.Rank.inc_conn (subset_insert s(a,b) K) h
    simp [jump,hit,RC.Mirror.put,h,hp]
  by_cases hp : CE c d (RC.Mirror.put a b K) <;> simp [jump,hit,h,hp]

variable [Fintype V] [Fintype W] {a b : V} {i j : W} {c d : V × W}
    {r : Order V} {s : Order W}

lemma routed_r (hA : CE c.1 d.1 A) (hB : jump i j c.2 d.2 B = 1) :
    CE (.inr i) (.inr j) (full A B c d) := by
  by_contra h
  have hh := hit_r .both A B i j c d
  simp only [join,active,miss_of h,hit_of hA,hB] at hh
  linarith only [hh,hit_nn i j B]

lemma routed_l (hA : jump a b c.1 d.1 A = 1) (hB : CE c.2 d.2 B) :
    CE (.inl a) (.inl b) (full A B c d) := by
  by_contra h
  have hh := hit_l .both A B a b c d
  simp only [join,active,miss_of h,hit_of hB,hA] at hh
  linarith only [hh,hit_nn a b A]

theorem earlier_l (hA : Earlier r a b c.1 d.1 A) (hB : jump i j c.2 d.2 B = 1) :
    Earlier (lay r s) (.inl a) (.inl b) (.inr i) (.inr j) (full A B c d) := by
  obtain ⟨U,T,hu,⟨hc,hd,F,hf,hy,ht⟩,hlt⟩ := hA
  have hs : A.map left ⊆ full A B c d := subset_union_left.trans (join_sub A B c d .both)
  refine ⟨Sum.elim U (fun _ => False),Sum.elim T (fun _ => True),
    route_map hu Function.Embedding.inl hs _ (fun _ h => h),
    ⟨trivial,trivial,full F B c d,full_sub hf (Subset.refl _),routed_r hy hB,
      full_inside ht (fun _ _ _ _ => trivial) hc hd trivial trivial⟩,?_⟩
  intro x y
  cases x <;> cases y <;> simp [lay,precedes]
  exact hlt _ _

theorem earlier_r (hA : jump a b c.1 d.1 A = 1) (hB : Earlier s i j c.2 d.2 B) :
    Earlier (lay r s) (.inl a) (.inl b) (.inr i) (.inr j) (full A B c d) := by
  obtain ⟨U,T,hu,⟨hc,hd,F,hf,hy,ht⟩,hlt⟩ := hB
  have hs : B.map right ⊆ full A B c d := subset_union_right.trans (join_sub A B c d .both)
  refine ⟨Sum.elim (fun _ => True) T,Sum.elim (fun _ => False) U,
    ⟨trivial,trivial,full A F c d,full_sub (Subset.refl _) hf,routed_l hA hy,
      full_inside (fun _ _ _ _ => trivial) ht trivial trivial hc hd⟩,
    route_map hu Function.Embedding.inr hs _ (fun _ h => h),?_⟩
  intro x y
  cases x <;> cases y <;> simp [lay,precedes]
  exact fun h k => hlt _ _ k h

theorem obstruction {m : Mode}
    (hh : Clash (lay r s) (.inl a) (.inl b) (.inr i) (.inr j) (join m A B c d)) :
    m = .both ∧ ((Clash r a b c.1 d.1 A ∧ jump i j c.2 d.2 B = 1) ∨
      (jump a b c.1 d.1 A = 1 ∧ Clash s i j c.2 d.2 B)) := by
  obtain ⟨hl,hr,hn⟩ := hh
  have el := hit_l m A B a b c d
  have er := hit_r m A B i j c d
  rw [hit_of hl] at el
  rw [hit_of hr] at er
  by_cases h1 : CE a b A
  · have h2 : ¬ CE i j B := fun hy => hn (local_both r s c d m h1 hy)
    rw [miss_of h2] at er
    have hm : m = .both := by
      cases m <;> first | rfl | simp [active] at er
    subst m
    have hp : jump i j c.2 d.2 B = 1 := (jump_binary _ _ _ _ _).resolve_left
      (by intro hj;rw [hj,mul_zero,zero_mul,add_zero] at er;exact one_ne_zero er)
    have hs : CE c.1 d.1 A := by
      by_contra h
      rw [miss_of h,mul_zero,add_zero] at er
      exact one_ne_zero er
    exact ⟨rfl,Or.inl ⟨⟨h1,hs,fun h => hn (earlier_l h hp)⟩,hp⟩⟩
  rw [miss_of h1] at el
  have hm : m = .both := by
    cases m <;> first | rfl | simp [active] at el
  subst m
  have hp : jump a b c.1 d.1 A = 1 := (jump_binary _ _ _ _ _).resolve_left
    (by intro hj;rw [hj,mul_zero,zero_mul,add_zero] at el;exact one_ne_zero el)
  have hs : CE c.2 d.2 B := by
    by_contra h
    rw [miss_of h,mul_zero,add_zero] at el
    exact one_ne_zero el
  have he : CE i j B := by
    by_contra h
    have hz := jump_kill a b c.1 d.1 A
    rw [hp,mul_one] at hz
    rw [miss_of h,hz,mul_zero,add_zero] at er
    exact one_ne_zero er
  exact ⟨rfl,Or.inr ⟨hp,he,hs,fun h => hn (earlier_r hp h)⟩⟩

end RC.Ordered
