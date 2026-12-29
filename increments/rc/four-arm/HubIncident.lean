import HubBackground
import HubForms

/-!
A direct induction for the strengthened incident comparison used in
the four-arm certificate. The mathematical argument is Lijia Liu's
split-root argument (Corollaries 2–3 in the reports at Zenodo 25419275).
We retain a fixed background I and reuse @0thomas's pin_mono,
no_exit and mix_aligned from R2. No disjoint response sign is used.
-/

noncomputable section
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

abbrev Ed (V : Type*) := Finset (Sym2 V)
abbrev Event (V : Type*) := Ed V → Prop
variable {V : Type*} [Finite V] [DecidableEq V]

def μ (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (I : Ed V) (X : Event V) : ℝ :=
  ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i

def Z (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (I : Ed V) :=
  μ E z q I (fun _ => True)

lemma mass_insert (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (I : Ed V)
    (X : Event V) {e : Sym2 V} (he : e ∉ E) :
    μ (insert e E) z q I X = μ E z q I X + z e * μ E z q (insert e I) X := by
  unfold μ
  rw [edge_sum_insert E z (fun A => if X (I ∪ A) then q^CC (I ∪ A) else 0) he]
  simp only [union_insert,insert_union]

lemma tilt (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (I : Ed V) (a b : V) :
    q * Z E z q (insert s(a,b) I) = Z E z q I - (1-q)*μ E z q I (CE a b) := by
  have h : (1-q)*μ E z q I (CE a b) = Z E z q I - q * Z E z q (insert s(a,b) I) := by
    simpa only [μ,Z,if_true,ite_mul,zero_mul] using mass_wiring E z q I a b
  linarith only [h]

lemma lifted_ratio (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Ed V) (a b u v : V) (h : CE a u I) :
    μ E z q I (CE a b) * Z E z q (insert s(a,b) (insert s(u,v) I)) ≤
      μ E z q (insert s(u,v) I) (CE a b) * Z E z q (insert s(a,b) I) := by
  apply le_of_mul_le_mul_left _ hq
  rw [mul_left_comm,tilt,mul_left_comm q,tilt]
  have h' : μ E z q I (CE a b) * Z E z q (insert s(u,v) I) ≤
      μ E z q (insert s(u,v) I) (CE a b) * Z E z q I :=
    pin_mono E z q hq hq' hz a b u v I h
  linarith only [h']

/-- Conditioning on a successful ab gives at least the ac probability
obtained from wiring ab. This formulation involves no division. -/
theorem split_root (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Ed V) (a b c : V) :
    μ E z q I (CE a b) * μ E z q (insert s(a,b) I) (CE a c) ≤
      μ E z q I (fun A => CE a b A ∧ CE a c A) * Z E z q (insert s(a,b) I) := by
  induction E using Finset.strongInductionOn generalizing I with
  | _ E ih =>
    by_cases h : ∃ e ∈ E, ∃ u v, e = s(u,v) ∧ CE a u I
    · obtain ⟨e,he,u,v,rfl,hu⟩ := h
      let e := s(u,v)
      let K := E.erase e
      have hk : K ⊂ E := erase_ssubset he
      have hz' : ∀ i ∈ K, 0 ≤ z i := fun i hi => hz i (hk.1 hi)
      have h₀ := ih K hk hz' I
      have h₁ := ih K hk hz' (insert e I)
      have hx := lifted_ratio K z q hq hq' hz' I a b u v hu
      have hy : μ K z q (insert s(a,b) I) (CE a c) * Z K z q (insert s(a,b) (insert e I)) ≤
          μ K z q (insert s(a,b) (insert e I)) (CE a c) * Z K z q (insert s(a,b) I) := by
        rw [insert_comm _ e I]
        exact pin_mono K z q hq hq' hz' a c u v (insert s(a,b) I)
          (inc_conn (subset_insert _ _) hu)
      have hp (J : Ed V) : 0 < Z K z q J := (pin_pos K z q hq hz').1 J
      have ht := mix_aligned (hp _) (hp _) (hz e he) h₀ h₁ hx hy
      have he' : e ∉ K := notMem_erase _ _
      rw [show E = insert e K from (insert_erase he).symm]
      simp only [Z,mass_insert K z q _ _ he',insert_comm e s(a,b) I]
      exact ht
    by_cases hc : CE a b I
    · have he : CC (insert s(a,b) I) = CC I := by
        simpa only [if_pos hc,add_zero] using count_insert I a b
      have heq (A : Ed V) : CC (insert s(a,b) I ∪ A) = CC (I ∪ A) := by
        rw [insert_union]
        exact redundant_insert _ subset_union_left he
      have eq (A : Ed V) : CE a c (insert s(a,b) I ∪ A) ↔ CE a c (I ∪ A) :=
        (eq_count_conn (union_subset_union (subset_insert _ _) (Subset.refl A))
          (heq A).symm a c).symm
      simp only [Z,μ,inc_conn (subset_union_left (s₁ := I) (s₂ := _)) hc,eq,heq,true_and]
      exact le_of_eq (mul_comm _ _)
    · have miss (A : Ed V) (hA : A ∈ E.powerset) : ¬ CE a b (I ∪ A) :=
        fun ht => hc (no_exit I E a h (mem_powerset.mp hA) ht)
      have hX : μ E z q I (CE a b) = 0 :=
        sum_eq_zero fun A hA => by rw [if_neg (miss _ hA),zero_mul]
      have hW : μ E z q I (fun A => CE a b A ∧ CE a c A) = 0 :=
        sum_eq_zero fun A hA => by simp only [miss _ hA,false_and,if_neg (not_false),zero_mul]
      rw [hX,hW,zero_mul,zero_mul]

end RC.Hub
