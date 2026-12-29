import Mass
import FreeTransfer
noncomputable section
open Finset Real
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {a b c d : V}

omit [Fintype V] in
lemma free_neither {A : Cfg V} (h : free a b c d A) :
    neither (connectivityEvent a b) (connectivityEvent c d) A :=
  ⟨h.1,fun y => h.2 (Rank.inc_conn (subset_insert _ _) y)⟩

/-- A point mass has an exact repair into the smaller output family. -/
theorem free_repair (x : Src G a b c d) :
    let F := pair G (both (connectivityEvent a b) (connectivityEvent c d)) (free a b c d)
    ∃ y, (src G a b c d).useEdge x = F.useEdge y ∧ (src G a b c d).gain x ≤ F.gain y := by
  obtain ⟨y,h,hs⟩ := (first_choices x).1
  obtain ⟨_,hy,hx⟩ := mem_filter.mp x.2.property
  obtain ⟨hk,_,hn⟩ := mem_filter.mp y.2.property
  exact ⟨(y.1,⟨y.2.val,mem_filter.mpr ⟨hk,free_of_donor hs hx hy hn⟩⟩),h.1,h.2⟩

theorem free_fiber_power (G : SimpleGraph V) (a b c d : V) (m : Sym2 V → ℝ)
    {q r : ℝ} (hq : 0 < q) (hq' : q < 1) (hr : 1 ≤ r) (hqr : 2 ≤ (1+q)^r) :
    let A := src G a b c d
    let F := pair G (both (connectivityEvent a b) (connectivityEvent c d)) (free a b c d)
    (∑ x ∈ fiber A.useEdge m, (q * exp (-log q * A.gain x))^r) ≤
      (∑ y ∈ fiber F.useEdge m, exp (-log q * F.gain y))^r :=
  fiber_power_with G a b c d m (free a b c d) (fun h h' => free_sub h h')
    (fun h => free_neither h) (fun h hx hy h' => free_of_receiver h hx hy h') hq hq' hr hqr
end RC
