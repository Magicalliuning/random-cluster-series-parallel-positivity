import HubTripleForm
import HubIsolate

/-!
Five boundary masses of an arbitrary network avoiding the second
mark. Only the incident inequalities are used on this network.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Hub.Triple

structure Sparse (z : ℕ → ℝ) : Prop where
  i0 : z 0 = 0
  i1 : z 1 = 0
  i2 : z 2 = 0
  i3 : z 3 = 0
  i4 : z 4 = 0
  i6 : z 6 = 0
  i8 : z 8 = 0
  i9 : z 9 = 0
  i10 : z 10 = 0
  i12 : z 12 = 0

lemma triple_row₁ {z : ℕ → ℝ} (h : Sparse z) (q : ℝ) :
    profile q z [] 0 2 0 3 = ⟨z 14 + z 13,z 7,z 11,z 5,z 13⟩ := by
  rw [row_y0]
  simp [y0,h.i0,h.i1,h.i2,h.i3,h.i4,h.i6,h.i8,h.i9,h.i10,h.i12,add_comm]

lemma triple_row₂ {z : ℕ → ℝ} (h : Sparse z) (q : ℝ) :
    profile q z [] 2 3 2 0 = ⟨z 14 + z 11,z 13,z 7,z 5,z 11⟩ := by
  apply law_ext
  · simp only [profile,indicator,fifteen]
    change 0 + 0 + 0 + q^0 * z 2 + 0 + q^0 * z 4 + 0 + 0 + 0 + q^0 * z 8 + 0 + q^0 * z 10 + q^0 * z 11 + q^0 * z 12 + 0 + q^0 * z 14 = _
    simp only [h.i2,h.i4,h.i8,h.i10,h.i12]
    ring
  · simp only [profile,indicator,fifteen]
    change 0 + 0 + 0 + 0 + q^0 * z 3 + 0 + 0 + 0 + 0 + 0 + q^0 * z 9 + 0 + 0 + 0 + q^0 * z 13 + 0 = _
    simp only [h.i3,h.i9]
    ring
  · simp only [profile,indicator,fifteen]
    change 0 + 0 + q^0 * z 1 + 0 + 0 + 0 + 0 + q^0 * z 6 + q^0 * z 7 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    simp only [h.i1,h.i6]
    ring
  · simp only [profile,indicator,fifteen]
    change 0 + q^0 * z 0 + 0 + 0 + 0 + 0 + q^0 * z 5 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    simp only [h.i0]
    ring
  · simp only [profile,indicator,fifteen]
    change 0 + 0 + 0 + q^0 * z 2 + 0 + 0 + 0 + 0 + 0 + q^0 * z 8 + 0 + 0 + q^0 * z 11 + 0 + 0 + 0 = _
    simp only [h.i2,h.i8]
    ring

variable {V : Type*} [Finite V]

lemma sparse_network (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (h1 : ∀ x, s(a 1,x) ∉ E) :
    Sparse (masses E z q a) := by
  have hz (k : ℕ) (hk : k < 15) (j : Fin 4) (hj : 1 ≠ j)
      (he : repr4 k 1 = repr4 k j) : masses E z q a k = 0 := by
    unfold masses
    refine sum_eq_zero fun A hA => ?_
    rw [safe,if_pos hk]
    apply if_neg
    intro hpart
    have hc := (links a A 1 j).mpr (by rwa [hpart])
    exact missing_endpoint (fun u hu => h1 u (mem_powerset.mp hA hu)) (ha.ne hj) hc
  exact ⟨hz 0 (by decide) 0 (by decide) rfl,
    hz 1 (by decide) 0 (by decide) rfl,
    hz 2 (by decide) 0 (by decide) rfl,
    hz 3 (by decide) 0 (by decide) rfl,
    hz 4 (by decide) 0 (by decide) rfl,
    hz 6 (by decide) 3 (by decide) rfl,
    hz 8 (by decide) 2 (by decide) rfl,
    hz 9 (by decide) 2 (by decide) rfl,
    hz 10 (by decide) 2 (by decide) rfl,
    hz 12 (by decide) 3 (by decide) rfl⟩

theorem boundary_network (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (h1 : ∀ x, s(a 1,x) ∉ E)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E, 0 ≤ z e) :
    let m := masses E z q a
    Boundary (m 14) (m 7) (m 11) (m 13) (m 5) := by
  have h := sparse_network E z q a ha h1
  have hn := masses_nn E z q hq hz a
  obtain ⟨_,hx,hy⟩ := adjacent_profile E z q hq hq' hz a [] 0 2 3
  obtain ⟨_,hk,_⟩ := adjacent_profile E z q hq hq' hz a [] 2 3 0
  rw [triple_row₁ h] at hx hy
  rw [triple_row₂ h] at hk
  simp only [Law.fstLower,Law.sndLower,Law.cov] at hx hy hk
  exact ⟨hn _,hn _,hn _,hn _,hn _,by linarith only [hx],
    by linarith only [hy],by linarith only [hk]⟩

end RC.Hub.Triple
