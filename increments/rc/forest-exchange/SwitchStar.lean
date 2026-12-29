import SwitchSpoke

/-!
A three-spoke recurrence with its exact monochromatic remainder.
Compare Titov, Physics Commons #4507, and Schubr, Zenodo 25645273,
Lemma 3.6, on the tight layer. The two-color sum counts both orders.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Switch

section
variable {V : Type*} [Finite V]

def up (p : Port V) : Port (Option V) := (some p.1,some p.2)

def raw (x y : Port V) (F B : Edges V) :=
  if Forest F ∧ Forest B then sign F B x y else (0:ℤ)

def coeff [DecidableEq V] (H : Edges V) (x y : Port V) :=
  ∑ F ∈ H.powerset, raw x y F (H \ F)

/-- Giving one additional edge to the second forest, with its own label. -/
def single (x y e : Port V) (F B : Edges V) :=
  if Forest F ∧ fixed B ![e] then sign F (add B e) x y else (0:ℤ)

def extra (H : Edges V) (x y e : Port V) :=
  ∑ F ∈ H.powerset, (single x y e F (H \ F) + single x y e (H \ F) F)

lemma swap_raw (x y : Port V) (F B : Edges V) : raw x y F B = raw x y B F := by
  by_cases h : Forest F <;> by_cases k : Forest B <;> simp [raw,h,k,sign]
  ring

omit [Finite V] in
lemma reduces.bit {A : Edges (Option V)} {F : Edges V} {w : V} (h : reduces w A F) (x : Port V) :
    RC.Switch.bit A (up x) = RC.Switch.bit F x := by
  unfold RC.Switch.bit
  rw [h]; rfl

omit [Finite V] in
lemma lift_bit (F : Edges V) (x : Port V) : bit (lift F) (up x) = bit F x := by
  unfold bit up
  simp only [lift_iff]

lemma raw_all (F B : Edges V) (x y : Port V) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    raw (up x) (up y) (lift F) (spoke u (spoke v (spoke w (lift B)))) =
      contribution F B x y (u,w) (v,w) := by
  have h := ((reduce_one B w).more v).more u
  change raw (up x) (up y) (lift F) (star B u v w) = _
  rw [raw,contribution,lift_forest,star_forest _ huv huw hvw]
  simp only [star,grow₂,sign,lift_bit,h.bit]

lemma raw_mixed (F B : Edges V) (x y : Port V) {u v : V} (w : V)
    (huv : u ≠ v) :
    raw (up x) (up y) (spoke w (lift F)) (spoke u (spoke v (lift B))) =
      single x y (u,v) F B := by
  have h := (reduce_one B v).more u
  rw [raw,single,single_forest,double_forest _ huv]
  simp only [sign,h.bit,(reduce_one F w).bit]

end

-- Boolean-cube split adapted from @0thomas, color_insert in R2, #351913.
lemma split_at {α : Type*} [DecidableEq α] {e : α} {H : Finset α}
    (he : e ∉ H) (φ : Finset α → Finset α → ℤ) :
    (∑ S ∈ (insert e H).powerset, φ S (insert e H \ S)) =
      ∑ S ∈ H.powerset, (φ S (insert e (H \ S)) + φ (insert e S) (H \ S)) := by
  rw [sum_add_distrib,sum_powerset_insert he]
  congr 1
  · exact sum_congr rfl fun S hS => by
      rw [insert_sdiff_of_notMem H (show e ∉ S from fun h => he (mem_powerset.mp hS h))]
  · exact sum_congr rfl fun S _ => by rw [insert_sdiff_insert, sdiff_insert_of_notMem he]

variable {V : Type*} [Finite V]

lemma extra_eq (H : Edges V) (x y e : Port V) (he : edge e ∉ H) :
    extra H x y e = coeff (add H e) x y := by
  rw [extra, coeff,add,split_at he]
  have ins (F B : Edges V) (h : edge e ∉ B) :
      raw x y F (insert (edge e) B) = single x y e F B := by
    have h' : extend B ![e] = add B e := by
      rw [show (![e] : Ports V 1) = Fin.cons e ![] from rfl,extend_cons,extend_zero]
    simp only [raw,single,fixed,Forest,h',add,card_insert_of_notMem h]
  refine sum_congr rfl fun F hF => ?_
  rw [ins F _ (fun h => he (mem_sdiff.mp h).1),swap_raw x y (insert _ F),
    ins _ F (fun h => he (mem_powerset.mp hF h))]

omit [Finite V] in
lemma lift_sum (H : Edges V) (φ : Edges (Option V) → Edges (Option V) → ℤ) :
    (∑ S ∈ (lift H).powerset, φ S (lift H \ S)) =
    ∑ F ∈ H.powerset, φ (lift F) (lift (H \ F)) := by
  symm
  refine sum_bij (fun F _ => lift F) ?_ ?_ ?_ ?_
  · exact fun F hF => mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hF))
  · exact fun _ _ _ _ h => map_inj.mp h
  · intro T ht
    obtain ⟨F,hf,rfl⟩ := subset_map_iff.mp (mem_powerset.mp ht)
    exact ⟨F,mem_powerset.mpr hf,rfl⟩
  · intro F _
    simp only [lift,map_sdiff]

/-- All eight spoke allocations, before summing over the original edges. -/
def appendArm (x : V) (φ : Edges (Option V) → Edges (Option V) → ℤ)
    (R B : Edges (Option V)) := φ R (spoke x B) + φ (spoke x R) B

omit [Finite V] in
lemma add_arm (x : V) (L : Edges (Option V)) (h : arm x ∉ L)
    (φ : Edges (Option V) → Edges (Option V) → ℤ) :
    (∑ F ∈ (spoke x L).powerset, φ F (spoke x L \ F)) =
      ∑ F ∈ L.powerset, appendArm x φ F (L \ F) :=
  split_at h φ

lemma star_sum (H : Edges V) (x y : Port V) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    coeff (star H u v w) (up x) (up y) =
      extra H x y (u,v) + extra H x y (u,w) + extra H x y (v,w) +
      2*mono H x y (u,w) (v,w) := by
  have h₁ : arm u ∉ spoke v (spoke w (lift H)) := by simp [spoke,huv,huw]
  have h₂ : arm v ∉ spoke w (lift H) := by simp [spoke,hvw]
  have hs : (∑ F ∈ H.powerset, contribution F (H \ F) x y (u,w) (v,w)) =
      ∑ F ∈ H.powerset, contribution (H \ F) F x y (u,w) (v,w) := by
    refine sum_bij' (fun F _ => H \ F) (fun F _ => H \ F)
      (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
      (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
      (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
    intro F hF
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hF)]
  rw [coeff,star,add_arm _ _ h₁, add_arm _ _ h₂,add_arm _ _ (arm_absent _ _),lift_sum,
      extra,extra,extra,mono,two_mul]
  conv_rhs => rhs; rhs; rw [hs]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun F _ => ?_
  simp only [appendArm]
  rw [swap_raw _ _ (spoke u (spoke v (spoke w (lift F)))) (lift _),
      swap_raw _ _ (spoke v (spoke w (lift F))) _,
      swap_raw _ _ (spoke u (spoke w (lift F))) _,
      swap_raw _ _ (spoke u (spoke v (lift F))) _]
  simp only [raw_all _ _ _ _ huv huw hvw,raw_mixed _ _ _ _ _ huv,
    raw_mixed _ _ _ _ _ huw,raw_mixed _ _ _ _ _ hvw]
  ring

/-- One edge below the tight budget, an unmarked degree-three vertex
touching both queries can still be split with a nonnegative remainder. -/
theorem star_bound (H : Edges V) (a b c d w : V) (hac : a ≠ c) (haw : a ≠ w) (hcw : c ≠ w)
    (hsize : 2*Nat.card V ≤ H.card+6) :
    extra H (a,b) (c,d) (a,c) + extra H (a,b) (c,d) (a,w) + extra H (a,b) (c,d) (c,w) ≤
    coeff (star H a c w) (up (a,b)) (up (c,d)) := by
  rw [star_sum _ _ _ hac haw hcw]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (mono_fork H a b c d w hsize))

theorem negative_child (H : Edges V) (a b c d w : V)
    (hac : a ≠ c) (haw : a ≠ w) (hcw : c ≠ w) (hsize : 2*Nat.card V ≤ H.card+6)
    (h : coeff (star H a c w) (up (a,b)) (up (c,d)) < 0) :
    extra H (a,b) (c,d) (a,c) < 0 ∨ extra H (a,b) (c,d) (a,w) < 0 ∨
      extra H (a,b) (c,d) (c,w) < 0 := by
  have hb := star_bound H a b c d w hac haw hcw hsize
  omega
end RC.Switch

noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Switch
variable {V : Type*} [Finite V]

theorem coeff_eq [DecidableEq V] (H : Edges V) (a b c d : V) :
    coeff H (a,b) (c,d) =
      let x := fun A => if connectivityEvent a b A then (1:ℤ) else 0
      let y := fun A => if connectivityEvent c d A then (1:ℤ) else 0
      ∑ R ∈ H.powerset with
          R.card + componentCount R = Nat.card V ∧
            (H \ R).card + componentCount (H \ R) = Nat.card V,
        (x R - x (H \ R)) * (y R - y (H \ R)) := by
  simp only [sum_filter,coeff,raw,sign,bit,Forest]
  apply sum_congr rfl
  intro F _
  split_ifs
  · rename_i h; exact if_pos h
  · rename_i h; exact if_neg h

lemma fixed_one (F : Edges V) (e : Port V) (h : edge e ∉ F) :
    fixed F ![e] ↔ Forest (add F e) := by
  have ht : extend F ![e] = add F e := by
    rw [show (![e] : Ports V 1) = Fin.cons e ![] from rfl,extend_cons,extend_zero]
  simp only [fixed,ht,Forest,add,card_insert_of_notMem h]

lemma fixed_repeat (F : Edges V) (e : Port V) : ¬fixed (add F e) ![e] := by
  have ht : extend (add F e) ![e] = add F e := by
    rw [show (![e] : Ports V 1) = Fin.cons e ![] from rfl,extend_cons,extend_zero]
    simp [add]
  rw [fixed,ht]
  have := rank_le (add F e)
  omega

theorem extra_existing (H : Edges V) (x y e : Port V) (he : edge e ∈ H) :
    extra H x y e =
      2 * ∑ F ∈ (H.erase (edge e)).powerset,
        raw x y (add F e) (add (H.erase (edge e) \ F) e) := by
  let K := H.erase (edge e)
  have hk : edge e ∉ K := notMem_erase _ _
  have hsum := split_at hk (fun F B => single x y e F B + single x y e B F)
  rw [show insert (edge e) K = H from insert_erase he] at hsum
  rw [extra,hsum,mul_sum]
  apply sum_congr rfl
  intro F hf
  let B := K \ F
  have hF : edge e ∉ F := fun ht => hk (mem_powerset.mp hf ht)
  have hB : edge e ∉ B := fun ht => hk (mem_sdiff.mp ht).1
  have repeat_zero (X Y : Edges V) : single x y e X (add Y e) = 0 :=
    if_neg fun h => fixed_repeat _ _ h.2
  have one (X Y : Edges V) (hy : edge e ∉ Y) :
      single x y e X Y = raw x y X (add Y e) := by
    simp only [single,raw,fixed_one Y e hy]
  change single x y e F (add B e) + single x y e (add B e) F +
    (single x y e (add F e) B + single x y e B (add F e)) = 2*raw x y (add F e) (add B e)
  rw [repeat_zero,repeat_zero,one _ _ hF,one _ _ hB,swap_raw x y (add B e)]
  ring

theorem star_fresh (H : Edges V) (a b c d w : V)
    (hac : a ≠ c) (haw : a ≠ w) (hcw : c ≠ w) (hsize : 2*Nat.card V ≤ H.card+6)
    (h₁ : s(a,c) ∉ H) (h₂ : s(a,w) ∉ H) (h₃ : s(c,w) ∉ H) :
    coeff (add H (a,c)) (a,b) (c,d) + coeff (add H (a,w)) (a,b) (c,d) +
      coeff (add H (c,w)) (a,b) (c,d) ≤
      coeff (star H a c w) (up (a,b)) (up (c,d)) := by
  have h := star_bound H a b c d w hac haw hcw hsize
  rwa [extra_eq _ _ _ _ h₁, extra_eq _ _ _ _ h₂, extra_eq _ _ _ _ h₃] at h
end RC.Switch
