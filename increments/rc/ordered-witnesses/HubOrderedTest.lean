import HubOrderedGrowth

/-!
A sufficient ordered disjoint-occurrence bound for two connectivity
events, and a weaker test equivalent to the original conjecture.
The vertex order is chosen before the configuration.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Ordered
open RC.Mirror (Panel Law hit law)
open RC.Adverse (pivot Equal Exact necessary)
universe u

def orderedMass (p : Panel.{u}) (r : Order p.V) (q : ℝ) :=
  partitionSum p.G q p.z (Earlier r p.a p.b p.c p.d)

theorem split (p : Panel.{u}) (r : Order p.V) (q : ℝ) :
    (p.read q).L = orderedMass p r q + loss p r q := by
  simp only [Panel.read,law,orderedMass,partitionSum,sum_filter,loss,missing,← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  by_cases he : Earlier r p.a p.b p.c p.d A
  · simp [hit,he.conn.1,he.conn.2,flag,Clash,he]
  by_cases ha : connectivityEvent p.a p.b A <;> by_cases hb : connectivityEvent p.c p.d A <;>
    simp [hit,flag,Clash,ha,hb,he]

def Bound (q : ℝ) : Prop :=
  ∀ K : Finset ℝ, ∃ C : ℝ, 0 < C ∧ ∀ p : Panel.{u}, p.Uses K → Equal p q →
    ∀ r : Order p.V, (p.read q).cov ≤ C * bill p r q

def OrderedBK (q : ℝ) : Prop :=
  ∀ p : Panel.{u}, Equal p q → ∀ r : Order p.V,
    orderedMass p r q * (p.read q).Z ≤ (p.read q).P * (p.read q).S

variable {q : ℝ} (hq : 0 < q) (hq' : q < 1)

include hq hq' in
theorem fixed_iff : Exact.{u} q ↔ Bound.{u} q := by
  constructor
  · intro h K
    have hh := sub_pos.mpr hq'
    refine ⟨2/(1-q),by positivity,fun p _ _ r => ?_⟩
    apply le_of_mul_le_mul_left _ hh
    rw [← mul_assoc,mul_div_cancel₀ _ hh.ne']
    exact (necessary hq hq' h p).trans (mul_le_mul_of_nonneg_left (pivot_le p r hq) (by norm_num))
  intro h p
  by_contra hn
  obtain ⟨K,hk⟩ := ordered_excess hq hq' p hn
  obtain ⟨C,hc,hh⟩ := h K
  obtain ⟨w,s,hw,he,hbad⟩ := hk C hc
  exact hbad.not_ge (hh w hw he s)

include hq in
theorem bound_of_ordered (h : OrderedBK.{u} q) : Bound.{u} q := by
  intro K
  refine ⟨1,one_pos,fun p _ he r => ?_⟩
  have hp : 0 ≤ (p.read q).J * (p.read q).Z := p.nn hq
  rw [one_mul,bill,Law.cov,split p r]
  linarith only [h p he r,hp]

include hq hq' in
theorem sufficient (h : OrderedBK.{u} q) : Exact.{u} q :=
  (fixed_iff hq hq').mpr (bound_of_ordered hq h)

theorem original_iff : Target.{u} ↔ ∀ q : ℝ, 0 < q → q < 1 → Bound.{u} q := by
  constructor
  · intro h q hq hq'
    exact (fixed_iff hq hq').mp fun p =>
      h p.V p.G q p.z hq hq' p.pos p.a p.b p.c p.d p.ab p.ac p.ad p.bc p.bd p.cd
  intro h V _ G q z hq hq' hz a b c d ab ac ad bc bd cd
  exact (fixed_iff hq hq').mpr (h q hq hq') ⟨V,G,z,a,b,c,d,hz,ab,ac,ad,bc,bd,cd⟩

theorem original_of_ordered (h : ∀ q : ℝ, 0 < q → q < 1 → OrderedBK.{u} q) :
    Target.{u} := original_iff.mpr fun q hq hq' => bound_of_ordered hq (h q hq hq')

end RC.Ordered
