import HubBridgeGraph
import MirrorReduction

/-!
A composition formula using two separate finite links. Both input
laws use the first pair for the exterior test and the second pair for
their local interface. The four-state sum generalizes MirrorLaw.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Bridge
open RC.Mirror (Mode Conf active hit jump Law law either_side Panel)
universe u

def compose (u v : Law) (q x y : ℝ) : Law where
  Z := (1+x)*(1+y)*(u.Z*v.Z) - x*y*(1-q)*(u.S*v.S)
  P := (1+x)*(1+y)*(u.P*v.Z) + x*y*(u.J*v.S) - x*y*(1-q)*(u.L*v.S)
  S := (1+x)*(1+y)*(u.Z*v.P) + x*y*(u.S*v.J) - x*y*(1-q)*(u.S*v.L)
  L := (1+x)*(1+y)*(u.P*v.P) + x*y*(u.J*v.L) + x*y*(u.L*v.J) - x*y*(1-q)*(u.L*v.L)
  J := x*y*(u.J*v.J)

theorem diagonal (u : Law) (q x : ℝ) : compose u u q x x = u.double q x := by
  simp only [compose,Law.double,pow_two]

theorem transfer (u v : Law) (q x y : ℝ) :
    (compose u v q x y).transfer q =
      (1+x)*(1+y)*(x*y)*(u.transfer q*v.transfer q) := by
  simp only [Law.transfer,Law.cov,compose]
  ring

theorem covariance (u v : Law) (q x y : ℝ) :
    (compose u v q x y).cov =
      (1+x)*(1+y)*(x*y) * (u.J*u.Z*v.cov + v.J*v.Z*u.cov - (1-q)*u.cov*v.cov) -
        (x*y)^2*(u.J*v.J)*(u.S*v.S) := by
  simp only [Law.cov,compose]
  ring

set_option maxHeartbeats 1800000 in
theorem law_network {V W : Type u} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (z : Sym2 V → ℝ) (w : Sym2 W → ℝ)
    (q x y : ℝ) (a b : V) (i j : W) (c d : V × W) (hcd : c ≠ d) :
    law (network G H c d) (activity G H z w q x y c) q (.inl a) (.inl b) (.inr i) (.inr j) =
      compose (law G z q a b c.1 d.1) (law H w q i j c.2 d.2) q x y := by
  have ext {u v : Law} (e₁ : u.Z = v.Z) (e₂ : u.P = v.P) (e₃ : u.S = v.S)
      (e₄ : u.L = v.L) (e₅ : u.J = v.J) : u = v := by
    cases u; cases v; congr
  apply ext
  all_goals
    simp only [law,compose]
    rw [sum_join G H c d hcd]
    simp only [sum_mul_sum]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun A hA => sum_congr rfl fun B hB => ?_
    have hw := fun m => wt_join G H z w q x y c d m hcd (mem_powerset.mp hA) (mem_powerset.mp hB)
    simp only [hw,hit_l,hit_r,jump_join,linkFactor,active]
    rcases either_side a b c.1 d.1 A with ha|ha <;> rcases either_side i j c.2 d.2 B with hb|hb <;>
      simp only [ha,hb,mul_zero,zero_mul,zero_add,add_zero,sub_zero] <;> ring

variable (p r : Panel.{u}) {q x y : ℝ} (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)

def connect : Panel.{u} where
  V := p.V ⊕ r.V
  G := network p.G r.G (p.c,r.c) (p.d,r.d)
  z := activity p.G r.G p.z r.z q x y (p.c,r.c)
  a := .inl p.a
  b := .inl p.b
  c := .inr r.a
  d := .inr r.b
  pos := act_pos _ _ _ _ _ _ _ _ _ p.pos r.pos hq hx hy
  ab := by simp [p.ab]
  ac := by simp
  ad := by simp
  bc := by simp
  bd := by simp
  cd := by simp [r.ab]

theorem size : (connect p r hq hx hy).n = p.n+r.n := Fintype.card_sum

theorem read_connect :
    (connect p r hq hx hy).read q = compose (p.read q) (r.read q) q x y :=
  law_network p.G r.G p.z r.z q x y p.a p.b r.a r.b (p.c,r.c) (p.d,r.d)
    (fun h => p.cd (congrArg Prod.fst h))

theorem uses {K : Finset ℝ} (h₁ : q*x ∈ K) (h₂ : q*y ∈ K)
    (hp : p.Uses K) (hr : r.Uses K) : (connect p r hq hx hy).Uses K := by
  let c := (p.c,r.c)
  change ∀ e ∈ (network p.G r.G c (p.d,r.d)).edgeSet, activity p.G r.G p.z r.z q x y c e ∈ K
  intro e _
  by_cases hl : e ∈ p.G.edgeFinset.map (left (W := r.V))
  · obtain ⟨i,hi,rfl⟩ := mem_map.mp hl
    rw [act_l _ _ _ _ _ _ _ _ _ hi]
    exact hp _ (SimpleGraph.mem_edgeFinset.mp hi)
  by_cases hf : e ∈ r.G.edgeFinset.map (right (V := p.V))
  · obtain ⟨i,hi,rfl⟩ := mem_map.mp hf
    rw [act_r _ _ _ _ _ _ _ _ _ hi]
    exact hr _ (SimpleGraph.mem_edgeFinset.mp hi)
  rw [activity,if_neg hl,if_neg hf]
  split <;> assumption

end RC.Bridge
