import HubOrderedJoin
import HubAdverseTest

/-!
The obstruction mass is subadditive relative to the pivotal mass. All
bounds are written without division, including when one mass is zero.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Ordered
open RC.Mirror (Conf Mode hit jump active jump_nn jump_kill law Law Panel)
open RC.Bridge (network activity join linkFactor wt_join sum_join)
open RC.Adverse (pair pair_read pivot sides)
universe u
variable {V W : Type u}

def flag (r : Order V) (a b c d : V) (A : Conf V) : ℝ :=
  if Clash r a b c d A then 1 else 0

lemma flag_nn (r : Order V) (a b c d : V) (A : Conf V) : 0 ≤ flag r a b c d A := by
  unfold flag;split <;> norm_num

variable [Fintype V] [Fintype W]
lemma state_bound (q : ℝ) (r : Order V) (s : Order W) (a b : V) (i j : W)
    (c d : V × W) (A : Conf V) (B : Conf W) (m : Mode) :
    (1-(1-q)*active m * hit c.1 d.1 A * hit c.2 d.2 B) *
        flag (lay r s) (.inl a) (.inl b) (.inr i) (.inr j) (join m A B c d) ≤
      active m * (flag r a b c.1 d.1 A * jump i j c.2 d.2 B +
        jump a b c.1 d.1 A * flag s i j c.2 d.2 B) := by
  have h₁ := mul_nonneg (flag_nn r a b c.1 d.1 A) (jump_nn i j c.2 d.2 B)
  have h₂ := mul_nonneg (jump_nn a b c.1 d.1 A) (flag_nn s i j c.2 d.2 B)
  by_cases h : Clash (lay r s) (.inl a) (.inl b) (.inr i) (.inr j) (join m A B c d)
  · rw [flag,if_pos h]
    obtain ⟨rfl,hj⟩ := obstruction h
    rcases hj with ⟨ha,hb⟩|⟨ha,hb⟩
    · have he := jump_kill i j c.2 d.2 B
      rw [hb,mul_one] at he
      rw [he,mul_zero,sub_zero,mul_one,show active .both = 1 from rfl,one_mul,
        show flag r a b c.1 d.1 A = 1 from if_pos ha,hb,mul_one]
      exact le_add_of_nonneg_right h₂
    · have he := jump_kill a b c.1 d.1 A
      rw [ha,mul_one] at he
      rw [he,mul_zero,zero_mul,sub_zero,mul_one,show active .both = 1 from rfl,one_mul,
        show flag s i j c.2 d.2 B = 1 from if_pos hb,ha,mul_one]
      exact le_add_of_nonneg_left h₁
  rw [flag,if_neg h,mul_zero]
  exact mul_nonneg (by cases m <;> simp [active]) (add_nonneg h₁ h₂)

def missing (G : SimpleGraph V) (z : Sym2 V → ℝ) (q : ℝ) (r : Order V)
    (a b c d : V) : ℝ :=
  ∑ A ∈ G.edgeFinset.powerset, weight q z A * flag r a b c d A

lemma positive_weight {G : SimpleGraph V} {z : Sym2 V → ℝ} {q : ℝ}
    (hq : 0 < q) (hz : ∀ e ∈ G.edgeSet, 0 < z e) (A : Conf V) (hA : A ∈ G.edgeFinset.powerset) :
    0 < weight q z A := mul_pos (pow_pos hq _)
      (prod_pos fun _ he => hz _ (SimpleGraph.mem_edgeFinset.mp (mem_powerset.mp hA he)))

set_option maxHeartbeats 900000 in
theorem missing_network (G : SimpleGraph V) (H : SimpleGraph W)
    (z : Sym2 V → ℝ) (w : Sym2 W → ℝ) (q : ℝ) (r : Order V) (s : Order W)
    (a b : V) (i j : W) (c d : V × W) (hcd : c ≠ d)
    (hz : ∀ e ∈ G.edgeSet, 0 < z e) (hw : ∀ e ∈ H.edgeSet, 0 < w e) (hq : 0 < q) :
    missing (network G H c d) (activity G H z w q 1 1 c) q (lay r s)
      (.inl a) (.inl b) (.inr i) (.inr j) ≤
    missing G z q r a b c.1 d.1 * (law H w q i j c.2 d.2).J +
      (law G z q a b c.1 d.1).J * missing H w q s i j c.2 d.2 := by
  simp only [missing,law]
  rw [sum_join G H c d hcd]
  simp only [sum_mul_sum,← sum_add_distrib]
  refine sum_le_sum fun A hA => sum_le_sum fun B hB => ?_
  have h₀ := mul_nonneg (positive_weight hq hz A hA).le (positive_weight hq hw B hB).le
  have lim (m : Mode) := mul_le_mul_of_nonneg_left (state_bound q r s a b i j c d A B m) h₀
  have hsum := add_le_add (add_le_add (lim .zero) (lim .fst)) (add_le_add (lim .snd) (lim .both))
  have hw' (m : Mode) := wt_join G H z w q 1 1 c d m hcd (mem_powerset.mp hA) (mem_powerset.mp hB)
  simp only [hw',linkFactor,active]
  simp only [active] at hsum
  linarith only [hsum]

variable {q : ℝ} (p v : Panel.{u}) (r : Order p.V) (s : Order v.V)

def loss (p : Panel.{u}) (r : Order p.V) (q : ℝ) :=
  missing p.G p.z q r p.a p.b p.c p.d

def bill (p : Panel.{u}) (r : Order p.V) (q : ℝ) :=
  ((p.read q).J + loss p r q) * (p.read q).Z

theorem loss_nonneg (hq : 0 < q) : 0 ≤ loss p r q :=
  sum_nonneg fun A ha => mul_nonneg (positive_weight hq p.pos A ha).le (flag_nn _ _ _ _ _ _)

theorem pivot_le (hq : 0 < q) : pivot p q ≤ bill p r q := by
  have hr : (p.read q).regular := Law.regular_of_graph _ _ _ _ _ _ _ hq p.pos
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (loss_nonneg p r hq)) hr.1.le

theorem pair_loss (hq : 0 < q) :
    loss (pair p v hq) (lay r s) q ≤
      loss p r q * (v.read q).J + (p.read q).J * loss v s q :=
  missing_network p.G v.G p.z v.z q r s p.a p.b v.a v.b (p.c,v.c) (p.d,v.d)
    (fun he => p.cd (congrArg Prod.fst he)) p.pos v.pos hq

end RC.Ordered
