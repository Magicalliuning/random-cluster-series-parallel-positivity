import MirrorCriterion

/-!
Two-end, finite-strength certificates for the five masses in RC.Mirror.
Based on the two-port product and the Lorentz form in Lijia Liu,
"Random-cluster connectivity below one", sections 2 and 3.
Semialgebraic proofs here use no matrix square roots or division by jump mass.
-/
noncomputable section
namespace RC.Mirror.Port
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation

variable {q l r b c m : ℝ} {A B : Law}

def quad (A : Law) (q l r : ℝ) : ℝ :=
  2*A.J*A.Z*A.cov - (1-q)*A.cov^2 -
  A.J^2*(l*A.P^2+r*A.S^2+l*r*(2*A.J*A.L-(1-q)*A.L^2))

lemma same (A : Law) (q s : ℝ) : quad A q s s = A.quartic q s := by
  unfold quad Law.quartic
  ring

def den (A : Law) (q r x y : ℝ) := A.Z*x - (1-q)*r*A.S*y
def num (A : Law) (q r x y : ℝ) := A.P*x + r*(A.J-(1-q)*A.L)*y
def dist (q w x y : ℝ) := x^2 - (1-q)*w*y^2

def gap (A : Law) (q l r x y : ℝ) :=
  dist q l (den A q r x y) (num A q r x y) - l*r*A.J^2 * dist q r x y

def Safe (A : Law) (q l r : ℝ) := ∀ x y : ℝ, 0 ≤ gap A q l r x y

def lead (A : Law) (q l r : ℝ) := A.Z^2 - (1-q)*l*A.P^2-l*r*A.J^2
def cross (A : Law) (q l r : ℝ) :=
  -(1-q)*r*(A.Z*A.S+l*A.P*(A.J-(1-q)*A.L))
def tail (A : Law) (q l r : ℝ) :=
  (1-q)*r^2*((1-q)*A.S^2-l*(A.J-(1-q)*A.L)^2+l*A.J^2)

lemma expand (A : Law) (q l r x y : ℝ) :
    gap A q l r x y =
      lead A q l r*x^2 + 2*cross A q l r*x*y + tail A q l r*y^2 := by
  unfold gap dist den num lead cross tail
  ring

set_option maxHeartbeats 1200000 in
lemma determinant (A : Law) (q l r : ℝ) :
    lead A q l r * tail A q l r - (cross A q l r)^2 =
    (1-q)^2*l*r^2 * quad A q l r := by
  unfold lead cross tail quad Law.cov
  ring

lemma det_nonneg {a b c : ℝ} (h : ∀ x y : ℝ, 0 ≤ a*x^2+2*b*x*y+c*y^2) :
    0 ≤ a*c-b^2 := by
  have ha : 0 ≤ a := by simpa using h 1 0
  rcases ha.eq_or_lt with he|hp
  · have hc : 0 ≤ c := by simpa using h 0 1
    have ht := h (-(c+1)) b
    rw [← he] at ht ⊢
    have hn := mul_nonneg hc (sq_nonneg b)
    linarith only [ht,hn]
  · apply nonneg_of_mul_nonneg_left _ hp
    linarith only [h (-b) a]

theorem of_quad (ha : 0 < lead A q l r) (hl : 0 ≤ l)
    (h : 0 ≤ quad A q l r) : Safe A q l r := by
  intro x y
  apply nonneg_of_mul_nonneg_left _ ha
  rw [expand]
  have hd : 0 ≤ lead A q l r * tail A q l r - (cross A q l r)^2 := by
    rw [determinant]
    positivity
  linarith only [sq_nonneg (lead A q l r*x + cross A q l r*y),
    mul_nonneg hd (sq_nonneg y)]

theorem to_quad (hq : q < 1) (hl : 0 < l) (hr : 0 < r)
    (h : Safe A q l r) : 0 ≤ quad A q l r := by
  have hd := det_nonneg (a:=lead A q l r) (b:=cross A q l r) (c:=tail A q l r)
    (fun x y => by rw [← expand]; exact h x y)
  rw [determinant] at hd
  exact nonneg_of_mul_nonneg_right hd (by have := sub_pos.mpr hq; positivity)

lemma lead_pos (hZ : 0 < A.Z) (hJ : 0 ≤ A.J) (hP : 0 ≤ A.P)
    (hPJ : A.P+A.J ≤ A.Z) (hq : 0 < q) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hlr : l*r < 1) : 0 < lead A q l r := by
  have h1 : 0 < 1-(1-q)*l := by
    rcases hl.eq_or_lt with h|h
    · simp [← h]
    · linarith only [hl',mul_pos hq h]
  have h2 := sub_pos.mpr hlr
  have h3 : (A.P+A.J)^2 ≤ A.Z^2 := pow_le_pow_left₀ (by positivity) hPJ 2
  have hm := mul_nonneg hP hJ
  unfold lead
  rcases hP.eq_or_lt with he|hp
  · rw [← he] at h3 ⊢
    rcases hJ.eq_or_lt with hz|hj
    · rw [← hz]
      simpa using (sq_pos_of_pos hZ)
    · linarith only [h3,mul_pos h2 (sq_pos_of_pos hj)]
  · linarith only [h3,hm,mul_pos h1 (sq_pos_of_pos hp),mul_nonneg h2.le (sq_nonneg A.J)]

lemma jump_first {V : Type*} [Fintype V] (a b c d : V) (X : Conf V) :
    hit a b X + jump a b c d X = hit a b (put c d X) := by
  have hx : put a b (put c d X) = put c d (put a b X) := by
    unfold put
    exact Finset.insert_comm _ _ _
  have ht := k_pin a b (put c d X)
  rw [hx] at ht
  unfold jump
  linarith only [ht,k_pin c d (put a b X),k_pin c d X,k_pin a b X]

universe u
lemma budget (p : Panel.{u}) (hq : 0 < q) :
    (p.read q).P + (p.read q).J ≤ (p.read q).Z := by
  simp only [Panel.read,law,← sum_add_distrib]
  apply sum_le_sum
  intro X hX
  rw [← mul_add,jump_first]
  have hw : 0 ≤ weight q p.z X := mul_nonneg (pow_nonneg hq.le _) (prod_nonneg
    fun e he => (p.pos e (SimpleGraph.mem_edgeFinset.mp (mem_powerset.mp hX he))).le)
  exact mul_le_of_le_one_right hw (by unfold hit;split <;>norm_num)

theorem panel_iff (p : Panel.{u}) (hq : 0 < q) (hq' : q < 1)
    (hl : 0 < l) (hl' : l ≤ 1) (hr : 0 < r) (hlr : l*r < 1) :
    Safe (p.read q) q l r ↔ 0 ≤ quad (p.read q) q l r := by
  obtain ⟨hz,hj,hm,hp,_⟩ := p.valid hq
  exact ⟨to_quad hq' hl hr,
    of_quad (lead_pos hz hj (hm.trans hp) (budget p hq) hq hl.le hl' hlr) hl.le⟩

end RC.Mirror.Port
