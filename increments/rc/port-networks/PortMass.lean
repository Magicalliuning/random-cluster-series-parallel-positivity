import PortJoin

/-! The five disjoint masses remain nonnegative under heterogeneous splicing.
No hypothesis that the combined formal record is itself a graph is needed. -/
noncomputable section
namespace RC.Mirror.Port
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
universe u
variable {q m : ℝ} {A B : Law}

def rest (A : Law) := A.Z-A.P-A.S+A.L-A.J

structure Physical (A : Law) : Prop where
  z : 0 < A.Z
  j : 0 ≤ A.J
  both : 0 ≤ A.L
  first : 0 ≤ A.P-A.L
  second : 0 ≤ A.S-A.L
  neither : 0 ≤ rest A

lemma Physical.bounds (h : Physical A) :
    A.P+A.J ≤ A.Z ∧ A.S+A.J ≤ A.Z := by
  have hr := h.neither
  unfold rest at hr
  exact ⟨by linarith only [hr,h.second], by linarith only [hr,h.first]⟩

lemma Physical.regular (h : Physical A) : A.regular := by
  exact ⟨h.z,h.j,h.both,sub_nonneg.mp h.first,(le_add_of_nonneg_right h.j).trans h.bounds.1,
    sub_nonneg.mp h.second,(le_add_of_nonneg_right h.j).trans h.bounds.2⟩

lemma Physical.reverse (h : Physical A) : Physical (rev A) := by
  refine ⟨h.z,h.j,h.both,h.second,h.first,?_⟩
  have hr := h.neither
  simp only [rest,rev] at *
  linarith only [hr]

lemma Physical.rescale (h : Physical A) {d : ℝ} (hd : 0 < d) : Physical (scale d A) := by
  refine ⟨mul_pos hd h.z,mul_nonneg hd.le h.j,mul_nonneg hd.le h.both,?_,?_,?_⟩
  · simpa only [scale,mul_sub] using mul_nonneg hd.le h.first
  · simpa only [scale,mul_sub] using mul_nonneg hd.le h.second
  · simpa only [scale,rest,mul_add,mul_sub] using mul_nonneg hd.le h.neither

lemma Physical.join (ha : Physical A) (hb : Physical B)
    (hq : 0 < q) (hm : 0 ≤ m) (hm' : m ≤ 1) :
    Physical (splice q m A B) := by
  have hA := ha.bounds
  have hB := hb.bounds
  have hs : 0 ≤ A.S := ha.both.trans (sub_nonneg.mp ha.second)
  have hp : 0 ≤ B.P := hb.both.trans (sub_nonneg.mp hb.first)
  have hs' : A.S ≤ A.Z := (le_add_of_nonneg_right ha.j).trans hA.2
  have hp' : B.P ≤ B.Z := (le_add_of_nonneg_right hb.j).trans hB.1
  have hP : 0 ≤ A.P := ha.both.trans (sub_nonneg.mp ha.first)
  have hS : 0 ≤ B.S := hb.both.trans (sub_nonneg.mp hb.second)
  have hd := sub_nonneg.mpr hm'
  have ja := ha.j
  have jb := hb.j
  have la := ha.both
  have lb := hb.both
  have pa := ha.first
  have pb := hb.first
  have sa := ha.second
  have sb := hb.second
  have na := ha.neither
  have nb := hb.neither
  have za : 0 ≤ A.Z-A.P := sub_nonneg.mpr ((le_add_of_nonneg_right ja).trans hA.1)
  have zb : 0 ≤ B.Z-B.S := sub_nonneg.mpr ((le_add_of_nonneg_right jb).trans hB.2)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have hz := mul_pos ha.z hb.z
    have hw : (1-q)*m < 1 := by
      rcases hm.eq_or_lt with h|h
      · simp [← h]
      · linarith only [mul_pos hq h,hm']
    have hle := mul_le_mul hs' hp' hp ha.z.le
    change 0 < A.Z*B.Z - (1-q)*m*A.S*B.P
    rcases (mul_nonneg hs hp).eq_or_lt with h|h
    · rw [mul_assoc ((1-q)*m),← h,mul_zero,sub_zero]
      exact hz
    · linarith only [hle,mul_pos (sub_pos.mpr hw) h]
  · change 0 ≤ m*A.J*B.J
    positivity
  · have eq : (splice q m A B).L = (1-m)*A.P*B.S +
        m*((A.P-A.L)*B.S+A.L*(B.S-B.L)+q*A.L*B.L+A.J*B.L+A.L*B.J) := by
      simp only [splice]; ring
    rw [eq]; positivity
  · have eq : (splice q m A B).P - (splice q m A B).L =
        (1-m)*A.P*(B.Z-B.S) +
        m*((A.P-A.L)*(B.Z-B.S)+A.L*rest B+(A.J+q*A.L)*(B.P-B.L)) := by
      simp only [splice,rest]; ring
    rw [eq]; positivity
  · have eq : (splice q m A B).S - (splice q m A B).L =
        (1-m)*B.S*(A.Z-A.P) +
        m*((B.S-B.L)*(A.Z-A.P)+B.L*rest A+(B.J+q*B.L)*(A.S-A.L)) := by
      simp only [splice,rest]; ring
    rw [eq]; positivity
  · have eq : rest (splice q m A B) = (1-m)*(A.Z-A.P)*(B.Z-B.S) +
        m*(rest A*(B.Z-B.S)+(A.S-A.L+A.J)*rest B+q*(A.S-A.L)*(B.P-B.L)) := by
      simp only [splice,rest]; ring
    rw [eq]; positivity

theorem graph (p : Panel.{u}) (hq : 0 < q) : Physical (p.read q) := by
  obtain ⟨hz,hj,hl,hlp,_,hls,_⟩ := p.valid hq
  refine ⟨hz,hj,hl,sub_nonneg.mpr hlp,sub_nonneg.mpr hls,?_⟩
  simp only [rest,Panel.read,law,← sum_sub_distrib,← sum_add_distrib]
  apply sum_nonneg
  intro X hX
  have hw : 0 ≤ weight q p.z X := mul_nonneg (pow_nonneg hq.le _) (prod_nonneg
    fun e he => (p.pos e (SimpleGraph.mem_edgeFinset.mp (mem_powerset.mp hX he))).le)
  have hk := jump_first p.a p.b p.c p.d X
  have hJ : 0 ≤ 1 - hit p.a p.b X - hit p.c p.d X +
      hit p.a p.b X * hit p.c p.d X - jump p.a p.b p.c p.d X := by
    have hle (i j : p.V) (Y : Conf p.V) : hit i j Y ≤ 1 := by
      unfold hit;split <;>norm_num
    rcases either_side p.a p.b p.c p.d X with h|h
    · rw [h,mul_zero]
      linarith only [hk,hle p.a p.b (put p.c p.d X)]
    · rw [h]
      linarith only [mul_nonneg (sub_nonneg.mpr (hle p.a p.b X)) (sub_nonneg.mpr (hle p.c p.d X))]
  linarith only [mul_nonneg hw hJ]

end RC.Mirror.Port
