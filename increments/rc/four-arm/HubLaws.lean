import HubIncident

/-!
Actual four-point tables and the two incident comparisons. The same
pinned sum is used throughout, including for coincident test endpoints.
-/
noncomputable section
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

def Law.Z (w : Law) := w.D + w.U + w.V + w.W
def Law.X (w : Law) := w.U + w.W
def Law.Y (w : Law) := w.V + w.W
def Law.turn (w : Law) : Law := ⟨w.D,w.V,w.U,w.W,w.J⟩
def Law.scale (r : ℝ) (w : Law) : Law :=
  ⟨r*w.D,r*w.U,r*w.V,r*w.W,r*w.J⟩
lemma Law.cov_eq (w : Law) : w.cov = w.W * w.Z - w.X*w.Y := by
  unfold cov Z X Y
  ring
lemma Law.snd_turn (w : Law) : w.sndLower = w.turn.fstLower := by
  simp only [turn,sndLower,fstLower,cov]
  ring
lemma Law.scale_cov (w : Law) (r : ℝ) : (w.scale r).cov = r^2*w.cov := by
  simp only [scale,cov]
  ring
lemma Law.scale_upper (w : Law) (r q : ℝ) : (w.scale r).upper q = r^2*w.upper q := by
  simp only [scale,upper,cov]
  ring
lemma Law.scale_fst (w : Law) (r : ℝ) : (w.scale r).fstLower = r^2*w.fstLower := by
  simp only [scale,fstLower,cov]
  ring
lemma Law.scale_snd (w : Law) (r : ℝ) : (w.scale r).sndLower = r^2*w.sndLower := by
  simp only [scale,sndLower,cov]
  ring

variable {V : Type*}

def Jump (a b c d : V) (F : Ed V) : Prop :=
  ¬ CE c d F ∧ CE c d (insert s(a,b) F)

lemma jump_iff (a b c d : V) (F : Ed V) :
    Jump a b c d F ↔ ¬ CE c d F ∧
      (CE c a F ∧ CE d b F ∨ CE c b F ∧ CE d a F) := by
  unfold Jump
  rw [conn_add_edge]
  tauto

lemma jump_flip (a b c d : V) (F : Ed V) : Jump a b c d F ↔ Jump c d a b F := by
  have h (u v w x : V) : Jump u v w x F → Jump w x u v F := by
    rw [jump_iff,jump_iff]
    rintro ⟨h,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩
    · exact ⟨fun he => h (h₁.trans (he.trans h₂.symm)),Or.inl ⟨h₁.symm,h₂.symm⟩⟩
    · exact ⟨fun he => h (h₁.trans (he.symm.trans h₂.symm)),Or.inr ⟨h₂.symm,h₁.symm⟩⟩
  exact ⟨h a b c d,h c d a b⟩

variable [Finite V] [DecidableEq V] (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (I : Ed V) (a b c d : V)

def readLaw : Law where
  D := μ E z q I (fun F => ¬CE a b F ∧ ¬CE c d F)
  U := μ E z q I (fun F => CE a b F ∧ ¬CE c d F)
  V := μ E z q I (fun F => ¬CE a b F ∧ CE c d F)
  W := μ E z q I (fun F => CE a b F ∧ CE c d F)
  J := μ E z q I (Jump a b c d)

lemma readLaw_X : (readLaw E z q I a b c d).X = μ E z q I (CE a b) := by
  simp only [Law.X,readLaw,μ,← sum_add_distrib]
  apply sum_congr rfl
  intro F _
  split_ifs <;> simp <;> tauto

lemma readLaw_Y : (readLaw E z q I a b c d).Y = μ E z q I (CE c d) := by
  simp only [Law.Y,readLaw,μ,← sum_add_distrib]
  apply sum_congr rfl
  intro F _
  split_ifs <;> simp <;> tauto

lemma readLaw_Z : (readLaw E z q I a b c d).Z = Z E z q I := by
  simp only [Law.Z,readLaw,Z,μ,← sum_add_distrib]
  apply sum_congr rfl
  intro F _
  by_cases h : CE a b (I ∪ F) <;> by_cases k : CE c d (I ∪ F) <;> simp [h,k]

lemma readLaw_turn : (readLaw E z q I a b c d).turn = readLaw E z q I c d a b := by
  have h : Jump a b c d = Jump c d a b := funext fun F => propext (jump_flip _ _ _ _ _)
  simp only [Law.turn,readLaw,h,and_comm]

lemma wire_hit :
    q * μ E z q (insert s(a,b) I) (CE c d) =
      μ E z q I (CE c d) + μ E z q I (Jump a b c d) -
        (1-q)*μ E z q I (fun F => CE a b F ∧ CE c d F) := by
  simp only [μ,mul_sum,← sum_add_distrib,← sum_sub_distrib,insert_union]
  refine sum_congr rfl fun F _ => ?_
  have ht := count_insert (I ∪ F) a b
  by_cases h : CE a b (I ∪ F)
  · rw [if_pos h,add_zero] at ht
    have hk := (eq_count_conn (subset_insert s(a,b) (I ∪ F)) ht.symm c d).symm
    have j : ¬ Jump a b c d (I ∪ F) := fun t => (jump_flip _ _ _ _ _ |>.mp t).1 h
    by_cases k : CE c d (I ∪ F) <;> simp [j,h,hk,ht,k]
    ring
  rw [if_neg h] at ht
  have jump : Jump a b c d (I ∪ F) ↔ ¬ CE c d (I ∪ F) ∧ CE c d (insert s(a,b) (I ∪ F)) := by
    rw [jump_iff,conn_add_edge];tauto
  simp only [jump,h,false_and,if_neg (not_false),← ht,pow_succ]
  by_cases k : CE c d (I ∪ F)
  · simp only [k,inc_conn (subset_insert s(a,b) (I ∪ F)) k,if_true,not_true,false_and,if_false]
    ring
  by_cases hv : CE c d (insert s(a,b) (I ∪ F)) <;> simp [k,hv]
  ring

lemma upper_identity :
    (readLaw E z q I a b c d).upper q =
      q * (μ E z q (insert s(a,b) I) (CE c d) * Z E z q I -
        μ E z q I (CE c d) * Z E z q (insert s(a,b) I)) := by
  let w := readLaw E z q I a b c d
  change w.J*w.Z - (1-q)*w.cov = _
  rw [w.cov_eq,show w.Z = _ from readLaw_Z E z q I a b c d,
    show w.X = _ from readLaw_X E z q I a b c d,
    show w.Y = _ from readLaw_Y E z q I a b c d,
    mul_sub q,← mul_assoc q,wire_hit,mul_left_comm q,tilt]
  dsimp only [w,readLaw]
  ring

lemma lower_identity :
    (readLaw E z q I a b c d).fstLower =
      q * (μ E z q I (fun F => CE a b F ∧ CE c d F) * Z E z q (insert s(a,b) I) -
        μ E z q I (CE a b) * μ E z q (insert s(a,b) I) (CE c d)) := by
  let w := readLaw E z q I a b c d
  change w.cov - (w.W + w.U)*w.J = _
  rw [add_comm w.W,w.cov_eq,
    show w.Z = _ from readLaw_Z E z q I a b c d,
    show w.U + w.W = _ from readLaw_X E z q I a b c d,
    show w.X = _ from readLaw_X E z q I a b c d,
    show w.Y = _ from readLaw_Y E z q I a b c d,
    mul_sub,mul_left_comm q,tilt,mul_left_comm q,wire_hit]
  dsimp only [w,readLaw]
  ring

theorem incident_bounds (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i) :
    let w := readLaw E z q I a b a c
    0 ≤ w.upper q ∧ 0 ≤ w.fstLower ∧ 0 ≤ w.sndLower := by
  have lower (u v : V) : 0 ≤ (readLaw E z q I a u a v).fstLower := by
    rw [lower_identity]
    exact mul_nonneg hq.le (sub_nonneg.mpr (split_root E z q hq hq' hz I a u v))
  refine ⟨?_,lower _ _,?_⟩
  · rw [upper_identity]
    exact mul_nonneg hq.le (sub_nonneg.mpr (pin_mono E z q hq hq' hz a c a b I
      SimpleGraph.Reachable.rfl))
  · rw [Law.snd_turn,readLaw_turn]
    exact lower _ _

end RC.Hub
