import MirrorCut
noncomputable section
open Finset Real
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Mirror
open Rank
variable {V : Type*}
def put (a b : V) (A : Conf V) := insert s(a,b) A
def hit (a b : V) (A : Conf V) : ℝ := if connectivityEvent a b A then 1 else 0
def jump (a b c d : V) (A : Conf V) : ℝ := hit c d (put a b A) - hit c d A

lemma hit_nn (a b : V) (A : Conf V) : 0 ≤ hit a b A := by
  unfold hit; split <;> norm_num

lemma jump_nn (a b c d : V) (A : Conf V) : 0 ≤ jump a b c d A := by
  by_cases h : connectivityEvent c d A
  · simp [jump,put,hit,h,inc_conn (subset_insert s(a,b) A) h]
  · simp [jump,hit,h]; split <;> norm_num

lemma jump_kill (a b c d : V) (A : Conf V) :
    hit c d A * jump a b c d A = 0 := by
  by_cases h : connectivityEvent c d A
  · simp [jump,put,hit,h,inc_conn (subset_insert s(a,b) A) h]
  · simp [hit,h]

lemma hit_sq (a b : V) (A : Conf V) : hit a b A ^ 2 = hit a b A := by
  unfold hit; split <;> norm_num

inductive Mode where | zero | fst | snd | both

def slots (m : Mode) : ℕ := match m with | .zero => 0 | .both => 2 | _ => 1
def active (m : Mode) : ℝ := match m with | .both => 1 | _ => 0
def join (m : Mode) (A B : Conf V) (c d : V) : Conf (V ⊕ V) :=
  match m with
  | .zero => halves A B
  | .fst => insert (link c) (halves A B)
  | .snd => insert (link d) (halves A B)
  | .both => full A B c d

lemma pin_l (m : Mode) (A B : Conf V) (a b c d : V) :
    put (.inl a) (.inl b) (join m A B c d) = join m (put a b A) B c d := by
  cases m <;> simp only [put, join, full, halves, map_insert, left_mk, insert_union] <;>
    ext i <;> simp only [mem_insert,mem_union] <;> tauto

lemma pin_r (m : Mode) (A B : Conf V) (a b c d : V) :
    put (.inr a) (.inr b) (join m A B c d) = join m A (put a b B) c d := by
  cases m <;> simp only [put, join, full, halves, map_insert, right_mk, union_insert] <;>
    ext i <;> simp only [mem_insert,mem_union] <;> tauto

variable [Fintype V]

lemma k_pin (a b : V) (A : Conf V) :
    (componentCount (put a b A) : ℝ) = componentCount A - 1 + hit a b A := by
  unfold put
  have h := count_insert A a b
  unfold hit
  split <;> rename_i ha
  · rw [if_pos ha, Nat.add_zero] at h; rw [h]; ring
  · rw [if_neg ha] at h
    have hh := congrArg Nat.cast (α := ℕ) (β := ℝ) h
    push_cast at hh
    linarith

lemma k_join (m : Mode) (A B : Conf V) (c d : V) :
    (componentCount (join m A B c d) : ℝ) + slots m =
      componentCount A + (componentCount B : ℝ) + active m * hit c d A * hit c d B := by
  cases m with
  | zero => simp [join, slots, active, k_split]
  | fst => simp only [join, slots, active, zero_mul, add_zero]; exact_mod_cast k_one A B c
  | snd => simp only [join, slots, active, zero_mul, add_zero]; exact_mod_cast k_one A B d
  | both =>
    have h := k_full A B c d
    by_cases ha : connectivityEvent c d A <;> by_cases hb : connectivityEvent c d B <;>
      simp [ha,hb,join,slots,active,hit] at h ⊢ <;> norm_cast
    omega

lemma hit_l (m : Mode) (A B : Conf V) (a b c d : V) :
    hit (.inl a) (.inl b) (join m A B c d) =
      hit a b A + active m * jump a b c d A * hit c d B := by
  have hw := k_pin (.inl a) (.inl b) (join m A B c d)
  rw [pin_l] at hw
  have hp := k_join m (put a b A) B c d
  rw [k_pin] at hp
  unfold jump
  linarith only [hw,hp,k_join m A B c d]

lemma hit_r (m : Mode) (A B : Conf V) (a b c d : V) :
    hit (.inr a) (.inr b) (join m A B c d) =
      hit a b B + active m * jump a b c d B * hit c d A := by
  have hw := k_pin (.inr a) (.inr b) (join m A B c d)
  rw [pin_r] at hw
  have hp := k_join m A (put a b B) c d
  rw [k_pin] at hp
  unfold jump
  linarith only [hw,hp,k_join m A B c d]

lemma jump_join (m : Mode) (A B : Conf V) (a b c d : V) :
    jump (.inl a) (.inl b) (.inr a) (.inr b) (join m A B c d) =
      active m * jump a b c d A * jump a b c d B := by
  rw [jump,pin_l,hit_r,hit_r]
  unfold jump
  ring

lemma q_join (m : Mode) (A B : Conf V) (c d : V) (q : ℝ) :
    q ^ componentCount (join m A B c d) * q ^ slots m =
      q ^ componentCount A * q ^ componentCount B *
        (1 - (1-q) * active m * hit c d A * hit c d B) := by
  rw [← pow_add, ← pow_add]
  cases m with
  | zero => simp [join, slots, active,k_split]
  | fst => simp [join, slots, active,k_one]
  | snd => simp [join, slots, active,k_one]
  | both =>
    rw [show componentCount (join .both A B c d) + slots .both = _ from k_full A B c d]
    by_cases ha : connectivityEvent c d A <;> by_cases hb : connectivityEvent c d B <;>
      simp [ha,hb,hit,active,pow_succ]

end RC.Mirror
