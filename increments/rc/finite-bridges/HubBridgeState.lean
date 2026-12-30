import HubBridgeCut

/-!
Each of four link states reads the two input configurations only
through their local connection and pivotal indicators. This extends
MirrorState and reuses its indicators and single-link count formula.
-/
noncomputable section
open Finset Real
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Bridge
open RC.Mirror (Mode Conf slots active hit jump put k_pin)
universe u
variable {V W : Type u}

def join (m : Mode) (A : Conf V) (B : Conf W) (c d : V × W) : Conf (V ⊕ W) :=
  match m with
  | .zero => halves A B
  | .fst => insert (link c) (halves A B)
  | .snd => insert (link d) (halves A B)
  | .both => full A B c d

lemma pin_l (m : Mode) (A : Conf V) (B : Conf W) (a b : V) (c d : V × W) :
    put (.inl a) (.inl b) (join m A B c d) = join m (put a b A) B c d := by
  cases m <;> simp only [put, join, full, halves, map_insert, left_mk, insert_union] <;>
    ext i <;> simp only [mem_insert,mem_union] <;> tauto

lemma pin_r (m : Mode) (A : Conf V) (B : Conf W) (a b : W) (c d : V × W) :
    put (.inr a) (.inr b) (join m A B c d) = join m A (put a b B) c d := by
  cases m <;> simp only [put, join, full, halves, map_insert, right_mk, union_insert] <;>
    ext i <;> simp only [mem_insert,mem_union] <;> tauto

variable [Fintype V] [Fintype W]

lemma k_join (m : Mode) (A : Conf V) (B : Conf W) (c d : V × W) :
    (componentCount (join m A B c d) : ℝ) + slots m =
      componentCount A + (componentCount B : ℝ) + active m * hit c.1 d.1 A * hit c.2 d.2 B := by
  cases m with
  | zero => simp [join, slots, active, k_split]
  | fst => simp only [join, slots, active, zero_mul, add_zero]; exact_mod_cast k_one A B c
  | snd => simp only [join, slots, active, zero_mul, add_zero]; exact_mod_cast k_one A B d
  | both =>
    have h := k_full A B c d
    by_cases ha : connectivityEvent c.1 d.1 A <;> by_cases hb : connectivityEvent c.2 d.2 B <;>
      simp [ha,hb,join,slots,active,hit] at h ⊢ <;> norm_cast
    omega

lemma hit_l (m : Mode) (A : Conf V) (B : Conf W) (a b : V) (c d : V × W) :
    hit (.inl a) (.inl b) (join m A B c d) =
      hit a b A + active m * jump a b c.1 d.1 A * hit c.2 d.2 B := by
  have hw := k_pin (.inl a) (.inl b) (join m A B c d)
  rw [pin_l] at hw
  have hp := k_join m (put a b A) B c d
  rw [k_pin] at hp
  unfold jump
  linarith only [hw,hp,k_join m A B c d]

lemma hit_r (m : Mode) (A : Conf V) (B : Conf W) (a b : W) (c d : V × W) :
    hit (.inr a) (.inr b) (join m A B c d) =
      hit a b B + active m * jump a b c.2 d.2 B * hit c.1 d.1 A := by
  have hw := k_pin (.inr a) (.inr b) (join m A B c d)
  rw [pin_r] at hw
  have hp := k_join m A (put a b B) c d
  rw [k_pin] at hp
  unfold jump
  linarith only [hw,hp,k_join m A B c d]

lemma jump_join (m : Mode) (A : Conf V) (B : Conf W) (a b : V) (i j : W) (c d : V × W) :
    jump (.inl a) (.inl b) (.inr i) (.inr j) (join m A B c d) =
      active m * jump a b c.1 d.1 A * jump i j c.2 d.2 B := by
  rw [jump,pin_l,hit_r,hit_r]
  unfold jump
  ring

lemma q_join (m : Mode) (A : Conf V) (B : Conf W) (c d : V × W) (q : ℝ) :
    q ^ componentCount (join m A B c d) * q ^ slots m =
      q ^ componentCount A * q ^ componentCount B *
        (1 - (1-q) * active m * hit c.1 d.1 A * hit c.2 d.2 B) := by
  rw [← pow_add, ← pow_add]
  cases m with
  | zero => simp [join, slots, active,k_split]
  | fst => simp [join, slots, active,k_one]
  | snd => simp [join, slots, active,k_one]
  | both =>
    rw [show componentCount (join .both A B c d) + slots .both = _ from k_full A B c d]
    by_cases ha : connectivityEvent c.1 d.1 A <;> by_cases hb : connectivityEvent c.2 d.2 B <;>
      simp [ha,hb,hit,active,pow_succ]

end RC.Bridge
