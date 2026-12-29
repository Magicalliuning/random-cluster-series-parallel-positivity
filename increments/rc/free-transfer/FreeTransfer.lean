import Graph
import MirrorCriterion

/-!
An entropy transfer with both probe edges independent over the second output.
The omission of the crossing cell is a universal consequence of the
quartic criterion. It is not assumed from the sign on a single panel.
-/
noncomputable section
open Finset Real
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC
open Mirror Rank
universe u
variable {V : Type*} [Fintype V]

/-- Both insertions, in this order, strictly reduce the number of components. -/
def free (a b c d : V) (A : Cfg V) : Prop :=
  ¬ connectivityEvent a b A ∧ ¬ connectivityEvent c d (put a b A)

lemma free_count (a b c d : V) (A : Cfg V) :
    free a b c d A ↔ componentCount (put c d (put a b A)) + 2 = componentCount A := by
  have ha := count_insert A a b
  have hc := count_insert (insert s(a,b) A) c d
  unfold free put
  split at ha <;> split at hc <;> rename_i hx hy <;> simp [hx,hy] <;> omega

omit [Fintype V] in
lemma free_sub {a b c d : V} {S R : Cfg V} (hs : S ⊆ R) (h : free a b c d R) :
    free a b c d S :=
  ⟨fun x => h.1 (inc_conn hs x), fun y => h.2 (inc_conn (insert_subset_insert _ hs) y)⟩

lemma free_of_donor {a b c d : V} {S B : Cfg V} (hs : S ⊆ B)
    (hx : ¬ connectivityEvent a b B) (hy : connectivityEvent c d B)
    (hs' : ¬ connectivityEvent c d S) : free a b c d S := by
  refine ⟨fun h => hx (inc_conn hs h),?_⟩
  intro h
  have he := pivot_exchange s(a,b) hs hs' h hy
  have h₁ := count_insert B a b
  rw [if_neg hx] at h₁
  omega

lemma free_of_receiver {a b c d : V} {S A : Cfg V} (hs : S ⊆ A)
    (hx : connectivityEvent a b A) (hy : ¬ connectivityEvent c d A)
    (hs' : ¬ connectivityEvent a b S) : free a b c d S := by
  have hc := count_insert A a b
  rw [if_pos hx,add_zero] at hc
  refine ⟨hs',fun h => hy ((eq_count_conn (subset_insert _ _) hc.symm c d).mpr ?_)⟩
  exact inc_conn (insert_subset_insert _ hs) h

lemma quartic_split (w : Mirror.Law) (q : ℝ) :
    w.quartic q 1 = -w.excess 1 * w.factor q 1 - w.J^2*(w.P-w.S)^2 := by
  unfold Law.quartic Law.factor Law.excess Law.cov
  ring

lemma noncross_of_quartic {w : Mirror.Law} {q : ℝ}
    (hw : w.regular) (hq : 0 < q) (hq' : q < 1) (h : 0 ≤ w.quartic q 1) :
    w.L * w.J ≤ w.cov := by
  obtain ⟨hz,hj,hl,hlp,hpz,_,_⟩ := hw
  by_contra! he
  have he' : 0 < w.excess 1 := by unfold Law.excess; linarith only [he]
  have hv : 0 < w.factor q 1 := by
    have h₀ := mul_pos (sub_pos.mpr hq') he'
    have h₁ := mul_le_mul_of_nonneg_left (hlp.trans hpz) hj
    have h₂ : 0 ≤ q*w.J*w.L := by positivity
    unfold Law.excess at h₀
    unfold Law.factor
    linarith only [h₀,h₁,h₂,sq_nonneg w.J]
  rw [quartic_split] at h
  have h₁ := mul_neg_of_neg_of_pos (neg_neg_of_pos he') hv
  have h₂ := mul_nonneg (sq_nonneg w.J) (sq_nonneg (w.P-w.S))
  exact (lt_of_le_of_lt (sub_le_self _ h₂) h₁).not_ge h

variable (G : SimpleGraph V) (a b c d : V)
def freeTransfer : Prop :=
  (pair G (only (connectivityEvent a b) (connectivityEvent c d))
          (only (connectivityEvent c d) (connectivityEvent a b))).Transfer
    (pair G (both (connectivityEvent a b) (connectivityEvent c d)) (free a b c d))

lemma split_free (q : ℝ) (z : Sym2 V → ℝ) :
    let X := connectivityEvent a b
    let Y := connectivityEvent c d
    let w := law G z q a b c d
    partitionSum G q z (both X Y) * partitionSum G q z (free a b c d) -
      partitionSum G q z (only X Y) * partitionSum G q z (only Y X) = w.cov - w.L*w.J := by
  let X := connectivityEvent a b
  let Y := connectivityEvent c d
  let Z := partitionSum G q z
  let w := law G z q a b c d
  have htotal : Z (fun _ => True) = w.Z := by simp [Z,w,law,partitionSum]
  have hx : Z X = w.P := by
    unfold Z X partitionSum
    rw [sum_filter]
    refine sum_congr rfl fun A _ => ?_
    by_cases h : connectivityEvent a b A <;> simp [hit,h]
  have hy : Z Y = w.S := by
    unfold Z Y partitionSum
    rw [sum_filter]
    refine sum_congr rfl fun A _ => ?_
    by_cases h : connectivityEvent c d A <;> simp [hit,h]
  have hl : Z (both X Y) = w.L := by
    unfold Z X Y both partitionSum
    rw [sum_filter]
    refine sum_congr rfl fun A _ => ?_
    by_cases h : connectivityEvent a b A <;> by_cases h' : connectivityEvent c d A <;>
      simp [hit,h,h']
  have h00 : Z (neither X Y) = Z (free a b c d) + w.J := by
    unfold Z X Y neither partitionSum
    simp only [w,law,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    by_cases h : connectivityEvent a b A
    · have hh := count_insert A a b
      rw [if_pos h,add_zero] at hh
      have hi : connectivityEvent c d (put a b A) ↔ connectivityEvent c d A :=
        (eq_count_conn (subset_insert _ _) hh.symm c d).symm
      simp [jump,hit,free,h,hi]
    by_cases h' : connectivityEvent c d A
    · have he : connectivityEvent c d (put a b A) := inc_conn (subset_insert _ _) h'
      simp [jump,hit,free,h',he]
    by_cases he : connectivityEvent c d (put a b A) <;> simp [jump,hit,free,h,h',he]
  have h10 : Z (only X Y) = w.P-w.L := by
    rw [← hx,← hl]; exact eq_sub_of_add_eq' (split_sum G q z X Y).symm
  have h01 : Z (only Y X) = w.S-w.L := by
    have hs : both X Y = both Y X := by ext; exact and_comm
    rw [← hy,← hl,hs]; exact eq_sub_of_add_eq' (split_sum G q z Y X).symm
  have ht : Z (fun _ => True) = Z X + (Z (only Y X) + Z (neither X Y)) := by
    unfold Z neither only partitionSum
    simp only [sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro A _
    by_cases h : X A <;> by_cases h' : Y A <;> simp [h,h']
  rw [htotal,hx,h01,h00] at ht
  change Z (both X Y) * Z (free a b c d) - Z (only X Y) * Z (only Y X) =
    w.L*w.Z-w.P*w.S-w.L*w.J
  rw [hl,h10,h01,ht]
  ring

theorem free_iff_local : freeTransfer G a b c d ↔
    ∀ q : ℝ, 0 < q → q < 1 → ∀ z, (∀ e ∈ G.edgeSet, 0 < z e) →
    let w := law G z q a b c d
    w.L*w.J ≤ w.cov := by
  rw [freeTransfer,Family.dual]
  constructor
  · intro h q hq hq' z hz
    have hs := h (edgePrice z) (-log q) (neg_pos.mpr (Real.log_neg hq hq'))
    have he : ∀ e ∈ G.edgeSet, exp (edgePrice z (Pi.single e 1)) = z e := by
      intro e h; rw [price_basis, exp_log (hz e h)]
    rw [pair_mass _ _ _ _ _ _ he,pair_mass _ _ _ _ _ _ he,neg_neg,exp_log hq] at hs
    have hf := split_free G a b c d q z
    dsimp only at hf
    exact sub_nonneg.mp (hf.le.trans' (sub_nonneg.mpr hs))
  · intro h f k hk
    let z := fun e => exp (f (Pi.single e 1))
    have he : ∀ e ∈ G.edgeSet, exp (f (Pi.single e 1)) = z e := fun _ _ => rfl
    have hl := h _ (exp_pos _) (exp_lt_one_iff.mpr (neg_neg_of_pos hk)) z (fun _ _ => exp_pos _)
    rw [pair_mass _ _ _ _ _ _ he,pair_mass _ _ _ _ _ _ he]
    apply sub_nonneg.mp
    have hf := split_free G a b c d (exp (-k)) z
    dsimp only at hf
    rw [hf]
    exact sub_nonneg.mpr hl

def FreeTest : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (a b c d : V),
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → freeTransfer G a b c d

theorem free_iff : Target.{u} ↔ FreeTest.{u} := by
  constructor
  · intro goal V _ G a b c d ab ac ad bc bd cd
    apply (free_iff_local G a b c d).mpr
    intro q hq hq' z hz
    let p : Mirror.Panel.{u} := ⟨V,G,z,a,b,c,d,hz,ab,ac,ad,bc,bd,cd⟩
    exact noncross_of_quartic (p.valid hq) hq hq'
      (Mirror.unbounded_iff.mp goal q hq hq' p)
  · intro h V _ G q z hq hq' hz a b c d ab ac ad bc bd cd
    have he := (free_iff_local G a b c d).mp (h V G a b c d ab ac ad bc bd cd) q hq hq' z hz
    have hw := Law.regular_of_graph G q z a b c d hq hz
    exact (cov_iff G z q a b c d).mpr ((mul_nonneg hw.2.2.1 hw.2.1).trans he)

end RC
