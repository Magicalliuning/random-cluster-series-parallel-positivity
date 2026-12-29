import SwitchSign
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
namespace RC.Switch
open Rank
variable {V : Type*} {F B : Edges V}

def bit (F : Edges V) (x : Port V) : ℤ := if connectivityEvent x.1 x.2 F then 1 else 0
def sign (F B : Edges V) (x y : Port V) : ℤ :=
  (bit F x - bit B x) * (bit F y - bit B y)

variable [Finite V]

/-- The edges of U are present only on the second side, as separate
labels. Their entire number must count toward the forest size. -/
def fixed (B : Edges V) {k : ℕ} (U : Ports V k) : Prop :=
  B.card + k + componentCount (extend B U) = Nat.card V

def contribution (F B : Edges V) (x y u v : Port V) : ℤ :=
  if Forest F ∧ fixed B ![u,v] then sign F (extend B ![u,v]) x y else 0

def positivePart (F B : Edges V) (x y u v : Port V) : ℤ :=
  vol F ![] ![] * vol B ![x,y,u,v] ![x,y,u,v] +
  vol F ![x,y] ![x,y] * vol B ![u,v] ![u,v]

def debit (F B : Edges V) (x y u v : Port V) : ℤ :=
  vol F ![x] ![x] * vol B ![y,u,v] ![y,u,v] +
  vol F ![y] ![y] * vol B ![x,u,v] ![x,u,v] -
  vol F ![x] ![y] * vol B ![x,u,v] ![y,u,v] -
  vol F ![y] ![x] * vol B ![y,u,v] ![x,u,v]

lemma debit_nn (F B : Edges V) (x y u v : Port V) : 0 ≤ debit F B x y u v := by
  unfold debit
  rw [vol_comm F ![y] ![x],vol_comm B ![y,u,v] ![x,u,v]]
  simp only [vol_diag]
  by_cases ht : Completes F ![x] ∧ Completes F ![y] ∧
      Completes B ![x,u,v] ∧ Completes B ![y,u,v]
  · obtain ⟨ha,hb,hc,hd⟩ := ht
    rw [if_pos ha,if_pos hb,if_pos hc,if_pos hd]
    have h₁ := vol_square F ![x] ![y]
    have h₂ := vol_square B ![x,u,v] ![y,u,v]
    rw [if_pos ⟨ha,hb⟩] at h₁
    rw [if_pos ⟨hc,hd⟩] at h₂
    linarith only [h₁,h₂,sq_nonneg (vol F ![x] ![y] - vol B ![x,u,v] ![y,u,v])]
  · have he : vol F ![x] ![y] * vol B ![x,u,v] ![y,u,v] = 0 := by
      by_cases hf : Completes F ![x] ∧ Completes F ![y]
      · have hb : ¬ (Completes B ![x,u,v] ∧ Completes B ![y,u,v]) := fun hb =>
          ht ⟨hf.1,hf.2,hb⟩
        have hw := vol_square B ![x,u,v] ![y,u,v]
        rw [if_neg hb] at hw
        rw [sq_eq_zero_iff.mp hw,mul_zero]
      · have hw := vol_square F ![x] ![y]
        rw [if_neg hf] at hw
        rw [sq_eq_zero_iff.mp hw,zero_mul]
    rw [he,sub_zero,sub_zero]
    split_ifs <;> norm_num

lemma extra_two {x y u v : Port V} (h : Completes B ![x,y,u,v]) :
    fixed B ![u,v] ∧ componentCount (extend B ![u,v]) = 3 ∧
    ¬ connectivityEvent x.1 x.2 (extend B ![u,v]) ∧
    ¬ connectivityEvent y.1 y.2 (extend B ![u,v]) := by
  have ht := h.2
  change componentCount (extend B (Fin.cons x (Fin.cons y ![u,v]))) = 1 at ht
  rw [extend_cons,extend_cons] at ht
  have h₁ := count_add (extend B ![u,v]) y
  have h₂ := count_add (add (extend B ![u,v]) y) x
  have h₃ : componentCount B ≤ componentCount (extend B ![u,v]) + 2 := rank_loss _ _
  have h₄ : componentCount B = 5 := h.count
  have h₅ : B.card + 4 + 1 = Nat.card V := h.1
  have hn : ¬ connectivityEvent x.1 x.2 (add (extend B ![u,v]) y) := by
    intro he
    rw [if_pos he] at h₂
    split at h₁ <;> omega
  have ho : ¬ connectivityEvent y.1 y.2 (extend B ![u,v]) := by
    intro he
    rw [if_pos he] at h₁
    split at h₂ <;> omega
  rw [if_neg hn] at h₂
  rw [if_neg ho] at h₁
  exact ⟨by unfold fixed;omega, by omega,
    fun h => hn (inc_conn (subset_insert _ _) h),ho⟩

lemma extra_one {u v : Port V} (x : Port V)
    (h : fixed B ![u,v]) (hc : componentCount (extend B ![u,v]) = 2) :
    Completes B ![x,u,v] ↔ ¬ connectivityEvent x.1 x.2 (extend B ![u,v]) := by
  have he : extend B ![x,u,v] = add (extend B ![u,v]) x := extend_cons _ _ _
  have ht := count_add (extend B ![u,v]) x
  unfold fixed at h
  unfold Completes
  rw [he]
  split at ht <;> rename_i hh <;> simp [hh] <;> omega

lemma positive_first {x y u v : Port V} (h : Completes F ![] ∧ Completes B ![x,y,u,v]) :
    positivePart F B x y u v = 1 ∧ contribution F B x y u v = 1 := by
  obtain ⟨hf,hb⟩ := h
  obtain ⟨he,_,hx,hy⟩ := extra_two hb
  have hk : componentCount F = 1 := hf.count
  have hn : ¬ Completes F ![x,y] := by
    intro h'
    have ht : componentCount F = 3 := h'.count
    omega
  have h₁ := conn_of_one hk x.1 x.2
  have h₂ := conn_of_one hk y.1 y.2
  simp [positivePart,vol_diag,hf,hb,hn,contribution,hf.forest,he,sign,bit,hx,hy,h₁,h₂]

lemma positive_second {x y u v : Port V} (h : Completes F ![x,y] ∧ Completes B ![u,v]) :
    positivePart F B x y u v = 1 ∧ contribution F B x y u v = 1 := by
  obtain ⟨hf,hb⟩ := h
  obtain ⟨hx,hy⟩ := no_pair hf
  have hk : componentCount F = 3 := hf.count
  have hn : ¬ Completes F ![] := by
    intro h'
    have ht : componentCount F = 1 := h'.count
    omega
  have he : fixed B ![u,v] := by unfold fixed;rw [hb.2];exact hb.1
  have h₁ := conn_of_one hb.2 x.1 x.2
  have h₂ := conn_of_one hb.2 y.1 y.2
  simp [positivePart,vol_diag,hf,hb,hn,contribution,hf.forest,he,sign,bit,hx,hy,h₁,h₂]

lemma neg_bits (a b c d : Prop)
    (h : ((if a then 1 else 0) - (if c then 1 else 0) : ℤ) *
      ((if b then 1 else 0) - (if d then 1 else 0)) < 0) :
    (¬a ∧ ¬¬b ∧ ¬¬c ∧ ¬d) ∨ (¬¬a ∧ ¬b ∧ ¬c ∧ ¬¬d) := by
  split_ifs at h <;> first | norm_num at h;done | tauto

set_option maxHeartbeats 600000 in
theorem local_lower {x y u v : Port V} (hm : 2*Nat.card V ≤ F.card+B.card+6) :
    positivePart F B x y u v - debit F B x y u v ≤ contribution F B x y u v := by
  have hpos := debit_nn F B x y u v
  by_cases h : Completes F ![] ∧ Completes B ![x,y,u,v]
  · rw [(positive_first h).1,(positive_first h).2]; omega
  by_cases h' : Completes F ![x,y] ∧ Completes B ![u,v]
  · rw [(positive_second h').1,(positive_second h').2]; omega
  have hp : positivePart F B x y u v = 0 := by
    simp only [positivePart,vol_diag]
    split_ifs <;> first | norm_num;done | tauto
  rw [hp]
  unfold contribution
  split
  swap
  · omega
  rename_i H
  obtain ⟨hf,hb⟩ := H
  by_cases hsmall : componentCount F = 2 ∧ componentCount (extend B ![u,v]) = 2
  · have h₁ := one_edge F x hf hsmall.1
    have h₂ := one_edge F y hf hsmall.1
    have h₃ := extra_one x hb hsmall.2
    have h₄ := extra_one y hb hsmall.2
    suffices hneg : sign F (extend B ![u,v]) x y < 0 →
        debit F B x y u v = 1 ∧ sign F (extend B ![u,v]) x y = -1 by
      by_cases hn : sign F (extend B ![u,v]) x y < 0
      · obtain ⟨e,f⟩ := hneg hn;rw [e,f]; norm_num
      · omega
    intro hs
    have ho : (Completes F ![x] ∧ ¬ Completes F ![y] ∧
        ¬ Completes B ![x,u,v] ∧ Completes B ![y,u,v]) ∨
        (¬ Completes F ![x] ∧ Completes F ![y] ∧
        Completes B ![x,u,v] ∧ ¬ Completes B ![y,u,v]) := by
      rw [h₁,h₂,h₃,h₄]
      exact neg_bits _ _ _ _ hs
    rcases ho with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
    · simp only [debit,vol_diag,if_pos a,if_neg b,if_neg c,if_pos d,
        vol_zero_left b,vol_zero_right b]
      refine ⟨by ring,?_⟩
      rw [h₁] at a;rw [h₂] at b;rw [h₃] at c;rw [h₄] at d
      simp [sign,bit,a,not_not.mp b,not_not.mp c,d]
    · simp only [debit,vol_diag,if_neg a,if_pos b,if_pos c,if_neg d,
        vol_zero_left a,vol_zero_right a]
      refine ⟨by ring,?_⟩
      rw [h₁] at a;rw [h₂] at b;rw [h₃] at c;rw [h₄] at d
      simp [sign,bit,not_not.mp a,b,c,not_not.mp d]
  · have hcomp : componentCount F = 1 ∨ componentCount (extend B ![u,v]) = 1 := by
      let : Nonempty V := ⟨x.1⟩
      have h₁ := count_pos F
      have h₂ := count_pos (extend B ![u,v])
      unfold Forest at hf
      unfold fixed at hb
      omega
    suffices hs : 0 ≤ sign F (extend B ![u,v]) x y by omega
    rcases hcomp with hc | hc
    · simp only [sign,bit,if_pos (conn_of_one hc _ _)]
      split_ifs <;> norm_num
    · simp only [sign,bit,if_pos (conn_of_one hc _ _)]
      split_ifs <;> norm_num

end RC.Switch
