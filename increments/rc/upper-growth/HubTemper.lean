import HubBridgeLaw
import MirrorQuartic

/-!
At a fixed cluster weight, every strict negative transfer can be
made to have equal marginal masses, on an actual graph. Two new
leaves replace the second pair and reverse the order. This operation
is applied twice with reciprocal link scales.
-/
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming connectivityEvent → CE
namespace RC.Adverse
open RC.Mirror (hit jump put law Law Panel)
open RC.Bridge (network activity act_pos law_network compose)
universe u

abbrev Pole := ULift.{u} Bool
def pole (i : Bool) : Pole.{u} := ⟨i⟩

lemma pole_ne : pole.{u} false ≠ pole.{u} true := by simp [pole]

def mass0 (q : ℝ) : ℝ := q ^ componentCount (∅ : Finset (Sym2 Pole.{u}))

lemma mass0_pos {q : ℝ} (hq : 0 < q) : 0 < mass0.{u} q := pow_pos hq _

def blank (g : ℝ) : Law := ⟨g,0,0,0,g⟩

lemma blank_graph {V : Type*} [Fintype V] (G : SimpleGraph V) (hg : G = ⊥)
    (q : ℝ) (a b : V) (hn : a ≠ b) :
    law G (fun _ => 1) q a b a b = blank (q ^ componentCount (∅ : Finset (Sym2 V))) := by
  have he : G.edgeFinset = ∅ := by
    ext i
    rw [SimpleGraph.mem_edgeFinset,hg]
    simp
  have h0 : ¬ CE a b ∅ := fun h => hn (RC.Rank.walk_const id (by simp) h)
  have h1 : CE a b (put a b ∅) := RC.Rank.mem_conn (mem_insert_self _ _)
  simp [law,he,blank,weight,jump,hit,h0,h1]

lemma idle (q : ℝ) :
    law (⊥ : SimpleGraph Pole.{u}) (fun _ => 1) q (pole false) (pole true)
      (pole false) (pole true) = blank (mass0.{u} q) := by
  exact blank_graph _ rfl q _ _ pole_ne

def thin (u : Law) (g t : ℝ) : Law where
  Z := 2*(1+t)*g*u.Z
  P := t*g*u.S
  S := 2*(1+t)*g*u.P
  L := t*g*u.L
  J := t*g*u.J

lemma thin_eq (u : Law) (q g t : ℝ) : compose (blank g) u q 1 t = thin u g t := by
  simp only [compose,blank,thin]
  congr 1 <;> ring

lemma thin_transfer (u : Law) (q g t : ℝ) :
    (thin u g t).transfer q = 2*(1+t)*t*g^2*u.transfer q := by
  simp only [Law.transfer,Law.cov,thin]
  ring

variable (p : Panel.{u}) {q t : ℝ} (hq : 0 < q) (ht : 0 < t)

def extend : Panel.{u} where
  V := Pole.{u} ⊕ p.V
  G := network ⊥ p.G (pole false,p.c) (pole true,p.d)
  z := activity ⊥ p.G (fun _ => 1) p.z q 1 t (pole false,p.c)
  a := .inl (pole false)
  b := .inl (pole true)
  c := .inr p.a
  d := .inr p.b
  pos := act_pos _ _ _ _ _ _ _ _ _ (fun _ _ => one_pos) p.pos hq one_pos ht
  ab := fun h => pole_ne (Sum.inl.inj h)
  ac := by simp
  ad := by simp
  bc := by simp
  bd := by simp
  cd := by simp [p.ab]

theorem read_extend : (extend p hq ht).read q = thin (p.read q) (mass0.{u} q) t := by
  change law (network (⊥ : SimpleGraph Pole.{u}) p.G (pole false,p.c) (pole true,p.d))
    (activity ⊥ p.G (fun _ => 1) p.z q 1 t (pole false,p.c)) q
    (.inl (pole false)) (.inl (pole true)) (.inr p.a) (.inr p.b) = _
  rw [law_network _ _ _ _ _ _ _ _ _ _ _ _ _ (fun he => pole_ne (congrArg Prod.fst he)),idle,thin_eq]
  rfl

theorem extend_neg (hn : (p.read q).transfer q < 0) :
    ((extend p hq ht).read q).transfer q < 0 := by
  rw [read_extend,thin_transfer]
  have hm := mass0_pos.{u} hq
  exact mul_neg_of_pos_of_neg (by positivity) hn

include hq in
theorem positive_tests (hq' : q < 1) (hn : (p.read q).transfer q < 0) :
    0 < (p.read q).P ∧ 0 < (p.read q).S := by
  have hu : (p.read q).regular := Law.regular_of_graph _ _ _ _ _ _ _ hq p.pos
  have hj := p.nn hq
  generalize p.read q = u at hu hj hn ⊢
  obtain ⟨hz,_,hl,hlp,_,hls,_⟩ := hu
  have h : 0 < u.cov :=
    pos_of_mul_pos_right (by unfold Law.transfer at hn; linarith only [hn,hj])
      (sub_nonneg.mpr hq'.le)
  have h0 : 0 < u.P*u.S + u.cov :=
    add_pos_of_nonneg_of_pos (mul_nonneg (hl.trans hlp) (hl.trans hls)) h
  unfold Law.cov at h0
  have hL : 0 < u.L*u.Z := by linarith only [h0]
  have hw := pos_of_mul_pos_left hL hz.le
  exact ⟨hw.trans_le hlp,hw.trans_le hls⟩

include hq in
theorem balance_negative (hq' : q < 1) (hn : (p.read q).transfer q < 0) :
    ∃ w : Panel.{u}, (w.read q).P = (w.read q).S ∧ (w.read q).transfer q < 0 := by
  obtain ⟨hp,hs⟩ := positive_tests p hq hq' hn
  have ht₁ := div_pos hp hs
  have ht₂ := div_pos hs hp
  let v := extend p hq ht₁
  refine ⟨extend v hq ht₂,?_,extend_neg v hq ht₂ (extend_neg p hq ht₁ hn)⟩
  unfold v
  rw [read_extend,read_extend]
  simp only [thin]
  field_simp
  ring

end RC.Adverse
