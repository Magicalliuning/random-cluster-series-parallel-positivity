import HubRows
import HubDual

/-! From actual graph masses to the squarefree four-arm term.
Only the old sign for the same two tests is required. -/

noncomputable section
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

set_option maxHeartbeats 1500000 in
lemma old_symmetry (q : ℝ) (z : ℕ → ℝ) (p : List ℕ) (hp : p ∈ perms) :
    (w00 q (permute p z)).cov = (w00 q z).cov := by
  simp only [perms,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [w00,Law.cov,permute,turn] <;> ring

variable {V : Type*}

theorem graph_admissible [Finite V] (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E, 0 ≤ z e) (a : Quad V)
    (h : 0 ≤ (w00 q (masses E z q a)).cov) :
    ∀ p ∈ perms, Admissible q (permute p (masses E z q a)) := by
  intro p hp
  have hh : 0 ≤ (w00 q (permute p (masses E z q a))).cov := by rwa [old_symmetry _ _ _ hp]
  obtain ⟨g,_,hmg⟩ := masses_rotate E z q a p hp
  rw [hmg] at hh ⊢
  have H := adjacent_profile E z q hq hq' hz (a ∘ g)
  have u := H [(0,3)] 0 1 2
  have v := H [(1,3)] 0 1 2
  have w := H [(2,3)] 0 1 2
  have x := H [] 0 1 2
  have y := H [] 0 2 3
  rw [row_x03] at u
  rw [row_x13] at v
  rw [row_x23] at w
  rw [row_x0] at x
  rw [row_y0] at y
  exact ⟨u.1,u.2.1,v.2.2,w.1,w.2.1,x.1,x.2.1,x.2.2,hh,y.1⟩

section Graph
variable [Fintype V] (G : SimpleGraph V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)

lemma empty_read (X : Event V) : μ G.edgeFinset z q ∅ X = partitionSum G q z X := by
  simp only [μ,empty_union,partitionSum,sum_filter,ite_mul,zero_mul,
    OMA.S_random_cluster_connectivity_positive_correlation.weight]

theorem old_sign :
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3) ↔
      0 ≤ (w00 q (masses G.edgeFinset z q a)).cov := by
  rw [← row_w00,← profile_law,Law.scale_cov]
  simp only [List.length_nil,pow_zero,one_pow,one_mul,pins]
  rw [Law.cov_eq,readLaw_X,readLaw_Y,readLaw_Z,sub_nonneg]
  simp only [readLaw,Z,empty_read,CorrelationInequality]

def wired (L : Wires) : Law :=
  (readLaw G.edgeFinset z q (pins a L) (a 0) (a 1) (a 2) (a 3)).scale (q^L.length)

lemma wired_eq (L : Wires) :
    wired G z q a L = profile q (masses G.edgeFinset z q a) L 0 1 2 3 :=
  profile_law _ _ _ _ _ _ _ _ _

/-- Each complementary pair of subsets is counted once. The lists
realize the respective wirings with exactly |S|-1 pins when S is nonempty. -/
def graphCoeff : ℝ :=
  let M := wired G z q a
  phi (M []) (M [(0,1),(0,2),(0,3)]) +
  phi (M []) (M [(1,2),(1,3)]) +
  phi (M []) (M [(0,2),(0,3)]) +
  phi (M [(0,1)]) (M [(2,3)]) +
  phi (M []) (M [(0,1),(0,3)]) +
  phi (M [(0,2)]) (M [(1,3)]) +
  phi (M [(1,2)]) (M [(0,3)]) +
  phi (M [(0,1),(0,2)]) (M [])

lemma graphCoeff_eq :
    graphCoeff G z q a = fourArm q (masses G.edgeFinset z q a) := by
  simp only [graphCoeff,wired_eq,row_w00,row_w03,row_w05,row_w06,row_w07,row_w09,
    row_w10,row_w11,row_w12,row_w13,row_w14,row_w15,fourArm]

theorem graphCoeff_nonneg (ha : Function.Injective a)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (h : CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3)) :
    0 ≤ graphCoeff G z q a := by
  have hw : ∀ e ∈ G.edgeFinset, 0 ≤ z e :=
    fun e he => (hz e (SimpleGraph.mem_edgeFinset.mp he)).le
  rw [graphCoeff_eq]
  exact fourArm_nonneg hq hq' (masses_nn _ _ _ hq hw a) (sep_positive _ _ _ hq hw a ha)
    (graph_admissible _ _ _ hq hq' hw a ((old_sign _ _ _ _).mp h))

end Graph
end RC.Hub
