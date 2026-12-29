import Barrier

noncomputable section
open Finset Real
open scoped Classical
namespace RC.Barrier

variable {n : ℕ}

lemma describe_source {A : State n} (h : source A) :
    ∃ U : Finset (Fin n), A = srcSet U := by
  have hn (k : Fin 3) (h₁ : row n k ⊆ A) (h₂ : row n k ⊆ Aᶜ) (i : Fin n) : False := by
    have hm : Sum.inr (k,i) ∈ row n k := by simp
    exact mem_compl.mp (h₂ hm) (h₁ hm)
  have h₀ (i : Fin n) : Sum.inr (0,i) ∈ A := by
    rcases h.1.1.2 with h'|h'
    · exact h' (by simp)
    rcases h.2.1.2 with h''|h''
    · exact False.elim (hn 1 h'.1 h'' i)
    · exact False.elim (hn 2 h'.2 h''.2 i)
  have h₁ (i : Fin n) : Sum.inr (1,i) ∉ A := by
    rcases h.2.1.2 with h'|h'
    · exact mem_compl.mp (h' (by simp))
    · exact False.elim (mem_compl.mp (h'.1 (show Sum.inr (0,i) ∈ row n 0 by simp)) (h₀ i))
  refine ⟨univ.filter fun i => Sum.inr (2,i) ∈ A,?_⟩
  ext e
  rcases e with b|⟨j,i⟩
  · cases b
    · simp [srcSet,h.1.1.1]
    · simp [srcSet,mem_compl.mp h.2.1.1]
  · fin_cases j <;> simp [srcSet,h₀,h₁]

lemma strip_drop (q : ℝ) {B : State n} (ht : target B) {e : E n} (he : e ∈ B) :
    target (B.erase e) ∧ q * cost q B = cost q (B.erase e) := by
  obtain ⟨k,U,rfl⟩ := target_strip ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have h : (strip k U).erase (Sum.inr (k,i)) = strip k (U.erase i) := by
    ext a
    rcases a with b|⟨j,m⟩
    · simp
    · by_cases hj : k = j
      · subst j; simp
      · simp [hj]
  rw [h,cost_strip,cost_strip]
  refine ⟨target_mem _ _,?_⟩
  have hle : U.card ≤ n := by simpa using card_le_univ U
  have hp : 0 < U.card := card_pos.mpr ⟨i,hi⟩
  rw [card_erase_of_mem hi, show n - (U.card - 1) = (n-U.card)+1 by omega,pow_succ']

def sources (n : ℕ) := univ.filter (source (n := n))
def targets (n : ℕ) := univ.filter (target (n := n))

lemma source_total (n : ℕ) (q r k : ℝ) :
    ∑ A ∈ sources n, (k * cost q A)^r = 2^n * k^r := by
  have he : sources n = univ.image (srcSet (n := n)) := by
    ext A
    simp only [sources,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro ha
      obtain ⟨U,rfl⟩ := describe_source ha
      exact ⟨U,rfl⟩
    · rintro ⟨U,rfl⟩; exact source_mem U
  rw [he,sum_image src_inj.injOn]
  simp [cost_src]

lemma strip_total (n : ℕ) (q : ℝ) :
    (∑ U : Finset (Fin n), q^(n-U.card)) = (1+q)^n := by
  have he := Finset.prod_add (fun _ => (1:ℝ)) (fun _ => q) (univ : Finset (Fin n))
  simpa [prod_const,card_sdiff_of_subset] using he.symm

lemma target_total (n : ℕ) {q : ℝ} (hq : 0 < q) :
    (∑ B ∈ targets n, cost q B) ≤ 3*(1+q)^n := by
  let g := fun x : Fin 3 × Finset (Fin n) => strip x.1 x.2
  have he : targets n = univ.image g := by
    ext B
    simp only [targets,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro ht
      obtain ⟨k,U,rfl⟩ := target_strip ht
      exact ⟨(k,U),rfl⟩
    · rintro ⟨⟨j,U⟩,rfl⟩; exact target_mem _ _
  rw [he]
  apply (sum_image_le_of_nonneg (s := univ) (g := g) (f := cost q)
    (fun _ _ => pow_nonneg hq.le _)).trans
  rw [Fintype.sum_prod_type]
  simp [g,cost_strip,strip_total]

theorem obstruction {q r k : ℝ} (hq : 0 < q) (hr : 1 ≤ r)
    (hq' : (1+q)^r < 2) (hk : 0 < k) :
    ∃ n : ℕ, 0 < n ∧
      (∑ B ∈ targets n, cost q B)^r < ∑ A ∈ sources n, (k * cost q A)^r := by
  have hp : 0 < (1+q)^r := Real.rpow_pos_of_pos (by linarith) _
  have hlt : (1+q)^r / 2 < 1 := by linarith
  have hp' : 0 < k^r / 3^r := by positivity
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hp' hlt
  let n := m+1
  have h : ((1+q)^r / 2)^n < k^r / 3^r := by
    dsimp only [n]
    rw [pow_succ]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hlt.le) hm
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity)] at h
  refine ⟨n,Nat.succ_pos _,?_⟩
  rw [source_total]
  apply lt_of_le_of_lt (rpow_le_rpow
    (sum_nonneg fun _ _ => pow_nonneg hq.le _) (target_total n hq) (by linarith : 0 ≤ r))
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity),
    Real.rpow_natCast_mul (by linarith : (0:ℝ) ≤ 1+q) n r |>.symm,
    mul_comm (n:ℝ),Real.rpow_mul_natCast (by linarith : (0:ℝ) ≤ 1+q)]
  linarith only [h]

end RC.Barrier
