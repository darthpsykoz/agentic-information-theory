import InfoTheory.Solutions.PerfectHashingFourCapacitySupport.LocalMatrix
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases

/-! The four-symbol frequency-adapted kernels of Lemma 5. -/

open scoped BigOperators Matrix
open Matrix Module InfoTheory.Solutions.PerfectHashingFourCapacitySupport

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

/-- Membership in the manuscript's probability polytope. -/
def AdmissibleMarginal (p : Fin 4 → ℝ) : Prop :=
  (∑ a, p a = 1) ∧ ∀ a, (9/50 : ℝ) ≤ p a

/-- The marginal after subtracting the uniform distribution. -/
noncomputable def centered (p : Fin 4 → ℝ) (a : Fin 4) : ℝ := p a - 1/4

/-- Squared Euclidean distance of the marginal from the uniform distribution. -/
noncomputable def marginalVariance (p : Fin 4 → ℝ) : ℝ := variance (centered p)

/-- The kernel in the paper, expressed by its entry formula. -/
noncomputable def kernel (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  localKernel (centered p)

/-- The four permitted pairs in Table III. -/
def SchurRow (b c : ℝ) : Prop :=
  (b = 1.14 ∧ c = 69.54) ∨ (b = 1.1 ∧ c = 66.25) ∨
    (b = 1 ∧ c = 59.2) ∨ (b = 0 ∧ c = 28)

private theorem centered_sum {p : Fin 4 → ℝ} (h : AdmissibleMarginal p) :
    ∑ a, centered p a = 0 := by
  simp [centered, Finset.sum_sub_distrib, h.1, nsmul_eq_mul]

private theorem centered_lower {p : Fin 4 → ℝ} (h : AdmissibleMarginal p) (i : Fin 4) :
    -(7/100 : ℝ) ≤ centered p i := by
  unfold centered
  linarith [h.2 i]

private theorem centered_upper {p : Fin 4 → ℝ} (h : AdmissibleMarginal p) (i : Fin 4) :
    centered p i ≤ 21/100 := by
  have hs := centered_sum h
  simp only [Fin.sum_univ_four] at hs
  have hc : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  rcases hc i with rfl | rfl | rfl | rfl <;>
    linarith only [hs, centered_lower h 0, centered_lower h 1,
      centered_lower h 2, centered_lower h 3]

theorem kernel_eq_projection {p : Fin 4 → ℝ} (h : AdmissibleMarginal p) :
    let P : Matrix (Fin 4) (Fin 4) ℝ := 1 - Matrix.of (fun _ _ => 1/4)
    kernel p = (4 : ℝ) • (P * Matrix.diagonal (fun i => 1 - 4 * centered p i) * P) :=
  localKernel_eq_projection _ (centered_sum h)

theorem kernel_entries {p : Fin 4 → ℝ} (h : AdmissibleMarginal p) :
    (∀ a, kernel p a a = 3 - 8 * centered p a ∧ (132/100 : ℝ) ≤ kernel p a a) ∧
      ∀ a b, a ≠ b → kernel p a b = -1 + 4 * (centered p a + centered p b) := by
  constructor
  · intro a
    have he : kernel p a a = 3 - 8 * centered p a := by simp [kernel, localKernel]
    exact ⟨he, by rw [he]; linarith only [centered_upper h a]⟩
  · intro a b hab
    simp [kernel, localKernel, hab]

theorem kernel_posSemidef {p : Fin 4 → ℝ} (h : AdmissibleMarginal p) :
    (kernel p).PosSemidef := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := 1 - Matrix.of (fun _ _ => 1/4)
  have hP : Pᴴ = P := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [P]
    · simp [P, hij, Ne.symm hij]
  have hD : (Matrix.diagonal (fun i => 1 - 4 * centered p i)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i => by linarith only [centered_upper h i]
  have hh := (hD.conjTranspose_mul_mul_same P).smul (show 0 ≤ (4 : ℝ) by norm_num)
  rwa [hP, ← kernel_eq_projection h] at hh

private theorem kernel_mulVec_ones {p : Fin 4 → ℝ} (h : AdmissibleMarginal p) :
    kernel p *ᵥ (fun _ => 1) = 0 := by
  have hs := centered_sum h
  simp only [Fin.sum_univ_four] at hs
  funext a
  fin_cases a <;>
    norm_num [kernel, localKernel, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    linarith only [hs]

private theorem kernel_principal_minor {p : Fin 4 → ℝ} (h : AdmissibleMarginal p) :
    ((kernel p).submatrix Fin.castSucc Fin.castSucc).det ≠ 0 := by
  let e := centered p
  let d (i : Fin 4) := 1 - 4 * e i
  have hp (i : Fin 4) : 0 < d i := by dsimp [d, e]; linarith only [centered_upper h i]
  have he : e 3 = -e 0-e 1-e 2 := by
    have hs := centered_sum h
    simp only [Fin.sum_univ_four] at hs
    dsimp [e]
    linarith
  have hd : ((kernel p).submatrix Fin.castSucc Fin.castSucc).det =
      4 * (d 0 * d 1 * d 2 + d 0 * d 1 * d 3 + d 0 * d 2 * d 3 + d 1 * d 2 * d 3) := by
    rw [Matrix.det_fin_three]
    norm_num [Matrix.submatrix_apply, kernel, localKernel, d]
    change _ = 4 * ((1-4*e 0)*(1-4*e 1)*(1-4*e 2) +
      (1-4*e 0)*(1-4*e 1)*(1-4*e 3) + (1-4*e 0)*(1-4*e 2)*(1-4*e 3) +
      (1-4*e 1)*(1-4*e 2)*(1-4*e 3))
    rw [he]
    dsimp [e]
    ring
  rw [hd]
  exact (mul_pos (by norm_num) (add_pos (add_pos (add_pos
    (mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)) (mul_pos (mul_pos (hp 0) (hp 1)) (hp 3)))
    (mul_pos (mul_pos (hp 0) (hp 2)) (hp 3))) (mul_pos (mul_pos (hp 1) (hp 2)) (hp 3)))).ne'

theorem kernel_rank {p : Fin 4 → ℝ} (h : AdmissibleMarginal p) : (kernel p).rank = 3 := by
  have h₃ := Matrix.rank_of_det_ne_zero (kernel_principal_minor h)
  rw [Fintype.card_fin] at h₃
  have hl := Matrix.rank_submatrix_le (kernel p) Fin.castSucc Fin.castSucc
  rw [h₃] at hl
  have hk : 0 < finrank ℝ (LinearMap.ker (kernel p).mulVecLin) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    let u : LinearMap.ker (kernel p).mulVecLin :=
      ⟨fun _ => 1, LinearMap.mem_ker.mpr (kernel_mulVec_ones h)⟩
    refine ⟨u, fun he => ?_⟩
    have hh := congrArg (fun x : LinearMap.ker (kernel p).mulVecLin => x.val 0) he
    exact one_ne_zero hh
  have hf := (kernel p).mulVecLin.finrank_range_add_finrank_ker
  change (kernel p).rank + _ = _ at hf
  simp only [finrank_pi, Fintype.card_fin] at hf
  omega

/-- The factor of 16 relating the squared kernel distance to the Hansel weight. -/
theorem kernel_distance {p : Fin 4 → ℝ} (h : AdmissibleMarginal p)
    {a b : Fin 4} (hab : a ≠ b) :
    kernel p a a + kernel p b b - 2 * kernel p a b = 16 * (1 - p a - p b) := by
  rw [((kernel_entries h).1 a).1, ((kernel_entries h).1 b).1, (kernel_entries h).2 a b hab]
  unfold centered
  ring

theorem kernel_mean_diagonal {p : Fin 4 → ℝ} (h : AdmissibleMarginal p) :
    ∑ a, p a * kernel p a a = 3 - 8 * marginalVariance p := by
  have hs := centered_sum h
  have he (a : Fin 4) : p a * kernel p a a =
      3 * p a - 8 * centered p a ^ 2 - 2 * centered p a := by
    rw [((kernel_entries h).1 a).1]
    unfold centered
    ring
  simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, h.1, centered_sum h]
  simp [marginalVariance, variance]

theorem marginalVariance_bound {p : Fin 4 → ℝ} (h : AdmissibleMarginal p) :
    marginalVariance p ≤ 147/2500 := by
  let u (i : Fin 4) := centered p i + 7/100
  have hu (i : Fin 4) : 0 ≤ u i := by
    dsimp [u]
    linarith only [centered_lower h i]
  have hs : ∑ i, u i = (7/25 : ℝ) := by
    simp [u, Finset.sum_add_distrib, centered_sum h, nsmul_eq_mul]
    norm_num
  have hle (i : Fin 4) : u i ≤ 7/25 := by
    rw [← hs]
    exact Finset.single_le_sum (fun j _ => hu j) (Finset.mem_univ i)
  have hh : (∑ i, u i ^ 2) ≤ (7/25 : ℝ)^2 := by
    calc
      _ ≤ ∑ i, (7/25 : ℝ) * u i := Finset.sum_le_sum fun i _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hle i) (hu i)
      _ = _ := by rw [← Finset.mul_sum, hs]; ring
  have he (i : Fin 4) : u i ^ 2 = centered p i ^2 + (14/100)*centered p i + 49/10000 := by
    simp [u]; ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, centered_sum h, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  unfold marginalVariance variance
  linarith

/-- The Schur-square gap at one admissible marginal and one table row. -/
noncomputable def localGap (p : Fin 4 → ℝ) (b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.hadamard (kernel p) (kernel p) - b • kernel p -
    Matrix.of (fun _ _ => 3-c*marginalVariance p)

theorem localGap_posSemidef {p : Fin 4 → ℝ} (hp : AdmissibleMarginal p)
    {b c : ℝ} (hrow : SchurRow b c) : (localGap p b c).PosSemidef :=
  localKernel_hadamard_posSemidef _ (centered_sum hp) (centered_lower hp) _ _ hrow

theorem kernel_uniform_square :
    let K := kernel (fun _ => 1/4)
    Matrix.hadamard K K = (2 : ℝ) • K + Matrix.of (fun _ _ => 3) := by
  dsimp only
  ext i j
  by_cases hij : i = j <;>
    norm_num [kernel, localKernel, centered, Matrix.hadamard_apply, hij]

theorem localGap_singular_row_three :
    (localGap ![5/22, 5/22, 5/22, 7/22] 1 59.2).det = 0 := by
  have he : localGap ![5/22, 5/22, 5/22, 7/22] 1 59.2 *ᵥ ![3,3,3,11] = 0 := by
    funext i
    fin_cases i <;>
      norm_num [localGap, kernel, localKernel, centered, marginalVariance, variance,
        Matrix.hadamard_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors he
    (i := 0) (mem_nonZeroDivisors_of_ne_zero (by norm_num))

theorem localGap_singular_row_four :
    (localGap ![1/5, 1/5, 1/5, 2/5] 0 28).det = 0 := by
  have he : localGap ![1/5, 1/5, 1/5, 2/5] 0 28 *ᵥ ![1,1,1,5] = 0 := by
    funext i
    fin_cases i <;>
      norm_num [localGap, kernel, localKernel, centered, marginalVariance, variance,
        Matrix.hadamard_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors he
    (i := 0) (mem_nonZeroDivisors_of_ne_zero (by norm_num))

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
