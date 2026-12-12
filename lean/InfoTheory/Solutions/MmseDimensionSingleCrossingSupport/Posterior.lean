import InfoTheory.Known.Certificates.MmseDimensionSingleCrossing

/-!
The Gaussian likelihood factors through the transposed observation and the Gram matrix.
The pointwise least-squares identity then applies to any linear projection of the
finite-input posterior, including a posterior formed by stacking two observations.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.MmseDimensionSingleCrossingSupport

open InfoTheory.Problems.MmseDimensionSingleCrossing
open InfoTheory.Known.Certificates.MmseDimensionSingleCrossing (stdGaussPdf_pos)

/-- Gaussian likelihood with the positive, input-independent density factor removed. -/
noncomputable def canonicalLikelihood {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (u x : Fin d → ℝ) : ℝ :=
  Real.exp ((∑ i, u i * x i) - (1 / 2 : ℝ) * ∑ i, x i * matVecMul S x i)

private theorem transpose_statistic {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (x y : Fin d → ℝ) :
    ∑ i, matVecMul H.transpose y i * x i = ∑ j, y j * matVecMul H x j := by
  simp only [matVecMul, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

private theorem gram_quadratic {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    ∑ i, x i * matVecMul (gramMat H) x i = ∑ j, (matVecMul H x j) ^ 2 := by
  have h (i : Fin d) : matVecMul (gramMat H) x i =
      matVecMul H.transpose (matVecMul H x) i := by
    simp only [matVecMul, gramMat, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
  simp_rw [h, mul_comm (x _) (matVecMul H.transpose (matVecMul H x) _)]
  rw [transpose_statistic]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- Exact factorization of the frozen Gaussian density, valid also for singular channels. -/
theorem stdGaussPdf_shift_eq_canonical {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (x y : Fin d → ℝ) :
    stdGaussPdf d (fun j => y j - matVecMul H x j) =
      stdGaussPdf d y * canonicalLikelihood (gramMat H) (matVecMul H.transpose y) x := by
  rw [canonicalLikelihood, transpose_statistic, gram_quadratic]
  simp only [stdGaussPdf, mul_assoc, ← Real.exp_add]
  congr 2
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private theorem weighted_mean_scale {ι : Type*} [Fintype ι] (w z : ι → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    (∑ i, (c * w i) * z i) / (∑ i, c * w i) = (∑ i, w i * z i) / ∑ i, w i := by
  simp only [mul_assoc, ← Finset.mul_sum, mul_div_mul_left _ _ hc]

/-- The frozen posterior mean depends on the observation through `Hᵀ y` and on the
channel through `Hᵀ H`. -/
theorem postMean_eq_canonical {d k : ℕ} (P : ProbDist (Fin k)) (xs : Fin k → Fin d → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℝ) (a : Fin d) :
    postMean P xs H y a =
      (∑ i, P.pmf i * canonicalLikelihood (gramMat H) (matVecMul H.transpose y) (xs i) * xs i a) /
        (∑ i, P.pmf i * canonicalLikelihood (gramMat H) (matVecMul H.transpose y) (xs i)) := by
  simp only [postMean, stdGaussPdf_shift_eq_canonical,
    mul_left_comm (P.pmf _) (stdGaussPdf d y)]
  exact weighted_mean_scale _ _ (ne_of_gt (stdGaussPdf_pos d y))

/-- Combining independent likelihood factors adds both canonical parameters. -/
theorem canonicalLikelihood_add {d : ℕ} (S T : Matrix (Fin d) (Fin d) ℝ)
    (u v x : Fin d → ℝ) :
    canonicalLikelihood (S + T) (u + v) x = canonicalLikelihood S u x * canonicalLikelihood T v x := by
  have h (i : Fin d) : matVecMul (S + T) x i = matVecMul S x i + matVecMul T x i := by
    simp only [matVecMul, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  simp only [canonicalLikelihood, Pi.add_apply, h, mul_add, add_mul, Finset.sum_add_distrib,
    ← Real.exp_add]
  congr 1
  ring

/-- The normalized posterior for two observations depends on the sum of the two
Gram matrices and the sum of the two transposed observations. -/
theorem joint_postMean_eq_canonical {d k : ℕ} (P : ProbDist (Fin k))
    (xs : Fin k → Fin d → ℝ) (H B : Matrix (Fin d) (Fin d) ℝ)
    (y w : Fin d → ℝ) (a : Fin d) :
    let ℓ i := P.pmf i * stdGaussPdf d (y - matVecMul H (xs i)) *
      stdGaussPdf d (w - matVecMul B (xs i))
    let u := matVecMul H.transpose y + matVecMul B.transpose w
    let S := gramMat H + gramMat B
    (∑ i, ℓ i * xs i a) / (∑ i, ℓ i) =
      (∑ i, P.pmf i * canonicalLikelihood S u (xs i) * xs i a) /
        (∑ i, P.pmf i * canonicalLikelihood S u (xs i)) := by
  dsimp only
  have h (i : Fin k) :
      P.pmf i * stdGaussPdf d (y - matVecMul H (xs i)) *
        stdGaussPdf d (w - matVecMul B (xs i)) =
      (stdGaussPdf d y * stdGaussPdf d w) *
        (P.pmf i * canonicalLikelihood (gramMat H + gramMat B)
          (matVecMul H.transpose y + matVecMul B.transpose w) (xs i)) := by
    change P.pmf i * stdGaussPdf d (fun j => y j - matVecMul H (xs i) j) *
      stdGaussPdf d (fun j => w j - matVecMul B (xs i) j) = _
    rw [stdGaussPdf_shift_eq_canonical, stdGaussPdf_shift_eq_canonical, canonicalLikelihood_add]
    ring
  simp only [h]
  exact weighted_mean_scale _ _ (ne_of_gt (mul_pos (stdGaussPdf_pos d y) (stdGaussPdf_pos d w)))

/-- A finite weighted mean minimizes squared loss, with an exact excess loss term. -/
theorem weighted_sq_loss_decomposition {ι : Type*} [Fintype ι] (w z : ι → ℝ) (a : ℝ)
    (hw : (∑ i, w i) ≠ 0) :
    let m := (∑ i, w i * z i) / ∑ i, w i
    ∑ i, w i * (z i - a) ^ 2 = ∑ i, w i * (z i - m) ^ 2 + (∑ i, w i) * (a - m) ^ 2 := by
  dsimp only
  let m := (∑ i, w i * z i) / ∑ i, w i
  change ∑ i, w i * (z i - a) ^ 2 = ∑ i, w i * (z i - m) ^ 2 + (∑ i, w i) * (a - m) ^ 2
  have hm : ∑ i, w i * (z i - m) = 0 := by
    rw [show (∑ i, w i * (z i - m)) = (∑ i, w i * z i) - (∑ i, w i) * m by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]]
    rw [mul_comm _ m, div_mul_cancel₀ _ hw, sub_self]
  calc
    _ = ∑ i, (w i * (z i - m) ^ 2 + w i * (a - m) ^ 2 -
        2 * (a - m) * (w i * (z i - m))) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hm, mul_zero, sub_zero]

run_cmd do
  for decl in #[``canonicalLikelihood, ``stdGaussPdf_shift_eq_canonical, ``postMean_eq_canonical,
      ``canonicalLikelihood_add, ``joint_postMean_eq_canonical, ``weighted_sq_loss_decomposition] do
    let extra := (← Lean.collectAxioms decl).filter
      (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless extra.isEmpty do
      throwError "{decl} depends on unexpected axioms {extra}"

end InfoTheory.Solutions.MmseDimensionSingleCrossingSupport
