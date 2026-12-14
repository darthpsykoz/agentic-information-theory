import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianObservation
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! The standard Gaussian small-ball bound with the manuscript's explicit constant. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

open InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem standardGaussian_eq_gaussianBlock (n : ℕ) :
    stdGaussian (Block n) = gaussianBlock n 1 := by
  unfold gaussianBlock InfoTheory.awgnNoise
  rw [Real.toNNReal_one, ← map_pi_eq_stdGaussian]
  rfl

/-- Lemma 7, using a normalized Gaussian density at variance (r^2/n). -/
theorem gaussian_smallBall {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    stdGaussian (Block n) (Metric.closedBall 0 r) ≤
      ENNReal.ofReal ((r * sqrt (exp 1) / sqrt n)^n) := by
  let v : ℝ := r^2 / n
  let C : ℝ := (r * sqrt (exp 1) / sqrt n)^n
  let B := Metric.closedBall (0 : Block n) r
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : 0 < v := by dsimp [v]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hπ : (0 : ℝ) < 2*π := by positivity
  have hunit : 0 < sqrt (2*π) := sqrt_pos_of_pos hπ
  have hstd : sqrt (exp 1) = exp (1/2) := by rw [sqrt_eq_rpow, rpow_def_of_pos (exp_pos _), log_exp, one_mul]
  have hs : sqrt v = r / sqrt n := by dsimp [v]; rw [sqrt_div (sq_nonneg _), sqrt_sq hr.le]
  have hmult :
      C * (1 / sqrt (2*π*v))^n * exp (-(n : ℝ)/2) = (1/sqrt (2*π))^n := by
    have hbase : r * sqrt (exp 1) / sqrt n * (1 / sqrt (2*π*v)) =
        exp (1/2) * (1/sqrt (2*π)) := by
      rw [sqrt_mul hπ.le, hstd, hs]
      field_simp [hr.ne', hunit.ne', (sqrt_pos_of_pos hnR).ne']
    dsimp [C]
    rw [← mul_pow, hbase, mul_pow, ← exp_nat_mul]
    rw [mul_comm (exp ((n : ℝ)*(1/2))), mul_assoc, ← exp_add]
    rw [show (n : ℝ)*(1/2) + -(n : ℝ)/2 = 0 by ring, exp_zero, mul_one]
  have hpoint : ∀ x ∈ B, gaussianBlockDensity 1 x ≤ C * gaussianBlockDensity v x := by
    intro x hx
    have hxR : ‖x‖ ≤ r := by simpa [B, dist_zero_right] using hx
    have hsq : ‖x‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _) hxR 2
    have hexp : exp (-(n : ℝ)/2) ≤ exp (-‖x‖^2/(2*v)) := by
      apply exp_le_exp.mpr
      apply (le_div_iff₀ (by positivity : 0 < 2*v)).mpr
      have hnv : v * n = r^2 := by dsimp [v]; field_simp
      nlinarith only [hsq, hnv]
    unfold gaussianBlockDensity
    simp only [finrank_euclideanSpace_fin, mul_one]
    calc
      _ ≤ (1/sqrt (2*π))^n * 1 := by
        gcongr
        exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
      _ = C * (1 / sqrt (2*π*v))^n * exp (-(n : ℝ)/2) := by rw [mul_one, hmult]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hd : Measurable (fun x : Block n => ENNReal.ofReal (gaussianBlockDensity v x)) :=
    (continuous_gaussianBlockDensity v).measurable.ennreal_ofReal
  have hmeas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  letI : IsProbabilityMeasure (gaussianBlock n v) := by
    unfold gaussianBlock InfoTheory.awgnNoise
    infer_instance
  change stdGaussian (Block n) B ≤ ENNReal.ofReal C
  rw [standardGaussian_eq_gaussianBlock, gaussianBlock_eq_density n one_pos, withDensity_apply _ hmeas]
  calc
    _ ≤ ∫⁻ x in B, ENNReal.ofReal C * ENNReal.ofReal (gaussianBlockDensity v x) := by
      apply setLIntegral_mono' hmeas
      intro x hx
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (hpoint x hx)
    _ = ENNReal.ofReal C * gaussianBlock n v B := by
      rw [lintegral_const_mul _ hd, gaussianBlock_eq_density n hv, withDensity_apply _ hmeas]
    _ ≤ ENNReal.ofReal C := by
      have hprob : gaussianBlock n v B ≤ 1 := prob_le_one
      calc
        _ ≤ ENNReal.ofReal C * 1 := by gcongr
        _ = _ := mul_one _

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
