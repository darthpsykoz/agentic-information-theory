import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.ErasureEquivalence
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.LikelihoodBounds
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.QuinticMinorant
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.GaussianCumulants

/-!
# Gaussian erasure and coherent fading dispersion

Operational equivalence for Gaussian erasures and coherent on-off fading.
-/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion

/-- Lemma 3(1), the separated-frequency inequality with the manuscript constant. -/
theorem separatedFrequencyBound (t u q₁ q₂ d L : ℝ)
    (hd : 0 < d) (hg : d ≤ q₂ - q₁) (hq₁ : 0 ≤ q₁) (hL : q₁ ≤ L) :
    d / (2 * (L + 1 + d)) * (|t| + |u|) ≤
      max |t + q₁ * u| |t + q₂ * u| := by
  let a := t + q₁ * u
  let b := t + q₂ * u
  have hL0 : 0 ≤ L := hq₁.trans hL
  have hu : d * |u| ≤ |a| + |b| := by
    calc
      d * |u| ≤ (q₂ - q₁) * |u| := mul_le_mul_of_nonneg_right hg (abs_nonneg _)
      _ = |b - a| := by
        have he : b - a = (q₂ - q₁) * u := by dsimp [a, b]; ring
        rw [he, abs_mul, abs_of_nonneg (hd.le.trans hg)]
      _ ≤ |a| + |b| := (abs_sub_le b 0 a).trans_eq (by rw [sub_zero, zero_sub, abs_neg, add_comm])
  have ht : |t| ≤ |a| + L * |u| := by
    have he : a - q₁ * u = t := by dsimp [a]; ring
    calc
      |t| = |a - q₁ * u| := by rw [he]
      _ ≤ |a| + |q₁ * u| := (abs_sub_le a 0 (q₁ * u)).trans_eq
        (by rw [sub_zero, zero_sub, abs_neg])
      _ ≤ |a| + L * |u| := by
        rw [abs_mul, abs_of_nonneg hq₁]
        linarith [mul_le_mul_of_nonneg_right hL (abs_nonneg u)]
  have ht' := mul_le_mul_of_nonneg_left ht hd.le
  have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ L + 1 by linarith)
  have ha := le_max_left |a| |b|
  have hb := le_max_right |a| |b|
  have hs := mul_le_mul_of_nonneg_left
    (show |a| + |b| ≤ 2 * max |a| |b| by linarith)
    (show 0 ≤ L + 1 + d by linarith)
  change d / (2 * (L + 1 + d)) * (|t| + |u|) ≤ max |a| |b|
  rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < 2 * (L + 1 + d) by positivity)]
  nlinarith [mul_nonneg hd.le (abs_nonneg b)]

run_cmd do
  for decl in [``averageError_eraseObservation, ``erasure_decoder_of_coherent,
      ``achievable_erasure_iff_coherent, ``optimalAverageSize_erasure_eq_coherent, ``finiteCodeLikelihoodConverse,
      ``wideGaussianSquare, ``wideGaussianWeightedLogRatio, ``scaledCauchyFactor,
      ``separatedFrequencyBound, ``cauchyMixtureLogLikelihood, ``wideMixtureLogLikelihood,
      ``quinticProfile_eq_piecewise, ``quinticMinorant_bounds, ``quinticTail,
      ``fadingLogDensity_noise_decomposition, ``gec_actual_thirdCentralMoment,
      ``gec_actual_cumulant_eq_polynomial, ``gecCumulantPolynomial_even,
      ``gecCumulantPolynomial_coeff_six, ``gecCumulantPolynomial_degree,
      ``gec_actual_variance, ``gec_variance_average_and_gap, ``fading_conditional_gaussian_moments] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun a => !#[``propext, ``Classical.choice, ``Quot.sound].contains a
    unless extra.isEmpty do
      throwError "{decl} depends on nonstandard axioms: {extra}"

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion
