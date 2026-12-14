import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.GaussianScaling
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Transport
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.WaterFilling
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.ZeroRate
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.ScalarGeometry

/-! Formal components of the Gaussian distributed testing affine bridge. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- The first affine-bridge inequality for the actual Gaussian block
channels. The probability measure `pm` is the message law and `px`
gives the shared conditional input law. -/
theorem gaussian_block_kl_le_mean_transportCost {n : ℕ} {M : Type*} [MeasurableSpace M]
    (pm : Measure M) [IsProbabilityMeasure pm] (px : Kernel M (Fin n → ℝ)) [IsMarkovKernel px]
    (a b : ℝ) :
    let p := gaussianBlockKernel n a (1 - a ^ 2).toNNReal
    let q := gaussianBlockKernel n b (1 - b ^ 2).toNNReal
    (1 / (n : ℝ≥0∞)) * klDiv (pm ⊗ₘ (p ∘ₖ px)) (pm ⊗ₘ (q ∘ₖ px)) ≤
      (1 / (n : ℝ≥0∞)) * (∫⁻ m, transportCost (px m) ((p ∘ₖ px) m) q ∂pm) := by
  intro p q
  exact mul_le_mul_right (klDiv_le_mean_transportCost pm px (p ∘ₖ px) q) _

run_cmd do
  for result in #[``blockGaussianLaw, ``gaussianBlockKernel, ``gaussianBlockKernel_apply,
      ``blockRescale, ``blockGaussianLaw_rescale,
      ``correlation_block_rescale, ``alternative_block_becomes_heat_kernel, ``klDiv_rescale_observation,
      ``klDiv_common_marginal_eq_lintegral, ``transportCost,
      ``klDiv_le_transportCost, ``klDiv_le_mean_transportCost, ``gaussian_block_kl_le_mean_transportCost,
      ``gaussianHanValue, ``hasDerivAt_gaussianHanValue_tad, ``tadWaterRate_optimal,
      ``existsUnique_tadWaterLevel, ``gaussianTad_waterFilling, ``bridge_zeroRate_ratios,
      ``bridgeCovariance_stationary, ``gaussianHanValue_antidiagonal,
      ``hasDerivAt_gaussianHanValue, ``gaussian_scalar_rate_parameter] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
