import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.Scalar
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.Sharpness
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.GiniScalar

/-! Verified components of the sharp reverse entropy-power inequality. -/

namespace InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

run_cmd do
  for result in #[``scalarPolynomial_bounds, ``scalarPolynomial_zero, ``scalarPolynomial_pos,
      ``normalized_deficit_lower_bound, ``normalized_ratio_le_two, ``max_entropy_of_reverse_power,
      ``logConcaveLineDensity_standardExponential, ``logConcaveLineDensity_reflectedExponential,
      ``opposite_exponential_convolution_pdf, ``diffEntropy_opposite_exponential_sum,
      ``reverse_epi_sharpness_pair, ``gini_gap_of_gain_loss] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant
