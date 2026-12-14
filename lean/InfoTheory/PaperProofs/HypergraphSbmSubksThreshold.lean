import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Overlap
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.GaussianBox
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Likelihood

/-! Checked components of the sub-Kesten–Stigum recovery criterion. -/

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

run_cmd do
  for result in #[``matrix_eq_uniform_of_perm_sum_le, ``gaussian_box_lower_bound,
      ``gaussianEntropy_eq_integral_gaussianReal,
      ``finite_kl_decomposition, ``bernoulliKL_le_chiSquare,
      ``edgeLikelihood_strictAnti_background, ``edgeLikelihood_maximized_at_ks_boundary] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
