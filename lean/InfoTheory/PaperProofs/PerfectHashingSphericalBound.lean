import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.CodeGeometry
import Lean.Util.CollectAxioms

/-! Puncturing, local kernels, and the weighted Hansel geometry for the
spherical bound on perfect hashing. -/

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

run_cmd do
  for result in #[``kernel_eq_projection, ``kernel_entries, ``kernel_posSemidef, ``kernel_rank,
      ``kernel_distance, ``kernel_mean_diagonal, ``marginalVariance_bound, ``localGap_posSemidef,
      ``kernel_uniform_square, ``localGap_singular_row_three, ``localGap_singular_row_four,
      ``balanced_puncturing, ``symbolFrequency_sum, ``admissible_of_balanced, ``weighted_hansel_four,
      ``totalKernel_hansel, ``totalKernel_mean_diagonal, ``diagonalSelection_card] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
