import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Entropy
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Laws
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Hubs
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Envelope
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Testing
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Transition
import Lean

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

run_cmd do
  for result in #[``equation_strictConcave, ``equation_endpoint_signs, ``criticalDensity,
      ``criticalEquation_eq_deriv, ``criticalDensity_identities, ``criticalConstants_positive,
      ``criticalEntropyInequalities, ``null_walsh_mean, ``planted_walsh_mean, ``conditional_walsh_mean,
      ``null_walsh_orthogonal, ``block_chi_square_mass,
      ``hub_count_ge_width, ``hubContinuous_minimum, ``hubParameter_lower, ``universalEntropyEnvelope,
      ``chebyshev_midpoint, ``midpoint_tests_of_ratio_tendsto, ``transition_from_fixed_offsets] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
