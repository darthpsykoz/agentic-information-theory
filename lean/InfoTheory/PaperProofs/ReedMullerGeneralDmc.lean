import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.Bhattacharyya
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.RestrictionMarginal

/-! Formal components of Reed–Muller achievability on binary-input DMCs. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

run_cmd do
  for result in #[``bhattacharyya_lt_one_iff_uniformMI_pos, ``pairwise_likelihood_error_le,
      ``jointRestrictionProbability, ``jointRestrictionProbability_eq_mass,
      ``jointRestriction_conditional_factorization] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
