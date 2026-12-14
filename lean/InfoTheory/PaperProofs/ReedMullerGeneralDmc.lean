import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.Bhattacharyya
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.JointProjection
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.RestrictionDimension

/-! Formal components of Reed–Muller achievability on binary-input DMCs. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

run_cmd do
  for result in #[``bhattacharyya_lt_one_iff_uniformMI_pos, ``pairwise_likelihood_error_le,
      ``jointRestrictionProbability, ``jointRestrictionProbability_eq_mass,
      ``jointRestriction_conditional_factorization, ``jointAtomMass_eq_probability,
      ``jointProjection_comp, ``reedMullerCode_comp_linear_dimensions,
      ``restrictCodeword_surjective, ``jointRestrictionProbability_eq_lowerDimension] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
