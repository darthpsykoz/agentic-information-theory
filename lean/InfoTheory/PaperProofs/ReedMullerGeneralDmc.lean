import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.Bhattacharyya
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.LatticeDecomposition
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.BinomialRate
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.ProductHypercontractivity
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.ProductMarginal

/-! Formal components of Reed–Muller achievability on binary-input DMCs. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

run_cmd do
  for result in #[``bhattacharyya_lt_one_iff_uniformMI_pos, ``pairwise_likelihood_error_le,
      ``jointRestrictionProbability, ``jointRestrictionProbability_eq_mass,
      ``jointRestriction_conditional_factorization, ``jointAtomMass_eq_probability,
      ``jointProjection_comp, ``reedMullerCode_comp_linear_dimensions,
      ``restrictCodeword_surjective, ``jointRestrictionProbability_eq_lowerDimension,
      ``choose_le_two_pow_div_sqrt, ``binomialRate_pascal_step,
      ``rmLatticeDecomposition, ``hyperplane_energy_eq, ``hyperplane_energy_formula, ``hyperplane_energy_le,
      ``one_site_fourth_moment, ``elementary_product_hypercontractivity_on_support,
      ``reedMullerCode_eq_top_of_dimension_le, ``jointRestrictionProbability_eq_product] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
