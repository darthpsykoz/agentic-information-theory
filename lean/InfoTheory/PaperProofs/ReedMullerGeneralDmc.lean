import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.Bhattacharyya
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.LatticeDecomposition
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.BinomialRate
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.ProductHypercontractivity
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.ProductMarginal
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.SmallEventHyperplane
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.EntropyInitializationPosterior
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.DirectionalAsymptotics
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.MonomialBasis
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.MinimumDistance
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.BitErrorDecay
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.ListMiss
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.WeightShells
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.CapacityAchievability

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
      ``reedMullerCode_eq_top_of_dimension_le, ``jointRestrictionProbability_eq_product,
      ``exists_jointRestriction_of_productConfig, ``jointExpectation_eq_configExpectation_of_usesSubspace,
      ``lowLatticeSum_moment_eq_product, ``lowLatticeSum_hypercontractive,
      ``hypercontractive_small_event_hyperplane_bound, ``jointOrigin_fiber_expectation,
      ``uniform_origin_bit, ``extrinsicPosterior_tower, ``extrinsic_origin_projection,
      ``extrinsic_bit_map_optimal, ``extrinsic_bit_map_formula, ``extrinsic_joint_posterior_invariant,
      ``extrinsic_error_indicator_invariant, ``jointExpectation_restrict_support,
      ``supportProjection_restrict_support, ``supportInner_projection_intersection,
      ``two_hyperplane_error_product_le, ``three_hyperplane_error_recursion,
      ``extrinsic_inner_tower, ``two_hyperplane_variance_recursion,
      ``mean_abs_extrinsic_posterior_le_sqrt, ``first_phase_bit_error_le,
      ``three_hyperplane_error_iterate, ``finite_two_phase_bit_error_bound,
      ``reedMullerJointLaw_pmf, ``rm_output_entropy_le_leave_one_out_sum, ``extrinsic_bit_error_ge_one_sub_sqrt,
      ``reedMullerCode_comp_affine, ``reedMullerOutputLaw_map_translate, ``rm_leave_one_out_sum_ge_uniform_info,
      ``rm_leave_one_out_sum_eq_origin_mul, ``origin_output_mutualInfo_ge_info_sub_rate,
      ``origin_output_mutualInfo_le_bit, ``originSignOutputPairLaw_mutualInfo_eq,
      ``origin_bit_mutualInfo_le_mean_abs, ``reed_muller_entropy_initialization, ``reed_muller_secondMoment_ge_gap_sq,
      ``sampledDerivative_eq_subspaceDerivative, ``sampledDerivative_compress,
      ``directional_bad_frame_card_le, ``low_weight_derivative_majority, ``rm_low_weight_log_le_directional,
      ``binomial_cumulative_lower_tail, ``reed_muller_directional_derivative_weight_enumerator,
      ``reed_muller_directional_derivative_weight_enumerator_uniform,
      ``reedMullerMonomialBasis_apply, ``reedMuller_finrank_eq_binomial_sum,
      ``reedMuller_rate_eq_binomial_cdf, ``reedMuller_minimum_weight,
      ``binomialRate_add_reflected, ``eventual_order_window_of_binomial_rate_limit, ``binomialRate_drift,
      ``eventual_first_phase_endpoint, ``eventual_second_phase_factor, ``eventual_boosting_initialization,
      ``reed_muller_extrinsic_bit_map_error_decay, ``jointState_translate_expectation,
      ``extrinsicHardWord_expected_distance, ``extrinsicHardWord_list_miss_le,
      ``rm_competitor_shell_sum, ``rm_competitor_shell_sum_zero, ``rmListDecoder_error_le,
      ``rmOptimalBlockError_le, ``rmBlockError_eq_decoderRisk, ``reed_muller_map_error_decay,
      ``reed_muller_uniform_input_achievability] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
