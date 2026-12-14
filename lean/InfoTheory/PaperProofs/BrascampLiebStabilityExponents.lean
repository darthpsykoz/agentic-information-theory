import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.Examples
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.TwoScale
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.TransportTest

/-! Verified components of the entropic Brascamp–Lieb stability classification. -/

namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents

run_cmd do
  for result in #[``exists_normal_polymatroid_minorant, ``commutingConstant_attained,
      ``touchingWeight_gt_one, ``commutingConstant_pos,
      ``blockTotalCorrelation_le_commutingConstant_deficit, ``commutingConstant_step_sharp,
      ``one_block_deficit_eq_zero, ``loomisWhitney_subset_ratio,
      ``commutingConstant_loomisWhitney, ``strictProperSubset_data_and_ratios,
      ``commutingConstant_strictProperSubset, ``twoScale_variance, ``broadScale_lt,
      ``twoScale_mean_lt, ``twoScale_neg_mean_log_gt, ``scale_label_deficit_le,
      ``binEntropy_tendsto_right_zero, ``twoScale_kl_lower_tendsto_atTop,
      ``commuting_transport_margin,
      ``abs_minAbsTest_sub_le, ``minAbsTest_l2_le_add_rootWasserstein] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
