import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Budgets
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Spectral
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.PlantedLaw
import Lean

/-! Finite algebra and scalar checks for the Boolean external information lift. -/

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

run_cmd do
  for result in #[``scalar_small_error, ``scalar_hash_cost, ``scalar_success,
      ``gadgetInput_card, ``gadgetKernel_rows, ``gadgetKernel_columns,
      ``gadget_likelihood_single, ``gadget_fiber_half, ``plantedLikelihood_factor,
      ``plantedLikelihood_expand, ``walsh_orthogonal, ``walsh_sq_sum, ``gadgetAverage_factor,
      ``gadgetAverage_sq_sum, ``gadgetAverage_contraction, ``gadgetAverage_contraction_attained,
      ``plantedTable_pmf_eq_null_mul, ``plantedTable_fixes_valid_bit, ``liftedBit_eq_planted] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
