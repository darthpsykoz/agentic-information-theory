import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.K4

/-! Verified finite-dimensional results for locally recoverable codes with availability. -/

namespace InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore

run_cmd do
  for result in #[``twice_length_le_local_check_rank, ``dimension_le_local_check_rank,
      ``j_le_local_check_rank,
      ``twice_dimension_le_length, ``dimension_eq_zero_of_length_le_two,
      ``hasTwoRepairs_bot, ``three_le_weight_of_nonzero, ``finrank_k4Code,
      ``hasTwoRepairs_k4Code, ``exists_weight_three_k4Code,
      ``exists_optimal_dimension_length_six_mul] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore
