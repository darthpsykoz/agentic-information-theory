import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.RankCertificate
import Lean.Util.CollectAxioms

/-! Puncturing, weighted Hansel geometry, and the Schur recurrence for
perfect four-hash codes. -/

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

run_cmd do
  for result in #[``kernel_eq_projection, ``kernel_entries, ``kernel_posSemidef, ``kernel_rank,
      ``kernel_distance, ``kernel_mean_diagonal, ``marginalVariance_bound, ``localGap_posSemidef,
      ``kernel_uniform_square, ``localGap_singular_row_three, ``localGap_singular_row_four,
      ``balanced_puncturing, ``symbolFrequency_sum, ``admissible_of_balanced, ``weighted_hansel_four,
      ``totalKernel_hansel, ``totalKernel_mean_diagonal, ``diagonalSelection_card,
      ``kernelTotal_eq_level_one, ``kernelLevel_posSemidef, ``kernelLevel_diag_pos,
      ``kernelLevel_rank, ``kernelLevel_recurrence, ``schur_recurrence_for_code,
      ``trace_sq_le_rank_mul_trace_square, ``rank_bound_of_schur, ``rank_bound_for_schur_witness,
      ``four_hash_ball_rank_bound, ``four_hash_rank_certificate] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
