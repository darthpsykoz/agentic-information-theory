import InfoTheory.PaperProofs.SingleDuplicationStickyCapacitySupport.Threshold
import InfoTheory.PaperProofs.SingleDuplicationStickyCapacitySupport.TruncatedRows
import InfoTheory.PaperProofs.SingleDuplicationStickyCapacitySupport.InverseTerms
import Lean

/-! Proof checks for the single-duplication run-length channel. -/

namespace InfoTheory.PaperProofs.SingleDuplicationStickyCapacity

run_cmd do
  for result in #[``duplicationRow_atom, ``duplicationRow_top_atom, ``duplicationRow_pgf,
      ``duplicationRow_mean, ``strict_rate_of_exclusive_atom, ``duplication_strict_truncation_step,
      ``truncatedCapacity_attained, ``truncatedCapacity_strict_succ, ``truncatedCapacity_one,
      ``inverse_rationalization, ``inverseD_scale,
      ``inverseJ_bounds, ``inversePole_integrand_bounds,
      ``duplicationPGF_principalInverse, ``criticalRoot_pos, ``poleRadius_at_criticalRoot,
      ``poleRadius_strictAnti, ``poleRadius_le_branch_iff, ``criticalRoot_lt_one,
      ``threshold_log_strict] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SingleDuplicationStickyCapacity
