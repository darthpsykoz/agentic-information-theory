import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Partition
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.MapConverse
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Binary

/-! Finite channel inequalities for the coded trace capacity-deficit converse. -/

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit

run_cmd do
  for result in #[``mutualInfo_partition, ``entropy_add_mean_le_logSumExp, ``capacity_partition,
      ``randomizedSuccessMass_le_mapMass, ``mapMass_le_twoPointTV,
      ``randomizedProductSuccessMass_le_twoPointTV, ``binaryCapacity_le_tv,
      ``tvDistance_le_sqrt_one_sub_affinity_sq, ``traceAffinity_power_rows,
      ``binaryCapacity_deficit_ge_affinity_sq, ``mixedTraceMass_pos] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit
