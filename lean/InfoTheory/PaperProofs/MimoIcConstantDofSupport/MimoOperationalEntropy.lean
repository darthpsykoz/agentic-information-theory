import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoInterferenceEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoInterferenceMoment

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-- The actual message/receiver mutual information equals the difference
between receiver entropy and independent interference-plus-noise entropy. -/
theorem mimoMessageObservation_interference_entropy {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K) :
    (jointMutualInformation (mimoMessageObservation code H j)).toReal =
      mimoReceiverOutputEntropy code H j -
      canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin (mimoQuadratureCount N) → ℝ))))
        (mimoNoisyInterferenceLaw code H j) := by
  have hv : (1/2 : ℝ≥0) ≠ 0 := by norm_num
  have hnoise := smoothedBlock_flat_marginal_bounds (mimoInterferenceJoint code H j) (1/2) hv
    (mimoInterferenceJoint_moments code H j)
  have hT := smoothedBlock_flat_moments (mimoMessageCleanJoint code H j) (1/2)
    (mimoMessageCleanJoint_moments code H j)
  have hKT := smoothedBlock_flat_conditionalKL (mimoMessageCleanJoint code H j) (1/2) hv
    (mimoMessageCleanJoint_moments code H j)
  apply mimoMessageObservation_interference_entropy_of_finite code H j
  · rw [mimoNoisyInterferenceLaw_eq_smoothed]; exact hnoise.1
  · rw [mimoMessageObservation_real_eq_smoothed]; exact hT
  · rw [mimoNoisyInterferenceLaw_eq_smoothed]; exact hnoise.2
  · rw [mimoMessageObservation_real_eq_smoothed]; exact hKT

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``mimoMessageObservation_interference_entropy).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "mimoMessageObservation_interference_entropy depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
