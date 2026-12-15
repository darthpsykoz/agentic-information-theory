import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalInputInformationBound
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCodeLayerBox

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 800000

theorem mimoUserInputJoint_snd {K M N n : ℕ} (code : ConstantMimoCode K M N n) (j : Fin K) :
    (mimoUserInputJoint code j).snd = codeInputLaw code j (codeUniformMessageLaw code j) := by
  unfold mimoUserInputJoint codeInputLaw codeUniformMessageLaw Measure.snd
  rw [Measure.map_map measurable_snd (measurable_of_finite _)]
  rfl

/-- The direct smoothed information for a finite code is at most its actual
input-layer entropy sum plus a constant depending only on noise and frames. -/
theorem physical_code_smoothed_information_le {K M N n L : ℕ} {u : ℕ → ℕ}
    (code : ConstantMimoCode K M N n) (Ψ : Fin K → layerFrameIndex u L → Fin M → ℂ)
    (horth : ∀ i a b, ∑ x, star (Ψ i a x) * Ψ i b x = if a = b then (1 : ℂ) else 0)
    (hspan : ∀ i, Submodule.span ℂ (Set.range (Ψ i)) = ⊤)
    (δ : ℝ) (hδ : 0 < δ) (j : Fin K) :
    let v : ℝ≥0 := ⟨δ^2/2, by positivity⟩
    let P := directSmoothedInputJoint (mimoUserInputJoint code j) j δ
    jointMutualInformation P ≠ ⊤ ∧
    (jointMutualInformation P).toReal ≤
      (∑ t : Fin L, physicalCodeLayerEntropy code Ψ v j t) +
        (n : ℝ)*(∑ t : Fin L, layerEntropyLowerConstant (u t.val * 2) v) := by
  have hm (t : Fin n) (b : Fin M) :
      Integrable (fun z => ‖z.2 t b‖^2) (mimoUserInputJoint code j) := by
    unfold mimoUserInputJoint
    apply (integrable_map_measure (show AEStronglyMeasurable
      (fun z : Fin (code.messages j) × (Fin n → Fin M → ℂ) => ‖z.2 t b‖^2) _ from
      (by fun_prop : Measurable (fun z : Fin (code.messages j) × (Fin n → Fin M → ℂ) => ‖z.2 t b‖^2)).aestronglyMeasurable)
      (measurable_of_finite _).aemeasurable).mpr
    exact Integrable.of_finite
  have h := physical_smoothed_input_information_le j (Ψ j) (horth j) (hspan j) δ hδ
    (mimoUserInputJoint code j) hm
  simpa only [physicalCodeLayerEntropy, physicalCleanLayerLaw, ← mimoUserInputJoint_snd] using h

open Lean in
run_cmd do
  for decl in #[``mimoUserInputJoint_snd, ``physical_code_smoothed_information_le] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
