import InfoTheory.PaperProofs.MimoIcConstantDofSupport.OperationalCode
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalEnergy

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory
open scoped BigOperators

/-- A user's transmitted block under an arbitrary probability law on its finite message set. -/
def codeInputLaw {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (i : Fin K) (μ : Measure (Fin (code.messages i))) : Measure (Fin n → Fin M → ℂ) :=
  μ.map (code.encode i)

instance codeInputLaw_probability {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (i : Fin K) (μ : Measure (Fin (code.messages i))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (codeInputLaw code i μ) := by
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance

theorem codeInputLaw_coordinate_integrable {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (i : Fin K) (μ : Measure (Fin (code.messages i))) [IsProbabilityMeasure μ]
    (t : Fin n) (a : Fin M) :
    Integrable (fun x => ‖x t a‖ ^ 2) (codeInputLaw code i μ) := by
  have hm : Measurable (fun x : Fin n → Fin M → ℂ => ‖x t a‖ ^ 2) := by fun_prop
  apply (integrable_map_measure hm.aestronglyMeasurable (measurable_of_countable _).aemeasurable).2
  exact Integrable.of_finite

theorem codeInputLaw_energy_le {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (i : Fin K) (μ : Measure (Fin (code.messages i))) [IsProbabilityMeasure μ]
    {P : ℝ} (hP : code.RespectsPower P) :
    (∫ x, ∑ t, ∑ a, ‖x t a‖ ^ 2 ∂codeInputLaw code i μ) ≤ (n : ℝ) * P := by
  have hm : Measurable (fun x : Fin n → Fin M → ℂ => ∑ t, ∑ a, ‖x t a‖ ^ 2) := by fun_prop
  rw [codeInputLaw, integral_map (measurable_of_countable _).aemeasurable hm.aestronglyMeasurable]
  have hi : Integrable (fun w => ∑ t, ∑ a, ‖code.encode i w t a‖ ^ 2) μ := Integrable.of_finite
  simpa using integral_mono hi (integrable_const ((n : ℝ) * P)) (hP i)

open Lean in
run_cmd do
  for decl in #[``codeInputLaw_probability, ``codeInputLaw_coordinate_integrable, ``codeInputLaw_energy_le] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
