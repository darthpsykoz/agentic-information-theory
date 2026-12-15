import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnLayer
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReferenceDensity

/-! Identifying the AJN Lebesgue entropy with reference entropy. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal ProbabilityTheory

/-- An explicit Lebesgue density agrees almost everywhere with the canonical
Radon--Nikodym density used in the AJN formulation. -/
theorem ajnDensity_eq_of_density {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (g : (Fin n → ℝ) → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (g x))) :
    ajnDensity μ =ᵐ[volume] g := by
  have h := Measure.rnDeriv_withDensity (volume : Measure (Fin n → ℝ))
    (show Measurable (fun x => ENNReal.ofReal (g x)) from ENNReal.measurable_ofReal.comp hg)
  filter_upwards [h] with x hx
  change ((μ.rnDeriv volume) x).toReal = g x
  rw [hμ,hx, ENNReal.toReal_ofReal (hg0 x)]

/-- Under finite KL and cross entropy, AJN differential entropy is exactly
the real reference entropy, for arbitrary strictly positive reference density. -/
theorem ajnEntropy_eq_reference_of_density {n : ℕ}
    (μ Q : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    (g q : (Fin n → ℝ) → ℝ) (hg : Measurable g) (hq : Measurable q)
    (hg0 : ∀ x, 0 ≤ g x) (hq0 : ∀ x, 0 < q x)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (hQ : Q = volume.withDensity (fun x => ENNReal.ofReal (q x)))
    (hfinite : klDiv μ Q ≠ ⊤) (hcost : Integrable (fun x => -Real.log (q x)) μ) :
    ajnDifferentialEntropy μ = referenceMeasureEntropy μ Q (fun x => -Real.log (q x)) := by
  have hd := ajnDensity_eq_of_density μ g hg hg0 hμ
  have he : (∫ x, ajnDensity μ x * Real.log (ajnDensity μ x) ∂volume) =
      ∫ x, g x * Real.log (g x) ∂volume := by
    apply integral_congr_ae
    filter_upwards [hd] with x hx
    rw [hx]
  rw [ajnDifferentialEntropy,he,referenceMeasureEntropy]
  exact (reference_density_entropy volume g q hg hq hg0 hq0 μ Q hμ hQ hfinite hcost).2

open Lean in
run_cmd do
  for decl in #[``ajnDensity_eq_of_density, ``ajnEntropy_eq_reference_of_density] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
