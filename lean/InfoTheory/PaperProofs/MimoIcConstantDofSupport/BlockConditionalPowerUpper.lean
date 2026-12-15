import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockConditionalEntropyUpper

/-! Conditional block entropy bound from Gaussian maximum entropy. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory

theorem conditional_block_scaled_entropy_upper {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}
    (Pjoint : Measure (Γ × (Fin n → Fin r → ℝ))) [IsProbabilityMeasure Pjoint]
    (g : (Fin n → Fin r → ℝ) → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (b : ℝ) (hb : 0 < b) (hgb : ∀ x, g x ≤ b)
    (hμ : Pjoint.snd = (Measure.pi (fun _ : Fin n => (volume : Measure (Fin r → ℝ)))).withDensity
      (fun x => ENNReal.ofReal (g x)))
    (power B : ℝ) (hP : 1 ≤ power) (hB : 0 ≤ B)
    (hmom : ∀ t i, Integrable (fun x => (x t i)^2) Pjoint.snd)
    (henergy : (∫ x, ∑ t : Fin n, ∑ i : Fin r, (x t i)^2 ∂Pjoint.snd) ≤ B * n * power)
    (hfinite : conditionalReferenceKL Pjoint (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) 1)) ≠ ⊤) :
    conditionalReferenceEntropy Pjoint (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) 1))
      (blockReferenceCost (fun x => -Real.log (vectorGaussianPDF (0 : Fin r → ℝ) 1 x))) ≤
      (n : ℝ) * (((r : ℝ)/2)*Real.log power + ((r : ℝ)/2)*Real.log (2*Real.pi) + B/2) :=
  (conditional_block_le_marginal_entropy Pjoint g hg hg0 hμ hmom hfinite).trans
    (block_scaled_gaussian_entropy Pjoint.snd g hg hg0 b hb hgb hμ power B hP hB hmom henergy)

open Lean in
run_cmd do
  for decl in #[``conditional_block_scaled_entropy_upper] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
