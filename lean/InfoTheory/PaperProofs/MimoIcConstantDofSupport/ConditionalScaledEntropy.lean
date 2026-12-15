import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ScaledGaussianEntropy

/-! Conditional differential entropy upper bounds. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal ProbabilityTheory

/-- Forgetting the conditioning variable produces the unit-conditioned
joint of the output marginal. -/
theorem forget_conditioning_eq_unit {Γ X : Type*} [MeasurableSpace Γ] [MeasurableSpace X]
    (P : Measure (Γ × X)) [IsProbabilityMeasure P] :
    P.map (Prod.map (fun _ => ()) id) = unitReferenceJoint P.snd := by
  unfold unitReferenceJoint
  rw [Measure.dirac_prod, Measure.snd, Measure.map_map (by fun_prop) measurable_snd]
  rfl

/-- Conditional reference entropy is at most canonical entropy of its output
marginal when the latter has a real Lebesgue density. -/
theorem conditional_reference_le_marginal_entropy {Γ : Type*} [MeasurableSpace Γ] {d : ℕ}
    (P : Measure (Γ × (Fin d → ℝ))) [IsProbabilityMeasure P]
    (g : (Fin d → ℝ) → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hμ : P.snd = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (hmom : ∀ i, Integrable (fun x => (x i)^2) P.snd)
    (hfinite : conditionalReferenceKL P (vectorGaussian (0 : Fin d → ℝ) 1) ≠ ⊤) :
    conditionalReferenceEntropy P (vectorGaussian (0 : Fin d → ℝ) 1)
      (fun x => -Real.log (vectorGaussianPDF (0 : Fin d → ℝ) 1 x)) ≤
    canonicalDensityEntropy volume P.snd := by
  let Q := vectorGaussian (0 : Fin d → ℝ) 1
  let q := vectorGaussianPDF (0 : Fin d → ℝ) 1
  have hq : Measurable q := by unfold q vectorGaussianPDF; fun_prop
  have hq0 (x : Fin d → ℝ) : 0 < q x := by
    unfold q vectorGaussianPDF
    exact Finset.prod_pos (fun i _ => gaussianPDFReal_pos _ _ _ (by norm_num))
  have hQ : Q = volume.withDensity (fun x => ENNReal.ofReal (q x)) := vectorGaussian_eq_withDensity _ (by norm_num)
  have hcost : Integrable (fun x => -Real.log (q x)) P.snd := standard_vector_gaussian_cost_integrable P.snd hmom
  have hkl : klDiv P.snd Q ≠ ⊤ := by
    have hh := conditionalReferenceKL_coarsen P Q (fun _ => ()) measurable_const
    rw [forget_conditioning_eq_unit, unitReferenceJoint_kl] at hh
    exact ne_top_of_le_ne_top hfinite hh
  have he := (reference_density_entropy volume g q hg hq hg0 hq0 P.snd Q hμ hQ hkl hcost).2
  have hrn := Measure.rnDeriv_withDensity (volume : Measure (Fin d → ℝ))
    (show Measurable (fun x => ENNReal.ofReal (g x)) from ENNReal.measurable_ofReal.comp hg)
  have heq : canonicalDensityEntropy volume P.snd = -(∫ x, g x * Real.log (g x) ∂volume) := by
    unfold canonicalDensityEntropy
    congr 1
    apply integral_congr_ae
    filter_upwards [hrn] with x hx
    rw [hμ,hx,ENNReal.toReal_ofReal (hg0 x)]
  have hc := conditionalReferenceEntropy_coarsen P Q (fun x => -Real.log (q x))
    (fun _ => ()) measurable_const hfinite
  rw [forget_conditioning_eq_unit, unitReferenceJoint_entropy] at hc
  rw [heq,he]
  exact hc

/-- A conditional layer entropy has the same scaled-Gaussian power bound as
its marginal, with no Gaussian-density bound on its conditional laws. -/
theorem conditional_scaled_gaussian_entropy {Γ : Type*} [MeasurableSpace Γ] {d : ℕ}
    (P : Measure (Γ × (Fin d → ℝ))) [IsProbabilityMeasure P]
    (g : (Fin d → ℝ) → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (b : ℝ) (hb : 0 < b) (hgb : ∀ x, g x ≤ b)
    (hμ : P.snd = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (power B : ℝ) (hP : 1 ≤ power) (hB : 0 ≤ B)
    (hmom : ∀ i, Integrable (fun x => (x i)^2) P.snd)
    (henergy : (∫ x, ∑ i, (x i)^2 ∂P.snd) ≤ B * power)
    (hfinite : conditionalReferenceKL P (vectorGaussian (0 : Fin d → ℝ) 1) ≠ ⊤) :
    conditionalReferenceEntropy P (vectorGaussian (0 : Fin d → ℝ) 1)
      (fun x => -Real.log (vectorGaussianPDF (0 : Fin d → ℝ) 1 x)) ≤
      ((d : ℝ)/2) * Real.log power + ((d : ℝ)/2) * Real.log (2*Real.pi) + B/2 :=
  (conditional_reference_le_marginal_entropy P g hg hg0 hμ hmom hfinite).trans
    (canonical_scaled_gaussian_entropy P.snd g hg hg0 b hb hgb hμ power B hP hB hmom henergy)

open Lean in
run_cmd do
  for decl in #[``forget_conditioning_eq_unit, ``conditional_reference_le_marginal_entropy,
      ``conditional_scaled_gaussian_entropy] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
