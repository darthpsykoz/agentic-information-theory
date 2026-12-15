module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! A conditional density bound gives the same joint density bound in Lemma 5. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.MimoIcConstantDof

/-- Integrate the conditional measure bound on each measurable section.
The exponential majorant may have infinite integral under the reference law. -/
theorem compProd_le_density_majorant {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ρ : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (K : Kernel X Y) [IsMarkovKernel K] (g : X × Y → ℝ) (hg : Measurable g)
    (h : ∀ᵐ x ∂μ, K x ≤ ρ.withDensity (fun y => ENNReal.ofReal (Real.exp (g (x, y))))) :
    μ ⊗ₘ K ≤ (μ.prod ρ).withDensity (fun z => ENNReal.ofReal (Real.exp (g z))) := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.compProd_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hg.exp.ennreal_ofReal.indicator hs).aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  refine (hx (Prod.mk x ⁻¹' s)).trans_eq ?_
  rw [withDensity_apply _ (measurable_prodMk_left hs),
    ← lintegral_indicator (measurable_prodMk_left hs)]
  rfl

run_cmd do
  let axioms ← Lean.collectAxioms ``compProd_le_density_majorant
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "compProd_le_density_majorant depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
