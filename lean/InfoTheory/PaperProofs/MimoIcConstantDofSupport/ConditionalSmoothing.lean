import InfoTheory.PaperProofs.MimoIcConstantDofSupport.StandardGaussianChannel
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.Composition.Lemmas

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory

variable {Γ : Type*} [MeasurableSpace Γ] {n : ℕ}

/-- The joint law of the conditioning variable and an independently
standard-Gaussian-smoothed input. -/
def smoothedJoint (R : Measure (Γ × (Fin n → ℝ))) : Measure (Γ × (Fin n → ℝ)) :=
  (R.prod (vectorGaussian (0 : Fin n → ℝ) 1)).map (fun z => (z.1.1,z.1.2+z.2))

/-- Conditional convolution of the input law by independent standard Gaussian noise. -/
def smoothedConditional (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R] :
    Kernel Γ (Fin n → ℝ) := standardGaussianObservationKernel 1 ∘ₖ R.condKernel

instance smoothedConditional_markov (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R] :
    IsMarkovKernel (smoothedConditional R) := by unfold smoothedConditional; infer_instance

/-- The observational joint law is the disintegration of the source law
followed by the additive Gaussian kernel. -/
theorem smoothedJoint_eq_compProd (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R] :
    smoothedJoint R = R.fst ⊗ₘ smoothedConditional R := by
  let f : ((Γ × (Fin n → ℝ)) × (Fin n → ℝ)) → Γ × (Fin n → ℝ) :=
    fun z => (z.1.1,z.1.2+z.2)
  have hf : Measurable f := by unfold f; fun_prop
  have hobs (x : Fin n → ℝ) : standardGaussianObservationKernel 1 x =
      (vectorGaussian (0 : Fin n → ℝ) 1).map (fun z => x+z) := by
    unfold standardGaussianObservationKernel
    rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext z i
    simp
  ext A hA
  rw [smoothedJoint, Measure.map_apply hf hA, Measure.prod_apply (hf hA),
    Measure.compProd_apply hA]
  conv_lhs => rw [← R.disintegrate R.condKernel]
  rw [Measure.lintegral_compProd]
  · apply lintegral_congr
    intro γ
    rw [show smoothedConditional R γ (Prod.mk γ ⁻¹' A) =
      ∫⁻ x, standardGaussianObservationKernel 1 x (Prod.mk γ ⁻¹' A) ∂R.condKernel γ from
        Kernel.comp_apply' _ _ _ (measurable_prodMk_left hA)]
    apply lintegral_congr
    intro x
    rw [hobs, Measure.map_apply (by fun_prop) (measurable_prodMk_left hA)]
    rfl
  · exact measurable_measure_prodMk_left (ν := vectorGaussian (0 : Fin n → ℝ) 1) (hf hA)


instance smoothedJoint_probability (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R] :
    IsProbabilityMeasure (smoothedJoint R) := by
  rw [smoothedJoint_eq_compProd]
  infer_instance

/-- The actual conditional law agrees almost everywhere with Gaussian
convolution of the conditional input law. -/
theorem smoothedJoint_condKernel (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R] :
    (smoothedJoint R).condKernel =ᵐ[R.fst] smoothedConditional R := by
  have h := ProbabilityTheory.condKernel_compProd R.fst (smoothedConditional R)
  simpa only [← smoothedJoint_eq_compProd R] using h

/-- Each conditional output is a mixture of translates of the standard Gaussian. -/
theorem smoothedConditional_apply (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (γ : Γ) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    smoothedConditional R γ A = ∫⁻ x, vectorGaussian x 1 A ∂R.condKernel γ := by
  rw [smoothedConditional, Kernel.comp_apply' _ _ _ hA]
  simp_rw [standardGaussianObservationKernel_apply]
  simp

open Lean in
run_cmd do
  for decl in #[``smoothedConditional_markov, ``smoothedJoint_eq_compProd, ``smoothedJoint_probability, ``smoothedJoint_condKernel, ``smoothedConditional_apply] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
