import InfoTheory.PaperProofs.MimoIcConstantDofSupport.Quantization
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Integral.Pi

/-! Conditional laws and product densities for the manuscript's actual
independent additive Gaussian channel. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

noncomputable def vectorGaussian {n : ℕ} (m : Fin n → ℝ) (v : ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i => gaussianReal (m i) v)

instance vectorGaussian_probability {n : ℕ} (m : Fin n → ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (vectorGaussian m v) := by unfold vectorGaussian; infer_instance

noncomputable def standardGaussianObservationKernel {n : ℕ} (scale : ℝ) :
    Kernel (Fin n → ℝ) (Fin n → ℝ) :=
  (Kernel.id ×ₖ Kernel.const (Fin n → ℝ) (vectorGaussian (0 : Fin n → ℝ) 1)).map
    (fun p i => scale*p.1 i + p.2 i)

theorem standardGaussianObservationKernel_apply {n : ℕ} (scale : ℝ) (x : Fin n → ℝ) :
    standardGaussianObservationKernel scale x = vectorGaussian (fun i => scale*x i) 1 := by
  have hm : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun i => scale*p.1 i + p.2 i) := by fun_prop
  unfold standardGaussianObservationKernel
  rw [Kernel.map_apply _ hm,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,
    Measure.map_map hm (by fun_prop)]
  change (vectorGaussian (0 : Fin n → ℝ) 1).map (fun z i => scale*x i + z i) = _
  unfold vectorGaussian
  rw [Measure.pi_map_pi (f := fun i (z : ℝ) => scale*x i + z)
    (fun i => (measurable_const.add measurable_id).aemeasurable)]
  simp only [Pi.zero_apply]
  have h (i : Fin n) : (gaussianReal (0 : ℝ) 1).map (fun z => scale*x i+z) = gaussianReal (scale*x i) 1 := by
    simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := 1) (scale*x i)
  exact congrArg (fun f : Fin n → Measure ℝ => Measure.pi f) (funext h)

instance standardGaussianObservationKernel_markov {n : ℕ} (scale : ℝ) :
    IsMarkovKernel (standardGaussianObservationKernel (n := n) scale) :=
  ⟨fun x => (standardGaussianObservationKernel_apply scale x).symm ▸ inferInstance⟩

theorem quantizationGaussianJoint_eq_compProd {n : ℕ} (scale : ℝ)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
    quantizationGaussianJoint scale μ = μ ⊗ₘ standardGaussianObservationKernel scale := by
  let f := fun z : (Fin n → ℝ) × (Fin n → ℝ) => (z.1,fun i => scale*z.1 i + z.2 i)
  have hf : Measurable f := by fun_prop
  ext A hA
  rw [quantizationGaussianJoint,Measure.map_apply hf hA,Measure.prod_apply (hf hA),Measure.compProd_apply hA]
  apply lintegral_congr
  intro x
  have hm : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun i => scale*p.1 i + p.2 i) := by fun_prop
  rw [standardGaussianObservationKernel,Kernel.map_apply _ hm,Kernel.prod_apply,Kernel.id_apply,
    Kernel.const_apply,Measure.dirac_prod,Measure.map_map hm (by fun_prop),Measure.map_apply (hm.comp (by fun_prop))
      (measurable_prodMk_left hA)]
  rfl

noncomputable def vectorGaussianPDF {n : ℕ} (m : Fin n → ℝ) (v : ℝ≥0) (y : Fin n → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal (m i) v (y i)

private theorem vectorGaussianPDF_integrable {n : ℕ} (m : Fin n → ℝ) (v : ℝ≥0) :
    Integrable (vectorGaussianPDF m v) volume := by
  rw [volume_pi]
  exact Integrable.fintype_prod (fun i => integrable_gaussianPDFReal (m i) v)

/-- Product density of the same vector law that the noisy observation kernel
uses. It is the density with respect to all real coordinate Lebesgue factors. -/
theorem vectorGaussian_eq_withDensity {n : ℕ} (m : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    vectorGaussian m v = volume.withDensity (fun y => ENNReal.ofReal (vectorGaussianPDF m v y)) := by
  unfold vectorGaussian
  apply Measure.pi_eq
  intro A hA
  rw [withDensity_apply _ (MeasurableSet.univ_pi hA),
    ← ofReal_integral_eq_lintegral_ofReal (vectorGaussianPDF_integrable m v).integrableOn]
  · rw [volume_pi,Measure.restrict_pi_pi]
    unfold vectorGaussianPDF
    rw [integral_fintype_prod_eq_prod,ENNReal.ofReal_prod_of_nonneg]
    · exact Finset.prod_congr rfl (fun i _ => (gaussianReal_apply_eq_integral (m i) hv (A i)).symm)
    · exact fun i _ => integral_nonneg (fun z => gaussianPDFReal_nonneg (m i) v z)
  · exact Eventually.of_forall (fun y => Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg (m i) v (y i)))

open Lean in
run_cmd do
  for decl in #[``standardGaussianObservationKernel_apply, ``quantizationGaussianJoint_eq_compProd,
      ``vectorGaussian_eq_withDensity] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
