import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoDirectInterferenceDPI
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TinNoise

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal BigOperators

/-- The operational conditional output density is exactly the law obtained by
adding iid physical Gaussian noise to the encoded channel mean. -/
theorem mimoConditionalOutput_eq_noise {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (w : ∀ i, Fin (code.messages i)) :
    mimoConditionalOutput code H w = (Measure.pi fun _ : Fin n => tinNoiseLaw K N).map
      (fun z (a : MimoRealOutputIndex K N n) => coherentMean code w H a + z a.2.1 (a.1,a.2.2)) := by
  rw [tinNoiseLaw_map_add]
  unfold mimoConditionalOutput
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal (coherentGaussianDensity_integrable _).restrict
      (ae_of_all _ (coherentGaussianDensity_nonneg _)),
    coherentGaussianDensity_rectangle _ s hs,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl fun i _ =>
    (gaussianReal_apply_eq_integral _ (by norm_num : (1/2 : ℝ≥0) ≠ 0) (s i)).symm

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``mimoConditionalOutput_eq_noise).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "mimoConditionalOutput_eq_noise depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
