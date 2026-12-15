import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockConditionalPowerUpper
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedBlockMarginalDensity
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockSmoothingEnergy

/-! Upper entropy bounds for Gaussian-smoothed blocks. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

/-- Smoothed conditional block entropy is bounded by a Gaussian power bound,
with a constant depending only on the real width and smoothing variance. -/
theorem smoothedBlock_referenceEntropy_upper {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}
    (R : Measure (Γ × (Fin n → Fin r → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (hv : v ≠ 0) (power : ℝ) (hp : 1 ≤ power)
    (hmom : ∀ t i, Integrable (fun z => (z.2 t i)^2) R)
    (henergy : (∫ z, ∑ t : Fin n, ∑ i : Fin r, (z.2 t i)^2 ∂R) ≤ (n : ℝ)*power) :
    conditionalReferenceEntropy (smoothedBlockJoint R v)
      (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) 1))
      (blockReferenceCost (fun x => -Real.log (vectorGaussianPDF (0 : Fin r → ℝ) 1 x))) ≤
    (n : ℝ) * (((r : ℝ)/2)*Real.log power + ((r : ℝ)/2)*Real.log (2*Real.pi) + 1 + r*(v : ℝ)) := by
  let S := smoothedBlockJoint R v
  haveI : IsProbabilityMeasure S := inferInstance
  obtain ⟨g,hg,hg0,hgb,hμ⟩ := smoothedBlock_marginal_real_density R v hv
  let ceiling := gaussianDensityCeiling (n*r) v
  have hceiling : 0 < ceiling := gaussianDensityCeiling_pos (n*r) v hv
  have hgb' (x) : g x ≤ ceiling := hgb x
  have hm (t : Fin n) (i : Fin r) : Integrable (fun x => (x t i)^2) S.snd := by
    apply (integrable_map_measure (show AEStronglyMeasurable (fun x : Fin n → Fin r → ℝ => (x t i)^2) _ from
      (show Measurable (fun x : Fin n → Fin r → ℝ => (x t i)^2) by fun_prop).aestronglyMeasurable)
      measurable_snd.aemeasurable).mpr
    exact smoothedBlock_coordinate_sq R v t i (hmom t i)
  have hf : Measurable (fun x : Fin n → Fin r → ℝ => ∑ t : Fin n, ∑ i : Fin r, (x t i)^2) := by fun_prop
  have henergy' : (∫ x, ∑ t : Fin n, ∑ i : Fin r, (x t i)^2 ∂S.snd) ≤
      (2+2*r*(v : ℝ))*(n : ℝ)*power := by
    rw [Measure.snd, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
    have hh := smoothedBlock_energy_le R v power hmom henergy
    have hv0 : (0 : ℝ) ≤ v := NNReal.coe_nonneg _
    have hn0 : (0 : ℝ) ≤ n := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg hn0 (mul_nonneg (by positivity : (0:ℝ) ≤ 2*r) hv0))]
  have hk : conditionalReferenceKL S (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) 1)) ≠ ⊤ :=
    smoothedBlockJoint_conditionalKL_ne_top R v hv hmom
  have hh := conditional_block_scaled_entropy_upper S g hg hg0 ceiling hceiling hgb' hμ power
    (2+2*r*(v : ℝ)) hp (by positivity) hm henergy' hk
  convert hh using 1 <;> ring

open Lean in
run_cmd do
  for decl in #[``smoothedBlock_referenceEntropy_upper] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
