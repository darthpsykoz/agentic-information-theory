import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AuxiliaryOutput
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FloorCost
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.NoiseCost
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DensityMajorant
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.JointMajorant
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MixtureRow

/-! Upper estimate and finiteness for the actual Gaussian observation in Lemma 5.
Use an auxiliary output centered on a random integer cell. Charging for the selected
component of that mixture costs the cell entropy. The remaining cost is bounded
by an absolute Gaussian moment in each coordinate. All logarithms are natural. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.MimoIcConstantDof

theorem floorQuantizedGaussian_upperBound {n : ℕ} (scale : ℝ)
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (R : ℝ) (hR : ∀ᵐ x ∂ν, ∀ i, |x i| ≤ R) :
    jointMutualInformation (quantizationGaussianJoint scale ν) ≤
      ENNReal.ofReal (floorQuantizedEntropy scale ν + 2 * n) := by
  let q : (Fin n → ℝ) → (Fin n → ℤ) := fun x i => ⌊scale * x i⌋
  have hq : Measurable q := measurable_pi_iff.mpr fun i =>
    Int.measurable_floor.comp (measurable_const.mul (measurable_pi_apply i))
  let p := ν.map q
  have : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr inferInstance
  let ρ := floorOutputMixture p
  let μ := quantizationGaussianJoint scale ν
  let c : (Fin n → ℝ) → ℝ := fun x => -Real.log (p {q x}).toReal
  have hc : Measurable c :=
    (measurable_of_countable (fun k => -Real.log (p {k}).toReal)).comp hq
  let d : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun z => ∑ i, (|z.2 i - scale * z.1 i| + 1)
  have hd : Measurable d := by unfold d; fun_prop
  let g := fun z : (Fin n → ℝ) × (Fin n → ℝ) => c z.1 + d z
  have hg : Measurable g := (hc.comp measurable_fst).add hd
  have hfst : μ.map Prod.fst = ν := by
    rw [show μ = ν ⊗ₘ standardGaussianObservationKernel scale from
      quantizationGaussianJoint_eq_compProd scale ν]
    exact Measure.fst_compProd _ _
  have hdom : μ ≤ (ν.prod ρ).withDensity (fun z => ENNReal.ofReal (Real.exp (g z))) := by
    rw [show μ = ν ⊗ₘ standardGaussianObservationKernel scale from
      quantizationGaussianJoint_eq_compProd scale ν]
    apply compProd_le_density_majorant ν ρ _ g hg
    have hp : ∀ᵐ k ∂p, p {k} ≠ 0 := ae_iff_of_countable.mpr fun _ h => h
    filter_upwards [ae_of_ae_map hq.aemeasurable hp] with x hx
    rw [standardGaussianObservationKernel_apply]
    refine vectorGaussian_le_floorOutputMixture p (fun i => scale * x i) (q x) hx ?_
    intro i
    simp only [q, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le (scale * x i)))]
    linarith [Int.lt_floor_add_one (scale * x i)]
  obtain ⟨hci, hce⟩ : Integrable c ν ∧ (∫ x, c x ∂ν) = floorQuantizedEntropy scale ν :=
    floorCost_integrable_and_integral scale ν R hR
  have hci' : Integrable (fun z => c z.1) μ := by
    apply (integrable_map_measure (g := c) hc.aestronglyMeasurable measurable_fst.aemeasurable).mp
    rwa [hfst]
  have hce' : (∫ z, c z.1 ∂μ) = floorQuantizedEntropy scale ν := by
    rw [← integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable, hfst, hce]
  obtain ⟨hdi, hde⟩ : Integrable d μ ∧ (∫ z, d z ∂μ) ≤ 2 * n :=
    noiseCost_integrable_and_integral_le scale ν
  have hu := jointMutualInformation_le_klDiv_prod μ ρ
  rw [hfst] at hu
  refine hu.trans ((klDiv_le_density_majorant μ (ν.prod ρ) g (hci'.add hdi) hdom).trans
    (ENNReal.ofReal_le_ofReal ?_))
  unfold g
  rw [integral_add hci' hdi, hce']
  exact add_le_add le_rfl hde

/-- A common constant in nats for both sides of the quantization estimate. -/
noncomputable def gaussianQuantizationConstant (n : ℕ) : ℝ :=
  5 * n * Real.log 2 + 2 * n

/-- Lemma 5, first assertion. The bound also holds for scales below one. -/
theorem floorQuantizedGaussian_estimate {n : ℕ} (scale : ℝ)
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (R : ℝ) (hR : ∀ᵐ x ∂ν, ∀ i, |x i| ≤ R) :
    let I := jointMutualInformation (quantizationGaussianJoint scale ν)
    I ≠ ∞ ∧ |I.toReal - floorQuantizedEntropy scale ν| ≤ gaussianQuantizationConstant n := by
  have hu := floorQuantizedGaussian_upperBound scale ν R hR
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  refine ⟨hf, ?_⟩
  have hl := (ENNReal.ofReal_le_iff_le_toReal hf).mp (floorQuantizedGaussian_lowerBound scale ν R hR)
  have hu' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_ofReal (add_nonneg (floorCost_entropy_nonneg scale ν) (by positivity))] at hu'
  have hp : 0 ≤ 5 * (n : ℝ) * Real.log 2 := by positivity
  unfold gaussianQuantizationConstant
  have hn : 0 ≤ (n : ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩


run_cmd do
  for result in #[``floorQuantizedGaussian_upperBound, ``floorQuantizedGaussian_estimate] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
