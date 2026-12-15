import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoResidualSplit
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentNoiseEntropy

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators

instance mimoSmoothedCrossLaw_probability {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ) : IsProbabilityMeasure (mimoSmoothedCrossLaw code H j δ) := by
  unfold mimoSmoothedCrossLaw
  have hm : Measurable (fun x : Fin K → Fin n → Fin M → ℂ => fun t =>
      mimoCrossPackedMap H j (mimoPackCrossInputs j (fun i => x i t))) := by
    unfold mimoPackCrossInputs
    fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

instance mimoReservedCrossLaw_probability {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ) : IsProbabilityMeasure (mimoReservedCrossLaw code H j δ) := by
  unfold mimoReservedCrossLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

instance mimoResidualOutputLaw_probability {N n : ℕ}
    (B : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ) :
    IsProbabilityMeasure (mimoResidualOutputLaw (n := n) B) := by
  unfold mimoResidualOutputLaw
  have hm : Measurable (fun z : Fin n → Fin (mimoQuadratureCount N) → ℝ => fun t i =>
      (Real.sqrt 2)⁻¹ * ∑ y, z t y * B i y) := by fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Given the moment and reference-KL conditions, the residual Gaussian can be
removed from the interference entropy lower bound. -/
theorem mimoResidual_entropy_lower {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ)
    (B : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ)
    (hlaw : mimoNoisyInterferenceLaw code H j =
      ((mimoReservedCrossLaw code H j δ).prod (mimoResidualOutputLaw (n := n) B)).map (fun z => z.1+z.2))
    (hν : ∀ i, Integrable (fun x => (x i)^2)
      ((mimoReservedCrossLaw code H j δ).map (blockUnflatten n (mimoQuadratureCount N)).symm))
    (hT : ∀ i, Integrable (fun z => (z.2 i)^2)
      ((blockIndependentShift (mimoResidualOutputLaw (n := n) B) (mimoReservedCrossLaw code H j δ) id).map
        (Prod.map id (blockUnflatten n (mimoQuadratureCount N)).symm)))
    (hKν : klDiv ((mimoReservedCrossLaw code H j δ).map (blockUnflatten n (mimoQuadratureCount N)).symm)
      (vectorGaussian (0 : Fin (n*mimoQuadratureCount N) → ℝ) 1) ≠ ⊤)
    (hKT : conditionalReferenceKL
      ((blockIndependentShift (mimoResidualOutputLaw (n := n) B) (mimoReservedCrossLaw code H j δ) id).map
        (Prod.map id (blockUnflatten n (mimoQuadratureCount N)).symm))
      (vectorGaussian (0 : Fin (n*mimoQuadratureCount N) → ℝ) 1) ≠ ⊤) :
    canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin (mimoQuadratureCount N) → ℝ))))
      (mimoReservedCrossLaw code H j δ) ≤
    canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin (mimoQuadratureCount N) → ℝ))))
      (mimoNoisyInterferenceLaw code H j) := by
  have h := blockIndependentShift_entropy_ge (mimoResidualOutputLaw (n := n) B)
    (mimoReservedCrossLaw code H j δ) id measurable_id hν hT hKν hKT
  have hs : (blockIndependentShift (mimoResidualOutputLaw (n := n) B)
      (mimoReservedCrossLaw code H j δ) id).snd = mimoNoisyInterferenceLaw code H j := by
    unfold blockIndependentShift Measure.snd
    rw [Measure.map_map measurable_snd (by fun_prop), hlaw, ← Measure.prod_swap,
      Measure.map_map (by fun_prop) measurable_swap]
    congr 1
  rw [hs] at h
  exact h

open Lean in
run_cmd do
  for decl in #[``mimoSmoothedCrossLaw_probability, ``mimoReservedCrossLaw_probability,
      ``mimoResidualOutputLaw_probability, ``mimoResidual_entropy_lower] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
