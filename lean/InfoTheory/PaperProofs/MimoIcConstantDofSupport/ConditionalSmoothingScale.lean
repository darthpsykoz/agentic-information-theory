import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothingVarianceMoment

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
variable {Γ : Type*} [MeasurableSpace Γ] {n : ℕ}

def noiseVariance (σ : ℝ) : ℝ≥0 := NNReal.mk (σ^2) (sq_nonneg σ)

theorem vectorGaussian_scale (σ : ℝ) :
    (vectorGaussian (0 : Fin n → ℝ) 1).map (fun z => σ • z) =
      vectorGaussian (0 : Fin n → ℝ) (noiseVariance σ) := by
  unfold vectorGaussian
  change Measure.map (fun z : Fin n → ℝ => fun i => σ * z i) _ = _
  rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun z : ℝ => σ*z)).aemeasurable)]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul]
  congr 1 <;> simp [noiseVariance]

theorem noiseVariance_ne_zero {σ : ℝ} (hσ : 0 < σ) : noiseVariance σ ≠ 0 := by
  intro h
  have h' : σ^2 = 0 := congrArg (fun v : ℝ≥0 => (v : ℝ)) h
  nlinarith

theorem varianceSmoothedJoint_eq_scale (R : Measure (Γ × (Fin n → ℝ))) (σ : ℝ) :
    varianceSmoothedJoint R (noiseVariance σ) =
      (R.prod (vectorGaussian (0 : Fin n → ℝ) 1)).map
        (fun z => (z.1.1, z.1.2 + σ • z.2)) := by
  unfold varianceSmoothedJoint
  rw [← vectorGaussian_scale σ]
  conv_lhs => rw [show R = Measure.map id R from Measure.map_id.symm]
  rw [Measure.map_prod_map (f := id) R (vectorGaussian (0 : Fin n → ℝ) 1)
    measurable_id
    (by fun_prop : Measurable (fun z : Fin n → ℝ => σ • z))]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

open Lean in
run_cmd do
  for decl in #[``vectorGaussian_scale, ``noiseVariance_ne_zero, ``varianceSmoothedJoint_eq_scale] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
