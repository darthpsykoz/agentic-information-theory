import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianLinearDensity
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectedNoise

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

/-- A linear map factored through an orthonormal-row projection and an
invertible square map sends standard Gaussian measure to a law with bounded
density. -/
theorem gaussian_orthonormal_factor_le_volume {n m : ℕ}
    (a : Fin m → Fin n → ℝ)
    (ha : ∀ i j, ∑ u, a i u * a j u = if i = j then 1 else 0)
    (A : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hA : LinearMap.det A ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (vectorGaussian (0 : Fin n → ℝ) 1).map
        (fun x => A (fun i => ∑ u, x u * a i u)) ≤ C • volume := by
  obtain ⟨C,hC,hdom⟩ := gaussian_linear_invertible_le_volume A hA
  refine ⟨C,hC,?_⟩
  have hm : Measurable (fun x : Fin n → ℝ => fun i => ∑ u, x u * a i u) := by fun_prop
  change Measure.map (A ∘ (fun x : Fin n → ℝ => fun i => ∑ u, x u * a i u)) _ ≤ _
  rw [← Measure.map_map A.continuous_on_pi.measurable hm]
  change Measure.map A ((Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map _) ≤ _
  rw [standardGaussian_map_orthonormal_rows a ha]
  exact hdom

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_orthonormal_factor_le_volume).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_orthonormal_factor_le_volume depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
