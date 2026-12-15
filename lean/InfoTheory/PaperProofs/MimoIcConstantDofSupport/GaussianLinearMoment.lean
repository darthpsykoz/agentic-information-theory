import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothingVarianceMoment

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

/-- A linear image of a vector with finite coordinate second moments again has
finite coordinate second moments. -/
theorem linearMap_coordinate_sq_integrable {n m : ℕ} (μ : Measure (Fin n → ℝ))
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (h : ∀ i, Integrable (fun x => (x i)^2) μ) (j : Fin m) :
    Integrable (fun x => (L x j)^2) μ := by
  have heval (x : Fin n → ℝ) : L x j = ∑ i, x i * L (Pi.single i 1) j := by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hsingle : Pi.single i (x i) = x i • Pi.single i (1 : ℝ) := by
      ext k
      by_cases hk : i = k <;> simp [Pi.single_apply, hk]
    rw [hsingle, map_smul]
    rfl
  have hm (i : Fin n) : MemLp (fun x : Fin n → ℝ => x i) 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).2 (h i)
  have hs : MemLp (fun x : Fin n → ℝ => ∑ i, x i * L (Pi.single i 1) j) 2 μ := by
    apply memLp_finsetSum
    intro i hi
    exact (hm i).mul_const _
  apply hs.integrable_sq.congr
  filter_upwards [] with x
  rw [heval]

theorem vectorGaussian_linear_coordinate_sq_integrable {n m : ℕ} (v : ℝ≥0)
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (j : Fin m) :
    Integrable (fun x => (L x j)^2) (vectorGaussian (0 : Fin n → ℝ) v) :=
  linearMap_coordinate_sq_integrable _ L (varianceGaussian_coordinate_sq_integrable v) j

open Lean in
run_cmd do
  for decl in #[``linearMap_coordinate_sq_integrable, ``vectorGaussian_linear_coordinate_sq_integrable] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
