import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectedNoise

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

/-- If the two matrices have complementary row covariance, the sum of their
independent standard Gaussian images is standard Gaussian. This permits the
complementary Gaussian to be degenerate. -/
theorem gaussian_noise_split_of_rows {ι κ τ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (a : ι → κ → ℝ) (b : ι → τ → ℝ)
    (h : ∀ i j, (∑ x, a i x * a j x) + (∑ y, b i y * b j y) = if i = j then 1 else 0) :
    ((Measure.pi (fun _ : κ => gaussianReal 0 1)).prod
      (Measure.pi (fun _ : τ => gaussianReal 0 1))).map
        (fun z i => (∑ x, z.1 x * a i x) + ∑ y, z.2 y * b i y) =
      Measure.pi (fun _ : ι => gaussianReal 0 1) := by
  let c : ι → κ ⊕ τ → ℝ := fun i z => Sum.elim (a i) (b i) z
  have hc (i j : ι) : ∑ z, c i z * c j z = if i = j then 1 else 0 := by
    simpa [c, Fintype.sum_sum_type] using h i j
  have hstd := standardGaussian_map_orthonormal_rows c hc
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : κ ⊕ τ => ℝ)
  have he := measurePreserving_sumPiEquivProdPi (fun _ : κ ⊕ τ => gaussianReal 0 1)
  rw [← he.map_eq, Measure.map_map (by fun_prop) e.measurable]
  convert hstd using 1
  congr 1
  funext z i
  simp [c, e, Fintype.sum_sum_type, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_noise_split_of_rows).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_noise_split_of_rows depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
