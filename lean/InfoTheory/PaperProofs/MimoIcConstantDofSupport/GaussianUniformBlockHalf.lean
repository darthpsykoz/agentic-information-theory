import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianNoiseUniformDependent
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianNoiseHalfSplit

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator

/-- One input-noise scale works for an entire finite family of possibly
unequal-width maps, every block length, and explicitly reserves an independent
half-standard output noise component. -/
theorem gaussian_uniform_half_split_all_blocks {ι : Type*} [Fintype ι] {m : ℕ}
    (d : ι → ℕ) (A : ∀ i, Matrix (Fin m) (Fin (d i)) ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∃ B : Matrix (Fin m) (Fin m) ℝ, ∀ n : ℕ,
      (Measure.pi (fun _ : Fin n =>
        (Measure.pi (fun _ : Fin (d i) => gaussianReal 0 1)).prod
          (Measure.pi (fun _ : Fin m ⊕ Fin m => gaussianReal 0 1)))).map
      (fun z t j => (∑ x, (z t).1 x * (δ * A i j x)) +
        ((Real.sqrt 2)⁻¹ * (z t).2 (.inl j) + ∑ y, (z t).2 (.inr y) * B j y)) =
      Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin m => gaussianReal 0 1)) := by
  obtain ⟨δ,hδ,hpsd⟩ := gaussian_uniform_half_residual_dependent d A
  refine ⟨δ,hδ,?_⟩
  intro i
  obtain ⟨B,hB⟩ := gaussian_half_noise_split (δ • A i) (hpsd i)
  refine ⟨B,?_⟩
  intro n
  have hf : Measurable (fun z : (Fin (d i) → ℝ) × (Fin m ⊕ Fin m → ℝ) => fun j =>
      (∑ x, z.1 x * (δ * A i j x)) +
        ((Real.sqrt 2)⁻¹ * z.2 (.inl j) + ∑ y, z.2 (.inr y) * B j y)) := by fun_prop
  rw [Measure.pi_map_pi (fun _ => hf.aemeasurable)]
  congr 1
  funext t
  simpa only [Matrix.smul_apply, smul_eq_mul] using hB

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_uniform_half_split_all_blocks).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_uniform_half_split_all_blocks depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
