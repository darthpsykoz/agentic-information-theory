import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianNoiseSplit
import Mathlib.Probability.Distributions.Gaussian.Multivariate

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator

/-- A positive-semidefinite residual covariance has a matrix square root whose
rows complement the signal-noise rows. -/
theorem gaussian_complement_matrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : (0 : Matrix (Fin m) (Fin m) ℝ) ≤ 1 - A * Aᵀ) :
    ∃ B : Matrix (Fin m) (Fin m) ℝ,
      ∀ i j, (∑ x, A i x * A j x) + (∑ y, B i y * B j y) = if i = j then 1 else 0 := by
  let R := 1 - A*Aᵀ
  let B := CFC.sqrt R
  have hs : IsSelfAdjoint B := (CFC.sqrt_nonneg R).isSelfAdjoint
  have ht : Bᵀ = B := by
    ext i j
    have h := congrFun (congrFun hs.star_eq i) j
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using h
  have hsq : B*B = R := CFC.sqrt_mul_sqrt_self R hA
  refine ⟨B, ?_⟩
  intro i j
  have hh := congrFun (congrFun hsq i) j
  simp only [R, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply] at hh
  have hb : ∀ y, B y j = B j y := by
    intro y
    exact congrFun (congrFun ht j) y
  simp_rw [hb] at hh
  split_ifs at hh ⊢ <;> linarith

/-- Gaussian covariance splitting under an explicit semidefinite residual. -/
theorem gaussian_noise_split_of_psd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : (0 : Matrix (Fin m) (Fin m) ℝ) ≤ 1 - A * Aᵀ) :
    ∃ B : Matrix (Fin m) (Fin m) ℝ,
      ((Measure.pi (fun _ : Fin n => gaussianReal 0 1)).prod
        (Measure.pi (fun _ : Fin m => gaussianReal 0 1))).map
          (fun z i => (∑ x, z.1 x * A i x) + ∑ y, z.2 y * B i y) =
        Measure.pi (fun _ : Fin m => gaussianReal 0 1) := by
  obtain ⟨B,hB⟩ := gaussian_complement_matrix A hA
  exact ⟨B, gaussian_noise_split_of_rows A B hB⟩

open Lean in
run_cmd do
  for decl in #[``gaussian_complement_matrix, ``gaussian_noise_split_of_psd] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
