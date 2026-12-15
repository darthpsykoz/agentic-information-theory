import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianNoiseUniformScale

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator

/-- Square root of the residual after reserving half of the output covariance. -/
theorem gaussian_half_complement_matrix {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hA : (0 : Matrix (Fin m) (Fin m) ℝ) ≤
      ((1/2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) - A*Aᵀ) :
    ∃ B : Matrix (Fin m) (Fin m) ℝ, ∀ i j,
      (∑ x, A i x * A j x) + (∑ y, B i y * B j y) = if i = j then (1/2 : ℝ) else 0 := by
  let R := ((1/2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) - A*Aᵀ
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
  simp only [R, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.mul_apply, Matrix.transpose_apply] at hh
  have hb : ∀ y, B y j = B j y := fun y => congrFun (congrFun ht j) y
  simp_rw [hb] at hh
  split_ifs at hh ⊢ <;> simp_all <;> linarith

/-- Splitting with an explicit independent half-standard Gaussian component. -/
theorem gaussian_half_noise_split {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hA : (0 : Matrix (Fin m) (Fin m) ℝ) ≤
      ((1/2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) - A*Aᵀ) :
    ∃ B : Matrix (Fin m) (Fin m) ℝ,
      ((Measure.pi (fun _ : Fin d => gaussianReal 0 1)).prod
        (Measure.pi (fun _ : Fin m ⊕ Fin m => gaussianReal 0 1))).map
      (fun z i => (∑ x, z.1 x * A i x) +
        ((Real.sqrt 2)⁻¹ * z.2 (.inl i) + ∑ y, z.2 (.inr y) * B i y)) =
      Measure.pi (fun _ : Fin m => gaussianReal 0 1) := by
  obtain ⟨B,hB⟩ := gaussian_half_complement_matrix A hA
  let b : Fin m → Fin m ⊕ Fin m → ℝ := fun i z =>
    Sum.elim (fun j => if i = j then (Real.sqrt 2)⁻¹ else 0) (B i) z
  have hroot : ((Real.sqrt 2)⁻¹)^2 = (1/2 : ℝ) := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    field_simp [show Real.sqrt 2 ≠ 0 by positivity]
    nlinarith
  have hb (i j : Fin m) : (∑ z, b i z * b j z) =
      (if i = j then (1/2 : ℝ) else 0) + ∑ y, B i y * B j y := by
    simp only [b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    congr 1
    by_cases hij : i = j
    · subst j
      simp [← pow_two, hroot]
    · have hh : ∀ x, (if i = x then (Real.sqrt 2)⁻¹ else 0) *
          (if j = x then (Real.sqrt 2)⁻¹ else 0) = 0 := by
        intro x
        split_ifs with hi hj <;> simp_all
      simp [hij, hh]
  have hcov (i j : Fin m) : (∑ x, A i x * A j x) + (∑ z, b i z * b j z) =
      if i = j then 1 else 0 := by
    rw [hb]
    have h := hB i j
    split_ifs at h ⊢ <;> linarith
  refine ⟨B, ?_⟩
  have hh := gaussian_noise_split_of_rows A b hcov
  convert hh using 1
  congr 1
  funext z i
  simp [b, Fintype.sum_sum_type, Finset.sum_ite_eq, mul_comm]

open Lean in
run_cmd do
  for decl in #[``gaussian_half_complement_matrix, ``gaussian_half_noise_split] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
