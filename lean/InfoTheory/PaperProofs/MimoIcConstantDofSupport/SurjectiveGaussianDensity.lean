import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SurjectiveOrthonormal

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped ENNReal NNReal BigOperators

/-- A surjective linear image of an iid standard Gaussian vector is dominated
by a finite multiple of Lebesgue measure. -/
theorem surjective_matrix_gaussian_le_volume {n m : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (hM : Function.Surjective M.mulVec) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (vectorGaussian (0 : Fin n → ℝ) 1).map M.mulVec ≤ C • volume := by
  obtain ⟨a,c,ha,hc⟩ := independent_rows_orthonormal_decomposition M
    (surjective_matrix_linearIndependent_rows M hM)
  let A : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Matrix.toLin' (Matrix.of c)
  let T : (Fin n → ℝ) → (Fin m → ℝ) := fun x i => ∑ u, x u * a i u
  have hfactor (x : Fin n → ℝ) : M.mulVec x = A (T x) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hc, Finset.sum_mul, A, Matrix.toLin'_apply,
      Matrix.of_apply, T, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro u hu
    ring
  have hsurj : Function.Surjective A := by
    intro y
    obtain ⟨x,hx⟩ := hM y
    exact ⟨T x, (hfactor x).symm.trans hx⟩
  have hdet : LinearMap.det A ≠ 0 := by
    intro hd
    exact (LinearMap.range_lt_top_of_det_eq_zero hd).ne (LinearMap.range_eq_top.mpr hsurj)
  obtain ⟨C,hC,hbound⟩ := gaussian_orthonormal_factor_le_volume a ha A hdet
  refine ⟨C,hC,?_⟩
  convert hbound using 1
  congr 1
  funext x
  exact hfactor x

theorem surjective_linear_gaussian_le_volume {n m : ℕ}
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hL : Function.Surjective L) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (vectorGaussian (0 : Fin n → ℝ) 1).map L ≤ C • volume := by
  let M : Matrix (Fin m) (Fin n) ℝ := LinearMap.toMatrix' L
  have hfun : M.mulVec = L := by
    funext x
    change Matrix.toLin' M x = L x
    simp [M]
  have hM : Function.Surjective M.mulVec := hfun ▸ hL
  simpa only [hfun] using surjective_matrix_gaussian_le_volume M hM

open Lean in
run_cmd do
  for decl in #[``surjective_matrix_gaussian_le_volume, ``surjective_linear_gaussian_le_volume] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
