import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianNoiseComplement
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

set_option maxHeartbeats 1600000

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator

/-- Every finite real matrix admits a positive scaling whose residual Gaussian
covariance is positive semidefinite. -/
theorem gaussian_small_scale_psd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ (0 : Matrix (Fin m) (Fin m) ℝ) ≤
      1 - (δ • A) * (δ • A)ᵀ := by
  by_cases hm : m = 0
  · subst m
    refine ⟨1, by norm_num, ?_⟩
    have hone : (1 : Matrix (Fin 0) (Fin 0) ℝ) = 0 := Subsingleton.elim _ _
    have hz : ((1 : ℝ) • A) * ((1 : ℝ) • A)ᵀ = (0 : Matrix (Fin 0) (Fin 0) ℝ) := Subsingleton.elim _ _
    rw [hone, hz, sub_zero]
  letI : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
  let R : Matrix (Fin m) (Fin m) ℝ := A*Aᵀ
  let δ : ℝ := (‖R‖ + 1)⁻¹
  have hden : 0 < ‖R‖ + 1 := by positivity
  have hδ : 0 < δ := inv_pos.mpr hden
  have hδle : δ ≤ 1 := by
    dsimp [δ]
    apply (inv_le_one₀ hden).mpr
    linarith [norm_nonneg R]
  have hδeq : δ * (‖R‖ + 1) = 1 := by dsimp [δ]; field_simp
  let Q : Matrix (Fin m) (Fin m) ℝ := (δ • A) * (δ • A)ᵀ
  have hQ : 0 ≤ Q := by
    apply Matrix.PosSemidef.nonneg
    have hh := Matrix.posSemidef_self_mul_conjTranspose (δ • A)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hh
  have hQeq : Q = (δ*δ) • R := by
    simp [Q,R, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hnorm : ‖Q‖ ≤ 1 := by
    rw [hQeq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hδ.le hδ.le)]
    have hn : 0 ≤ ‖R‖ := norm_nonneg R
    nlinarith [mul_nonneg (sub_nonneg.mpr hδle) (mul_nonneg hδ.le hn)]
  refine ⟨δ,hδ,?_⟩
  change 0 ≤ 1-Q
  apply sub_nonneg.mpr
  have hspec (x : ℝ) (hx : x ∈ spectrum ℝ Q) : x ≤ 1 :=
    (Real.le_norm_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans hnorm)
  simpa using (le_algebraMap_of_spectrum_le (a := Q) (r := (1 : ℝ)) hspec hQ.isSelfAdjoint)

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_small_scale_psd).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_small_scale_psd depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
