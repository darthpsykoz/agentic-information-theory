import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianNoiseUniformScale

set_option maxHeartbeats 1600000
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator

/-- One positive noise scale works for every matrix in a finite family, with
half the output covariance left over. The scale is independent of block length. -/
theorem gaussian_uniform_half_residual_dependent {ι : Type*} [Fintype ι] {m : ℕ} (d : ι → ℕ)
    (A : ∀ i, Matrix (Fin m) (Fin (d i)) ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, (0 : Matrix (Fin m) (Fin m) ℝ) ≤
      ((1/2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) - (δ • A i) * (δ • A i)ᵀ := by
  classical
  by_cases hm : m = 0
  · subst m
    refine ⟨1, by norm_num, ?_⟩
    intro i
    have h : (((1/2 : ℝ) • (1 : Matrix (Fin 0) (Fin 0) ℝ)) -
        ((1 : ℝ) • A i)*((1 : ℝ) • A i)ᵀ) = 0 := Subsingleton.elim _ _
    rw [h]
  letI : Nonempty (Fin m) := ⟨⟨0,Nat.pos_of_ne_zero hm⟩⟩
  let R : ι → Matrix (Fin m) (Fin m) ℝ := fun i => A i * (A i)ᵀ
  let T : ℝ := ∑ i, ‖R i‖
  let δ : ℝ := (2*(T+1))⁻¹
  have hT : 0 ≤ T := Finset.sum_nonneg (fun i _ => norm_nonneg (R i))
  have hden : 0 < 2*(T+1) := by positivity
  have hδ : 0 < δ := inv_pos.mpr hden
  have hδle : δ ≤ 1 := by
    dsimp [δ]
    apply (inv_le_one₀ hden).mpr
    linarith
  have hδeq : δ * (2*(T+1)) = 1 := by dsimp [δ]; field_simp
  refine ⟨δ,hδ,?_⟩
  intro i
  have hRi : ‖R i‖ ≤ T := Finset.single_le_sum (fun j _ => norm_nonneg (R j)) (Finset.mem_univ i)
  let Q : Matrix (Fin m) (Fin m) ℝ := (δ • A i) * (δ • A i)ᵀ
  have hQ : 0 ≤ Q := by
    apply Matrix.PosSemidef.nonneg
    have hh := Matrix.posSemidef_self_mul_conjTranspose (δ • A i)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hh
  have hQeq : Q = (δ*δ) • R i := by
    simp [Q,R, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hnorm : ‖Q‖ ≤ 1/2 := by
    rw [hQeq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hδ.le hδ.le)]
    have hn : 0 ≤ ‖R i‖ := norm_nonneg (R i)
    nlinarith [mul_nonneg (sub_nonneg.mpr hδle) (mul_nonneg hδ.le hn),
      mul_nonneg hδ.le (sub_nonneg.mpr hRi)]
  change 0 ≤ ((1/2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) - Q
  apply sub_nonneg.mpr
  have hspec (x : ℝ) (hx : x ∈ spectrum ℝ Q) : x ≤ 1/2 :=
    (Real.le_norm_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans hnorm)
  simpa [Algebra.algebraMap_eq_smul_one] using
    (le_algebraMap_of_spectrum_le (a := Q) (r := (1/2 : ℝ)) hspec hQ.isSelfAdjoint)

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_uniform_half_residual_dependent).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_uniform_half_residual_dependent depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
