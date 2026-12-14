import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.AmplitudeDamping

/-! The amplitude-damping channel and its exact adjoint identity. -/

open scoped Matrix BigOperators
open InfoTheory.Bridge
open InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity (amplitudeDamping)

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-- The paper's Kraus channel with loss parameter `γ` and survival amplitude
`√(1-γ)`. -/
def damp (γ : ℝ) (hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1) : QuantumChannel 2 2 :=
  amplitudeDamping (Real.sqrt (1-γ)) (Real.sqrt_nonneg _)
    ((Real.sqrt_le_sqrt (show 1 - γ ≤ 1 by linarith)).trans_eq Real.sqrt_one)

private theorem damp_kraus_zero (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (damp γ hγ0 hγ1).kraus (0 : Fin 2) = !![1, 0; 0, (Real.sqrt (1-γ) : ℂ)] := rfl

private theorem damp_kraus_one (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (damp γ hγ0 hγ1).kraus (1 : Fin 2) = !![0, (Real.sqrt γ : ℂ); 0, 0] := by
  change !![0, (Real.sqrt (1 - (Real.sqrt (1-γ)) ^ 2) : ℂ); 0, 0] = _
  rw [Real.sq_sqrt (by linarith), sub_sub_cancel]

private theorem damping_squares (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (Real.sqrt (1-γ) : ℂ)^2 = 1 - (γ : ℂ) ∧ (Real.sqrt γ : ℂ)^2 = (γ : ℂ) := by
  exact ⟨by exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hγ1),
    by exact_mod_cast Real.sq_sqrt hγ0⟩

/-- Heisenberg adjoint written using the same Kraus operators as the channel. -/
def dampAdjoint (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ j, ((damp γ hγ0 hγ1).kraus j)ᴴ * Z * (damp γ hγ0 hγ1).kraus j

theorem dampAdjoint_apply (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    dampAdjoint γ hγ0 hγ1 Z =
      !![Z 0 0, (Real.sqrt (1-γ) : ℂ) * Z 0 1;
        (Real.sqrt (1-γ) : ℂ) * Z 1 0, (γ : ℂ) * Z 0 0 + (1 - (γ : ℂ)) * Z 1 1] := by
  have h := damping_squares γ hγ0 hγ1
  change (∑ j : Fin 2, ((damp γ hγ0 hγ1).kraus j)ᴴ * Z * (damp γ hγ0 hγ1).kraus j) = _
  rw [Fin.sum_univ_two, damp_kraus_zero, damp_kraus_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  all_goals try exact mul_comm _ _
  calc
    _ = (Real.sqrt (1-γ) : ℂ)^2 * Z 1 1 + (Real.sqrt γ : ℂ)^2 * Z 0 0 := by ring
    _ = _ := by rw [h.1, h.2]; ring

/-- The adjoint identity of Theorem 4(1), valid for every matrix with zero
ground-state entry and hence for every Hermitian matrix in the paper. -/
theorem dampAdjoint_squared_of_zero_entry (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (Z : Matrix (Fin 2) (Fin 2) ℂ) (hZ : Z 0 0 = 0) :
    (dampAdjoint γ hγ0 hγ1 Z)^2 = (1 - (γ : ℂ)) • dampAdjoint γ hγ0 hγ1 (Z^2) := by
  have h := (damping_squares γ hγ0 hγ1).1
  rw [dampAdjoint_apply, dampAdjoint_apply, pow_two, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hZ]
  · linear_combination (Z 0 1 * Z 1 0) * h
  · ring
  · ring
  · linear_combination (Z 0 1 * Z 1 0) * h

private theorem adjoint_gap (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 - (γ : ℂ)) • dampAdjoint γ hγ0 hγ1 (Y^2) - (dampAdjoint γ hγ0 hγ1 Y)^2 =
      ((γ : ℂ) * (Y 0 0)^2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (2 * (γ : ℂ) * Y 0 0) • dampAdjoint γ hγ0 hγ1 Y := by
  have h := (damping_squares γ hγ0 hγ1).1
  simp only [dampAdjoint_apply, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · linear_combination -(Y 0 1 * Y 1 0) * h
  · ring
  · ring
  · linear_combination -(Y 0 1 * Y 1 0) * h

private theorem dampAdjoint_trace_duality (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ρ Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (ρ * dampAdjoint γ hγ0 hγ1 Y).trace = ((damp γ hγ0 hγ1).applyMat ρ * Y).trace := by
  unfold dampAdjoint QuantumChannel.applyMat
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  congr with i
  calc
    _ = ((ρ * ((damp γ hγ0 hγ1).kraus i)ᴴ * Y) * (damp γ hγ0 hγ1).kraus i).trace := by
      simp only [Matrix.mul_assoc]
    _ = ((damp γ hγ0 hγ1).kraus i * (ρ * ((damp γ hγ0 hγ1).kraus i)ᴴ * Y)).trace :=
      Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The centered SLD dual quadratic forms have the printed exact gap. -/
theorem dampAdjoint_centered_variance_gap (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ρ Y : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.trace = 1)
    (hY : ((damp γ hγ0 hγ1).applyMat ρ * Y).trace = 0) :
    (1 - (γ : ℂ)) * ((damp γ hγ0 hγ1).applyMat ρ * Y^2).trace -
      (ρ * (dampAdjoint γ hγ0 hγ1 Y)^2).trace = (γ : ℂ) * (Y 0 0)^2 := by
  rw [← dampAdjoint_trace_duality γ hγ0 hγ1 ρ (Y^2)]
  rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, ← Matrix.trace_sub, ← Matrix.mul_sub,
    adjoint_gap, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, dampAdjoint_trace_duality,
    hY, hρ, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, sub_zero]

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
