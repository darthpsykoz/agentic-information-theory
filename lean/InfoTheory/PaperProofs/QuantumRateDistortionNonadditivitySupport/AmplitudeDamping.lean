import InfoTheory.Bridge.Quantum

/-! The amplitude-damping Kraus witness and its exact distortion and entropy. -/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open InfoTheory.Bridge

noncomputable section

/-- The diagonal qubit source `ρₚ`. -/
def biasedQubit (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)]

/-- Kraus formula for entanglement fidelity, using the source density matrix. -/
def entanglementFidelity {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (N : QuantumChannel d d) : ℝ :=
  ∑ j, ‖(ρ * N.kraus j).trace‖ ^ 2

private def dampingKraus (ell : ℝ) (j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if j = 0 then !![1, 0; 0, (ell : ℂ)]
  else !![0, (Real.sqrt (1 - ell ^ 2) : ℂ); 0, 0]

/-- The paper's asymmetric amplitude-damping channel. -/
def amplitudeDamping (ell : ℝ) (hell₀ : 0 ≤ ell) (hell₁ : ell ≤ 1) : QuantumChannel 2 2 where
  numKraus := 2
  kraus := dampingKraus ell
  tracePreserving := by
    have hs : (Real.sqrt (1 - ell ^ 2)) ^ 2 = 1 - ell ^ 2 :=
      Real.sq_sqrt (by nlinarith [mul_nonneg hell₀ (sub_nonneg.mpr hell₁)])
    have hsC : ((Real.sqrt (1 - ell ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (ell : ℂ) ^ 2 := by exact_mod_cast hs
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [dampingKraus, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, ← pow_two, hsC]

/-- Exact fidelity on the diagonal source for the Kraus witness. -/
theorem amplitudeDamping_fidelity (p ell : ℝ) (hell₀ : 0 ≤ ell) (hell₁ : ell ≤ 1) :
    entanglementFidelity (biasedQubit p) (amplitudeDamping ell hell₀ hell₁) =
      (p + (1 - p) * ell) ^ 2 := by
  change (∑ j : Fin 2, ‖(biasedQubit p * dampingKraus ell j).trace‖ ^ 2) = _
  have htrace : (biasedQubit p * dampingKraus ell 0).trace = ((p + (1 - p) * ell : ℝ) : ℂ) := by
    norm_num [biasedQubit, dampingKraus, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two]
  have hzero : (biasedQubit p * dampingKraus ell 1).trace = 0 := by
    norm_num [biasedQubit, dampingKraus, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two]
  rw [Fin.sum_univ_two, htrace, hzero]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]

/-- Exact diagonal output for the Kraus witness. -/
theorem amplitudeDamping_output (p ell : ℝ) (hell₀ : 0 ≤ ell) (hell₁ : ell ≤ 1) :
    let q := (1 - p) * ell ^ 2
    (amplitudeDamping ell hell₀ hell₁).applyMat (biasedQubit p) = biasedQubit (1 - q) := by
  intro q
  have hs : (Real.sqrt (1 - ell ^ 2)) ^ 2 = 1 - ell ^ 2 :=
    Real.sq_sqrt (by nlinarith [mul_nonneg hell₀ (sub_nonneg.mpr hell₁)])
  have hsC : ((Real.sqrt (1 - ell ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (ell : ℂ) ^ 2 := by exact_mod_cast hs
  change (∑ j : Fin 2, dampingKraus ell j * biasedQubit p * (dampingKraus ell j)ᴴ) = _
  rw [Fin.sum_univ_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [dampingKraus, biasedQubit, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, q] <;>
    ring_nf
  rw [hsC]
  ring

/-- The parameter from the manuscript realizes every distortion up to `1 - p²`,
with the exact one-copy output entropy appearing in `A(p,D)`. -/
theorem amplitudeDamping_at_distortion {p D : ℝ} (hp₀ : 1 / 2 ≤ p) (hp₁ : p < 1)
    (hD₀ : 0 ≤ D) (hD₁ : D ≤ 1 - p ^ 2) :
    let ell := (Real.sqrt (1 - D) - p) / (1 - p)
    ∃ (hell₀ : 0 ≤ ell) (hell₁ : ell ≤ 1),
      1 - entanglementFidelity (biasedQubit p) (amplitudeDamping ell hell₀ hell₁) = D ∧
      matEntropy ((amplitudeDamping ell hell₀ hell₁).applyMat (biasedQubit p)) =
        binaryEntropy ((Real.sqrt (1 - D) - p) ^ 2 / (1 - p)) := by
  intro ell
  have hr : 0 < 1 - p := by linarith
  have hp : 0 ≤ p := by linarith
  have hrad : 0 ≤ 1 - D := by nlinarith
  have hpz : p ≤ Real.sqrt (1 - D) := by
    rw [← Real.sqrt_sq hp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hz₁ : Real.sqrt (1 - D) ≤ 1 := by
    calc Real.sqrt (1 - D) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hell₀ : 0 ≤ ell := div_nonneg (sub_nonneg.mpr hpz) hr.le
  have hell₁ : ell ≤ 1 := (div_le_one hr).mpr (by linarith)
  have hz : p + (1 - p) * ell = Real.sqrt (1 - D) := by
    dsimp [ell]
    field_simp
    ring
  have hq : (1 - p) * ell ^ 2 = (Real.sqrt (1 - D) - p) ^ 2 / (1 - p) := by
    dsimp [ell]
    field_simp
  refine ⟨hell₀, hell₁, ?_, ?_⟩
  · rw [amplitudeDamping_fidelity, hz, Real.sq_sqrt hrad]
    ring
  · rw [amplitudeDamping_output, hq]
    let q := (Real.sqrt (1 - D) - p) ^ 2 / (1 - p)
    have hm : biasedQubit (1 - q) = Matrix.diagonal (fun i : Fin 2 => ((![1 - q, q] i : ℝ) : ℂ)) := by
      unfold biasedQubit
      congr 1
      funext i
      fin_cases i <;> simp
    rw [hm, matEntropy_diag_real]
    change ∑ i : Fin 2, negPLogP (![1 - q, q] i) = binaryEntropy q
    simp [Fin.sum_univ_two, binaryEntropy, add_comm]

end

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
