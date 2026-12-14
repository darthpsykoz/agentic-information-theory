import InfoTheory.Bridge.Quantum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Exact entropies and conditioning for the Bell-state witness. -/

open InfoTheory InfoTheory.Bridge
open scoped Matrix

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

private def bellBasis : Matrix (Fin 4) (Fin 4) ℂ :=
  let c := (Real.sqrt 2 : ℂ) / 2
  !![c, 0, 0, c; 0, 1, 0, 0; 0, 0, 1, 0; c, 0, 0, -c]

private theorem bellBasis_unitary : bellBasisᴴ * bellBasis = 1 := by
  have hc : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bellBasis, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply,
      Matrix.one_apply, map_ofNat, ← pow_two, div_pow, hc]

private theorem bellBasis_selfAdjoint : bellBasisᴴ = bellBasis := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bellBasis, Matrix.conjTranspose_apply]

private def bellWithSpectrum (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  bellBasis * Matrix.diagonal (fun j => (p j : ℂ)) * bellBasisᴴ

private theorem entropy_bellWithSpectrum (p : Fin 4 → ℝ) :
    matEntropy (bellWithSpectrum p) = ∑ j : Fin 4, negPLogP (p j) := by
  exact (matEntropy_unitary_conj bellBasis bellBasis_unitary _).trans (matEntropy_diag_real p)

/-- The two Bell projectors for `(|00⟩ ± |11⟩)/√2`. -/
def bellPair (b : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  bellWithSpectrum (if b then ![0, 0, 0, 1] else ![1, 0, 0, 0])

/-- Depolarization at mixing weight one half on the first qubit. -/
def localHalfDepolarization (M : Matrix (Fin (2*2)) (Fin (2*2)) ℂ) :
    Matrix (Fin (2*2)) (Fin (2*2)) ℂ :=
  (1 / 2 : ℂ) • M + (1 / 4 : ℂ) • kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (partialTraceA M)

theorem bellPair_entries (b : Bool) : bellPair b =
    !![1/2, 0, 0, (if b then -(1/2) else 1/2);
      0, 0, 0, 0; 0, 0, 0, 0; (if b then -(1/2) else 1/2), 0, 0, 1/2] := by
  have hc : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [bellPair, bellWithSpectrum, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num [bellBasis, Matrix.conjTranspose_apply, Matrix.diagonal_apply, ← pow_two, div_pow, hc]

theorem bellPair_partialTrace (b : Bool) :
    partialTraceA (dA := 2) (dB := 2) (bellPair b) = (1/2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [bellPair_entries, partialTraceA, Fin.sum_univ_two, Matrix.one_apply]

private def pairMean (ρ σ : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1/2 : ℂ) • (ρ + σ)

private theorem bellWithSpectrum_affine (p q : Fin 4 → ℝ) (α β : ℝ) :
    bellWithSpectrum (fun i => α * p i + β * q i) =
      (α : ℂ) • bellWithSpectrum p + (β : ℂ) • bellWithSpectrum q := by
  have he : Matrix.diagonal (fun i => ((α * p i + β * q i : ℝ) : ℂ)) =
      (α : ℂ) • Matrix.diagonal (fun i => (p i : ℂ)) +
      (β : ℂ) • Matrix.diagonal (fun i => (q i : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  simp only [bellWithSpectrum, he, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

private theorem bellWithSpectrum_const (x : ℝ) :
    bellWithSpectrum (fun _ => x) = (x : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hU : bellBasis * bellBasisᴴ = 1 := by
    rw [bellBasis_selfAdjoint]
    simpa only [bellBasis_selfAdjoint] using bellBasis_unitary
  simp only [bellWithSpectrum, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hU]

private theorem localHalfDepolarization_bellPair_affine (b : Bool) :
    localHalfDepolarization (bellPair b) = (1/2 : ℂ) • bellPair b +
      (1/8 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hI : kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) ((1/2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (1/2 : ℂ) • kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    simp [kronMat, mul_left_comm]
  rw [localHalfDepolarization, bellPair_partialTrace, hI, kronMat_one, smul_smul]
  norm_num

theorem depolarizedBellPair_partialTrace (b : Bool) :
    partialTraceA (dA := 2) (dB := 2) (localHalfDepolarization (bellPair b)) =
      (1/2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [localHalfDepolarization_bellPair_affine]
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [bellPair_entries, partialTraceA, Fin.sum_univ_two, Matrix.one_apply]

theorem localHalfDepolarization_bellPair (b : Bool) :
    localHalfDepolarization (bellPair b) =
      bellWithSpectrum (if b then ![1/8, 1/8, 1/8, 5/8] else ![5/8, 1/8, 1/8, 1/8]) := by
  rw [localHalfDepolarization_bellPair_affine]
  have he : (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) := by norm_num
  rw [he, ← bellWithSpectrum_const]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  rw [← one_smul ℂ (bellWithSpectrum (fun _ => 1/8)), ← Complex.ofReal_one,
    bellPair, ← bellWithSpectrum_affine]
  congr 1
  funext i
  cases b <;> fin_cases i <;> norm_num

/-- The entropy gap exceeds the printed numerical lower bound, certified
by the rational partial sum for the logarithm. -/
theorem bellEntropyGap_strict :
    (1 / 4 : ℝ) < 0.262483 ∧
    (0.262483 : ℝ) < (5 / 8) * log2 5 - (3 / 4) * log2 3 := by
  constructor
  · norm_num
  have hL : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.sum_range_le_log_div (x := (209 / 6041 : ℝ)) (by norm_num) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at hl
  have hu := Real.log_two_lt_d9
  have he : Real.log (3125 / 2916) = 5 * Real.log 5 - 6 * Real.log 3 - 2 * Real.log 2 := by
    rw [show (3125 / 2916 : ℝ) = 5^5 / (3^6 * 2^2) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
    ring
  rw [he] at hl
  unfold log2
  rw [show (5 / 8 : ℝ) * (Real.log 5 / Real.log 2) - (3 / 4) * (Real.log 3 / Real.log 2) =
    ((5 / 8 : ℝ) * Real.log 5 - (3 / 4) * Real.log 3) / Real.log 2 by ring]
  exact (lt_div_iff₀ hL).mpr (by linarith)

private theorem spectrum_pairMean (p q : Fin 4 → ℝ) :
    pairMean (bellWithSpectrum p) (bellWithSpectrum q) =
      bellWithSpectrum (fun i => (1/2)*p i + (1/2)*q i) := by
  rw [pairMean, bellWithSpectrum_affine, smul_add]
  push_cast
  rfl

private theorem log2_eighths (x : ℝ) (hx : 0 < x) : log2 (x / 8) = log2 x - 3 := by
  have hd : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  unfold log2
  rw [Real.log_div hx.ne' (by norm_num), h8]
  field_simp

/-- Exact information calculation for the uniform Bell ensemble before the noise. -/
theorem bell_input_entropy_gap :
    matEntropy (pairMean (bellPair false) (bellPair true)) -
      (matEntropy (bellPair false) + matEntropy (bellPair true)) / 2 = 1 := by
  simp only [bellPair, Bool.false_eq_true, ite_false, ite_true, spectrum_pairMean,
    entropy_bellWithSpectrum, Fin.sum_univ_four]
  have hl : log2 (1 / 2) = -1 := by
    unfold log2
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub, neg_div,
      div_self (Real.log_pos (by norm_num)).ne']
  norm_num [negPLogP, hl] <;> simp [log2]

/-- Exact output entropy gap in bits for the manuscript's Bell witness. -/
theorem bell_output_entropy_gap :
    matEntropy (pairMean (localHalfDepolarization (bellPair false)) (localHalfDepolarization (bellPair true))) -
      (matEntropy (localHalfDepolarization (bellPair false)) +
        matEntropy (localHalfDepolarization (bellPair true))) / 2 =
      (5 / 8) * log2 5 - (3 / 4) * log2 3 := by
  simp only [localHalfDepolarization_bellPair, Bool.false_eq_true, ite_false, ite_true,
    spectrum_pairMean, entropy_bellWithSpectrum, Fin.sum_univ_four]
  have h1 := log2_eighths 1 (by norm_num)
  have h3 := log2_eighths 3 (by norm_num)
  have h5 := log2_eighths 5 (by norm_num)
  norm_num [negPLogP]
  rw [h1, h3, h5]
  simp [log2]
  ring

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
