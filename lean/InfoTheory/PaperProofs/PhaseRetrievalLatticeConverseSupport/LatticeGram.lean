import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexConverse
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! The actual complex graph lattice and Hermitian Gram identity in Theorem 4. -/

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

open Matrix
open scoped Matrix GaussianInt

/-- The manuscript's projector `I - A (Aᴴ A)⁻¹ Aᴴ`. -/
noncomputable def nullProjector {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  1 - A * (Aᴴ * A)⁻¹ * Aᴴ

theorem nullProjector_mul {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℂ)
    (hA : IsUnit (Aᴴ * A).det) : nullProjector A * A = 0 := by
  unfold nullProjector
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (A * (Aᴴ * A)⁻¹) Aᴴ A,
    Matrix.mul_assoc A _ _, nonsing_inv_mul _ hA, Matrix.mul_one, sub_self]

theorem nullProjector_hermitian {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℂ) :
    (nullProjector A).IsHermitian := by
  unfold nullProjector
  exact isHermitian_one.sub (isHermitian_mul_mul_conjTranspose A
    (isHermitian_conjTranspose_mul_self A).inv)

theorem nullProjector_sq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℂ)
    (hA : IsUnit (Aᴴ * A).det) : nullProjector A * nullProjector A = nullProjector A := by
  conv_lhs => rhs; unfold nullProjector
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nullProjector_mul A hA,
    Matrix.zero_mul, Matrix.zero_mul, sub_zero]

noncomputable def measuredVector {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℂ) (x : Fin d → ℂ) : Fin m → ℂ :=
  ((Real.sqrt d)⁻¹ : ℝ) • (A *ᵥ x)

noncomputable def magnitudeDiagonal {m : ℕ} (z : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  diagonal fun j => (‖z j‖ : ℂ)

private theorem magnitudeDiagonal_hermitian {m : ℕ} (z : Fin m → ℂ) : (magnitudeDiagonal z).IsHermitian := by
  unfold magnitudeDiagonal IsHermitian
  rw [diagonal_conjTranspose]
  congr 1

/-- The planted phase satisfies the exact relation `P D s = 0`. -/
theorem planted_phase_null_relation {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℂ) (x : Fin d → ℂ)
    (hA : IsUnit (Aᴴ * A).det) :
    (nullProjector A * magnitudeDiagonal (measuredVector A x)) *ᵥ
      (fun j => latticePhase (measuredVector A x j)) = 0 := by
  let z := measuredVector A x
  have hz : magnitudeDiagonal z *ᵥ (fun j => latticePhase (z j)) = z := by
    ext j
    rw [magnitudeDiagonal, mulVec_diagonal]
    by_cases h : z j = 0
    · simp [h, latticePhase]
    · have hn : ‖z j‖ ≠ 0 := by simpa using h
      rw [latticePhase, ← Complex.real_smul, smul_smul, mul_inv_cancel₀ hn, one_smul]
  change (nullProjector A * magnitudeDiagonal z) *ᵥ _ = 0
  rw [← mulVec_mulVec, hz]
  dsimp only [z, measuredVector]
  rw [mulVec_smul, mulVec_mulVec, nullProjector_mul A hA, zero_mulVec, smul_zero]

/-- The complex graph basis with columns `(e_j, N P D e_j)`. -/
noncomputable def latticeBasis {m : ℕ} (P D : Matrix (Fin m) (Fin m) ℂ) (N : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m) ℂ := fromRows 1 (N • (P*D))

/-- The true Gaussian-integer lattice map with its horizontal and vertical coordinates. -/
noncomputable def gaussianLatticeVector {m : ℕ} (P D : Matrix (Fin m) (Fin m) ℂ) (N : ℝ)
    (u : Fin m → GaussianInt) : (Fin m ⊕ Fin m) → ℂ :=
  latticeBasis P D N *ᵥ fun j => (u j : ℂ)

theorem gaussianLatticeVector_eq {m : ℕ} (P D : Matrix (Fin m) (Fin m) ℂ) (N : ℝ)
    (u : Fin m → GaussianInt) :
    gaussianLatticeVector P D N u =
      Sum.elim (fun j => (u j : ℂ)) (N • (P *ᵥ (D *ᵥ fun j => (u j : ℂ)))) := by
  rw [gaussianLatticeVector, latticeBasis, fromRows_mulVec, one_mulVec, smul_mulVec, mulVec_mulVec]

theorem gaussianLatticeVector_injective {m : ℕ} (P D : Matrix (Fin m) (Fin m) ℂ) (N : ℝ) :
    Function.Injective (gaussianLatticeVector P D N) := by
  intro u v huv
  rw [gaussianLatticeVector_eq, gaussianLatticeVector_eq] at huv
  funext j
  exact GaussianInt.toComplex_injective (congrFun huv (Sum.inl j))

/-- The Gram calculation in Theorem 4 uses the specified sensing matrix and magnitude diagonal. -/
theorem complex_lattice_gram {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℂ) (x : Fin d → ℂ)
    (N : ℝ) (hA : IsUnit (Aᴴ * A).det) :
    let P := nullProjector A
    let D := magnitudeDiagonal (measuredVector A x)
    let M := latticeBasis P D N
    Mᴴ * M = 1 + N^2 • (D*P*D) := by
  let P := nullProjector A
  let D := magnitudeDiagonal (measuredVector A x)
  change (latticeBasis P D N)ᴴ * latticeBasis P D N = _
  have hP : Pᴴ = P := nullProjector_hermitian A
  have hD : Dᴴ = D := magnitudeDiagonal_hermitian _
  have hh : (D * P) * (P * D) = D * P * D := by
    calc
      _ = D * ((P * P) * D) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [show P * P = P from nullProjector_sq A hA, Matrix.mul_assoc]
  rw [latticeBasis, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
    conjTranspose_one, one_mul, conjTranspose_smul, star_trivial, conjTranspose_mul, hP, hD,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hh, pow_two]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
