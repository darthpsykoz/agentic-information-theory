import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic

/-! Primal and dual Petz forms in the reference state's eigenbasis. -/

open scoped Matrix

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

variable {ι : Type*} [Fintype ι]

/-- A real weighted quadratic form in the reference eigenbasis. -/
noncomputable def weightedMatrixForm (w : ι → ι → ℝ) (A : Matrix ι ι ℂ) : ℝ :=
  ∑ i, ∑ j, w i j * Complex.normSq (A i j)

private theorem weightedMatrixForm_split (w : ι → ι → ℝ) (hw : ∀ i j, w i j = w j i)
    (H K : Matrix ι ι ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian) :
    weightedMatrixForm w (H + Complex.I • K) =
      weightedMatrixForm w H + weightedMatrixForm w K := by
  let cross : ι → ι → ℝ := fun i j =>
    w i j * (2 * ((H i j).im * (K i j).re - (H i j).re * (K i j).im))
  have hcross (i j : ι) : cross j i = -cross i j := by
    have hHij : H j i = star (H i j) := (congrFun (congrFun hH j) i).symm
    have hKij : K j i = star (K i j) := (congrFun (congrFun hK j) i).symm
    dsimp [cross]
    rw [hHij, hKij, hw j i]
    simp
    ring
  have hzero : (∑ i, ∑ j, cross i j) = 0 := by
    have hv : (∑ i, ∑ j, cross i j) = -(∑ i, ∑ j, cross i j) := by
      calc
        _ = ∑ i, ∑ j, cross j i := Finset.sum_comm
        _ = ∑ i, ∑ j, -cross i j := by
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hcross i j
        _ = _ := by simp only [Finset.sum_neg_distrib]
    linarith
  unfold weightedMatrixForm
  have hn (i j : ι) : w i j * Complex.normSq ((H + Complex.I • K) i j) =
      w i j * Complex.normSq (H i j) + w i j * Complex.normSq (K i j) + cross i j := by
    simp [Matrix.add_apply, Matrix.smul_apply, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, cross]
    ring
  simp_rw [hn, Finset.sum_add_distrib, hzero, add_zero]

/-- Lemma 1 for both forms with coefficients `m⁻¹` and `m`. The eigenvalues
are arbitrary and only the symmetry of the associated mean is used. -/
theorem petzForms_hermitian_split (m : ℝ → ℝ → ℝ) (hm : ∀ a b, m a b = m b a)
    (eigenval : ι → ℝ) (H K : Matrix ι ι ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian) :
    weightedMatrixForm (fun i j => (m (eigenval i) (eigenval j))⁻¹) (H + Complex.I • K) =
        weightedMatrixForm (fun i j => (m (eigenval i) (eigenval j))⁻¹) H +
        weightedMatrixForm (fun i j => (m (eigenval i) (eigenval j))⁻¹) K ∧
      weightedMatrixForm (fun i j => m (eigenval i) (eigenval j)) (H + Complex.I • K) =
        weightedMatrixForm (fun i j => m (eigenval i) (eigenval j)) H +
        weightedMatrixForm (fun i j => m (eigenval i) (eigenval j)) K := by
  exact ⟨weightedMatrixForm_split _ (fun i j => congrArg Inv.inv (hm (eigenval i) (eigenval j))) H K hH hK,
    weightedMatrixForm_split _ (fun i j => hm (eigenval i) (eigenval j)) H K hH hK⟩

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
