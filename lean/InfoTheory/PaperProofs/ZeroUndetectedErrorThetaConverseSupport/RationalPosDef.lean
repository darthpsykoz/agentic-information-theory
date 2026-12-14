import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.RationalDensity

/-! An exact positive-definiteness test by rational Schur elimination. -/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

private def schurTail {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0

/-- Elimination checks positivity of every pivot. Symmetry is checked separately. -/
def positivePivots : (n : ℕ) → Matrix (Fin n) (Fin n) ℚ → Bool
  | 0, _ => true
  | n + 1, A => decide (0 < A 0 0) && positivePivots n (schurTail A)

private theorem schurTail_symmetric {F : Type*} [Field F] {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (hs : ∀ i j, A i j = A j i) :
    ∀ i j, schurTail A i j = schurTail A j i := by
  intro i j
  dsimp [schurTail]
  rw [hs i.succ j.succ, hs i.succ 0, hs j.succ 0, mul_comm (A 0 i.succ)]

private theorem schur_complete_square {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hs : ∀ i j, A i j = A j i) (ha : A 0 0 ≠ 0) (x : Fin (n + 1) → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = A 0 0 * (x 0 + (∑ j : Fin n, A 0 j.succ * x j.succ) / A 0 0)^2 +
      (fun i : Fin n => x i.succ) ⬝ᵥ (schurTail A *ᵥ fun i : Fin n => x i.succ) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ (f := fun j => A _ j * x j)]
  rw [Fin.sum_univ_succ]
  simp only [mul_add, Finset.sum_add_distrib, Matrix.of_apply, schurTail, sub_mul,
    Finset.sum_sub_distrib, mul_sub, mul_div_assoc, mul_assoc, ← Finset.mul_sum]
  simp_rw [hs (Fin.succ _) 0]
  let p : ℝ := A 0 0
  let v (i : Fin n) := A 0 i.succ * x i.succ
  have hleft : (∑ i : Fin n, x i.succ * (A 0 i.succ * x 0)) = (∑ i, v i) * x 0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by dsimp [v]; ring
  have hv : (∑ i : Fin n, x i.succ * (A 0 i.succ * ∑ j : Fin n, A 0 j.succ / p * x j.succ)) =
      (∑ i, v i) * ((∑ j, v j) / p) := by
    rw [Finset.sum_mul]
    have hsum : (∑ j : Fin n, A 0 j.succ / p * x j.succ) = (∑ j, v j) / p := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by dsimp [v]; ring
    rw [hsum]
    exact Finset.sum_congr rfl fun i _ => by dsimp [v]; ring
  rw [hleft, hv]
  dsimp [p, v]
  field_simp
  ring

private theorem posDef_iff_schurTail {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hs : ∀ i j, A i j = A j i) : A.PosDef ↔ 0 < A 0 0 ∧ (schurTail A).PosDef := by
  constructor
  · intro hA
    have ha := hA.diag_pos (i := 0)
    refine ⟨ha, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
    · ext i j
      simpa using schurTail_symmetric hs j i
    · intro y hy
      let x := Fin.cons (α := fun _ : Fin (n+1) => ℝ) (-(∑ j : Fin n, A 0 j.succ * y j) / A 0 0) y
      have hx : x ≠ 0 := by
        intro h
        apply hy
        funext j
        exact congrFun h j.succ
      have h := hA.dotProduct_mulVec_pos hx
      simp only [star_trivial] at h ⊢
      rw [schur_complete_square hs ha.ne'] at h
      simpa [x, neg_div] using h
  · rintro ⟨ha, hS⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j
      simpa using hs j i
    · intro x hx
      simp only [star_trivial]
      rw [schur_complete_square hs ha.ne']
      by_cases hy : (fun i : Fin n => x i.succ) = 0
      · have hx₀ : x 0 ≠ 0 := by
          intro h
          apply hx
          funext j
          exact Fin.cases h (congrFun hy) j
        rw [hy, Matrix.mulVec_zero, zero_dotProduct, add_zero]
        have hz (j : Fin n) : x j.succ = 0 := congrFun hy j
        simp [hz, ha, sq_pos_of_ne_zero hx₀]
      · have h := hS.dotProduct_mulVec_pos hy
        simp only [star_trivial] at h
        exact add_pos_of_nonneg_of_pos (by positivity) h

private theorem schurTail_map {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    schurTail (A.map fun q => (q : ℝ)) = (schurTail A).map fun q => (q : ℝ) := by
  ext i j
  simp [schurTail, Rat.cast_sub, Rat.cast_mul, Rat.cast_div]

/-- For a symmetric rational matrix, the Boolean pivot test is exact for the real SDP. -/
theorem positivePivots_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hs : ∀ i j, A i j = A j i) :
    positivePivots n A = true ↔ (A.map fun q => (q : ℝ)).PosDef := by
  induction n with
  | zero =>
    simp only [positivePivots, true_iff]
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    exact ⟨Subsingleton.elim _ _, fun x hx => (hx (Subsingleton.elim x 0)).elim⟩
  | succ n ih =>
    rw [positivePivots, Bool.and_eq_true, decide_eq_true_eq,
      posDef_iff_schurTail (A := A.map fun q => (q : ℝ))
        (fun i j => congrArg (fun q : ℚ => (q : ℝ)) (hs i j)), schurTail_map,
      ih _ (schurTail_symmetric hs)]
    simp only [Matrix.map_apply, Rat.cast_pos]

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
