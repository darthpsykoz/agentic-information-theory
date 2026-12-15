import InfoTheory.PaperProofs.MimoIcConstantDofSupport.RestrictedProjection

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open scoped BigOperators

private theorem real_index {n : ℕ} (x : Fin n → ℂ) (i : Fin n) (j : Fin 2) :
    projectionRealVector x (finProdFinEquiv (i,j)) = if j = 0 then (x i).re else (x i).im := by
  simp [projectionRealVector]

private theorem complex_real {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    projectionComplexVector (projectionRealVector x) i = x i := by
  apply Complex.ext
  · change projectionRealVector x (finProdFinEquiv (i,0)) = (x i).re
    simp [real_index]
  · change projectionRealVector x (finProdFinEquiv (i,1)) = (x i).im
    simp [real_index]

private theorem real_complex {n : ℕ} (x : Fin (n*2) → ℝ) :
    projectionRealVector (projectionComplexVector x) = x := by
  funext i
  obtain ⟨⟨j,k⟩,rfl⟩ := (finProdFinEquiv (m := n) (n := 2)).surjective i
  fin_cases k <;> simp only [real_index, ↓reduceIte]
  · change x (finProdFinEquiv (j,0)) = x (finProdFinEquiv (j,0)); rfl
  · change x (finProdFinEquiv (j,1)) = x (finProdFinEquiv (j,1)); rfl

private theorem real_distance_sq {n : ℕ} (x y : Fin (n*2) → ℝ) :
    realCoordinateDistance x y ^ 2 = ∑ i, ‖projectionComplexVector x i - projectionComplexVector y i‖^2 := by
  rw [realCoordinateDistance, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    ← (finProdFinEquiv (m := n) (n := 2)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
  simp only [projectionComplexVector, Complex.sub_re, Complex.sub_im, pow_two]
  rfl

 def pairSignals {n m : ℕ} (p : (Fin (n*2) → ℝ) × (Fin (m*2) → ℝ)) : Fin ((n+m)*2) → ℝ :=
  projectionRealVector (Fin.append (projectionComplexVector p.1) (projectionComplexVector p.2))

theorem continuous_pairSignals {n m : ℕ} : Continuous (pairSignals (n := n) (m := m)) := by
  apply continuous_pi
  intro z
  obtain ⟨⟨i,k⟩,rfl⟩ := (finProdFinEquiv (m := n+m) (n := 2)).surjective z
  induction i using Fin.addCases with
  | left i =>
    fin_cases k <;> simp only [pairSignals, real_index, Fin.append_left, ↓reduceIte] <;>
      unfold projectionComplexVector <;> split_ifs <;> fun_prop
  | right i =>
    fin_cases k <;> simp only [pairSignals, real_index, Fin.append_right, ↓reduceIte] <;>
      unfold projectionComplexVector <;> split_ifs <;> fun_prop

theorem pairSignals_distance {n m : ℕ} (p q : (Fin (n*2) → ℝ) × (Fin (m*2) → ℝ)) :
    realCoordinateDistance (pairSignals p) (pairSignals q) ^ 2 =
      realCoordinateDistance p.1 q.1 ^ 2 + realCoordinateDistance p.2 q.2 ^ 2 := by
  rw [real_distance_sq, real_distance_sq, real_distance_sq, Fin.sum_univ_add]
  simp [pairSignals, complex_real]

theorem mimoRestrictedProjection_pairSignals {n m : ℕ} (D : Fin m → Fin n → ℝ × ℝ)
    (p : (Fin (n*2) → ℝ) × (Fin (m*2) → ℝ)) :
    mimoRestrictedProjection (v := m) D (pairSignals p) =
      projectionRealVector (fun j => ∑ i, projectionComplexCell (D j i) * projectionComplexVector p.1 i) + p.2 := by
  ext j
  obtain ⟨⟨a,k⟩,rfl⟩ := (finProdFinEquiv (m := m) (n := 2)).surjective j
  have hj : a.val < m := a.isLt
  have hp := congrFun (real_complex p.2) (finProdFinEquiv (a,k))
  simp only [mimoRestrictedProjection, pairSignals, complex_real, Fin.append_left,
    Fin.append_right, dif_pos hj, real_index, Pi.add_apply]
  rw [← hp]
  simp only [real_index]
  split_ifs <;> simp

open Lean in
run_cmd do
  for decl in #[``continuous_pairSignals, ``pairSignals_distance, ``mimoRestrictedProjection_pairSignals] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
