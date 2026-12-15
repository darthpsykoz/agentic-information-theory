import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinEntropySeries
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinFejerTransfer
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Polynomial.Basic

/-! Best uniform approximation on the actual interval and annihilation of its degree-`d` space. -/

open Filter MeasureTheory Polynomial Real Set VectorMeasure

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The supremum error of an actual real polynomial on `[0,1]`. -/
noncomputable def bernsteinPolynomialError (p : ℝ[X]) : ℝ :=
  sSup ((fun x : ℝ => |x*Real.log x-p.eval x|) '' Icc 0 1)

/-- The paper's best degree-`d` polynomial approximation error for `x log x`. -/
noncomputable def bernsteinBestPolynomialError (d : ℕ) : ℝ :=
  sInf (bernsteinPolynomialError '' {p : ℝ[X] | p.natDegree ≤ d})

theorem bernsteinPolynomialError_bound (p : ℝ[X]) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |x*Real.log x-p.eval x| ≤ bernsteinPolynomialError p := by
  unfold bernsteinPolynomialError
  apply le_csSup
  · have hc : Continuous (fun x : ℝ => |x*Real.log x-p.eval x|) :=
      (Real.continuous_mul_log.sub p.continuous).abs
    exact (isCompact_Icc.image hc).bddAbove
  · exact mem_image_of_mem _ hx

theorem bernsteinPolynomialError_nonneg (p : ℝ[X]) : 0 ≤ bernsteinPolynomialError p :=
  (abs_nonneg _).trans (bernsteinPolynomialError_bound p (left_mem_Icc.mpr zero_le_one))

theorem bernsteinCosinePoint_mem_Icc (θ : ℝ) : bernsteinCosinePoint θ ∈ Icc (0 : ℝ) 1 := by
  unfold bernsteinCosinePoint
  exact ⟨by linarith [cos_le_one θ], by linarith [neg_one_le_cos θ]⟩

theorem bernsteinBestPolynomialError_eq_inf (d : ℕ) {L : ℝ}
    (hL : ∀ p : ℝ[X], p.natDegree ≤ d → L ≤ bernsteinPolynomialError p) :
    L ≤ bernsteinBestPolynomialError d :=
  le_csInf ⟨bernsteinPolynomialError 0,0, by simp, rfl⟩
    (by rintro _ ⟨p,hp,rfl⟩; exact hL p hp)

@[fun_prop] theorem bernsteinFejerWindow_continuous : Continuous bernsteinFejerWindow := by
  unfold bernsteinFejerWindow
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  fun_prop

theorem bernstein_window_integrable (ν : SignedMeasure ℝ)
    {f : ℝ → ℝ} {C : ℝ} (hf : Continuous f) (hb : ∀ r, ‖f r‖ ≤ C) : ν.Integrable f := by
  have hν : IsFiniteMeasure ν.variation :=
    ν.totalVariation_eq_variation ▸ inferInstanceAs (IsFiniteMeasure ν.totalVariation)
  exact (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)

private theorem bernstein_window_monomial_zero (ν : SignedMeasure ℝ) {d : ℝ} (hd : 0 < d)
    (hgap : ∀ s ∈ Icc (-(d+1)/d) ((d+1)/d), realSignedCosineTransform ν s = 0)
    (j : ℕ) (k : ℝ) (hk : |k|+(j : ℝ) ≤ d) :
    (∫ᵛ r, cos (k*(r/d))*cos (r/d)^j*bernsteinFejerWindow (r/d) ∂<•ν) = 0 := by
  induction j generalizing k with
  | zero =>
      simpa using bernsteinFejer_window_low_mode ν hd hgap (k := k) (by simpa using hk)
  | succ j ih =>
      let f (k r : ℝ) := cos (k*(r/d))*cos (r/d)^j*bernsteinFejerWindow (r/d)
      have hfi (k : ℝ) : ν.Integrable (f k) := by
        apply bernstein_window_integrable ν (C := 1)
        · unfold f
          fun_prop
        · intro r
          have hW := bernsteinFejerWindow_mem_Icc (r/d)
          dsimp [f]
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hW.1]
          exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)) hW.2).trans
            ((mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _))).trans
              (abs_cos_le_one _))
      have hsum (r : ℝ) : cos (k*(r/d))*cos (r/d)^(j+1)*bernsteinFejerWindow (r/d) =
          (1/2 : ℝ) • (f (k-1) r+f (k+1) r) := by
        have he := Real.two_mul_cos_mul_cos (k*(r/d)) (r/d)
        rw [show k*(r/d)-r/d = (k-1)*(r/d) by ring,
          show k*(r/d)+r/d = (k+1)*(r/d) by ring] at he
        dsimp [f]
        rw [pow_succ]
        calc
          _ = (1/2 : ℝ) * (2*cos (k*(r/d))*cos (r/d))*(cos (r/d)^j*bernsteinFejerWindow (r/d)) := by ring
          _ = _ := by rw [he]; ring
      have hminus : |k-1|+(j : ℝ) ≤ d := by
        have ha := abs_sub k 1
        norm_num at ha
        push_cast at hk
        linarith
      have hplus : |k+1|+(j : ℝ) ≤ d := by
        have ha := abs_add_le k 1
        norm_num at ha
        push_cast at hk
        linarith
      simp_rw [hsum]
      rw [VectorMeasure.integral_fun_smul, VectorMeasure.integral_fun_add (hfi (k-1)) (hfi (k+1))]
      change (1/2 : ℝ) • ((∫ᵛ r, f (k-1) r ∂<•ν) + (∫ᵛ r, f (k+1) r ∂<•ν)) = 0
      rw [show (∫ᵛ r, f (k-1) r ∂<•ν) = 0 from ih (k-1) hminus,
        show (∫ᵛ r, f (k+1) r ∂<•ν) = 0 from ih (k+1) hplus, add_zero, smul_zero]

/-- Every degree-`d` algebraic polynomial belongs to the annihilated Fejér-weighted subspace. -/
theorem bernstein_polynomial_window_zero (ν : SignedMeasure ℝ) {d : ℕ} (hd : 1 ≤ d)
    (hgap : ∀ s ∈ Icc (-((d : ℝ)+1)/(d : ℝ)) (((d : ℝ)+1)/(d : ℝ)),
      realSignedCosineTransform ν s = 0) (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    (∫ᵛ r, p.eval (bernsteinCosinePoint (r/d))*bernsteinFejerWindow (r/d) ∂<•ν) = 0 := by
  let q : ℝ[X] := p.comp (C (1/2)-C (1/2)*X)
  have hdeg : (C (1/2)-C (1/2)*X : ℝ[X]).natDegree ≤ 1 := by
    exact (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hq : q.natDegree ≤ d :=
    natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hdeg).trans (by simpa using hp))
  have he (r : ℝ) : p.eval (bernsteinCosinePoint (r/d)) =
      ∑ j ∈ Finset.range (q.natDegree+1), q.coeff j * cos (r/d)^j := by
    calc
      _ = q.eval (cos (r/d)) := by
        simp [q, bernsteinCosinePoint]
        congr 1
        ring
      _ = _ := by
        nth_rw 1 [q.as_sum_range_C_mul_X_pow]
        rw [eval_finsetSum]
        simp
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hfi (j : ℕ) : ν.Integrable (fun r => cos (r/d)^j*bernsteinFejerWindow (r/d)) := by
    apply bernstein_window_integrable ν (C := 1)
    · fun_prop
    · intro r
      have hW := bernsteinFejerWindow_mem_Icc (r/d)
      rw [norm_mul, norm_pow, Real.norm_eq_abs (cos _), Real.norm_of_nonneg hW.1]
      exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) hW.2).trans
        (pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _))
  simp_rw [he, Finset.sum_mul, mul_assoc]
  change (∫ᵛ r, ∑ j ∈ Finset.range (q.natDegree + 1),
    q.coeff j • (cos (r/d)^j*bernsteinFejerWindow (r/d)) ∂<•ν) = 0
  rw [VectorMeasure.integral_finsetSum (f := fun j r => q.coeff j •
    (cos (r/d)^j*bernsteinFejerWindow (r/d))) _ (fun j _ => (hfi j).smul (q.coeff j))]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' : (j : ℝ) ≤ (d : ℝ) := by
    have hjn : j ≤ d := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hq
    exact_mod_cast hjn
  have hz := bernstein_window_monomial_zero ν hd₀ hgap j 0 (by simpa using hj')
  simp only [zero_mul, cos_zero, one_mul] at hz
  change (∫ᵛ r, q.coeff j • (cos (r/d)^j*bernsteinFejerWindow (r/d)) ∂<•ν) = 0
  rw [VectorMeasure.integral_fun_smul, hz, smul_zero]

run_cmd do
  for declaration in #[``bernsteinPolynomialError, ``bernsteinBestPolynomialError,
      ``bernsteinPolynomialError_bound, ``bernstein_polynomial_window_zero] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
