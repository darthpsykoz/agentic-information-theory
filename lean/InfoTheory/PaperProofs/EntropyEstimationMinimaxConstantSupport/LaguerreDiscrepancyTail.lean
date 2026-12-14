import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.HankelPoisson
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! The Laguerre equation and the weighted integration by parts used to
control the mixed-Poisson discrepancy. -/

open MeasureTheory Set
open scoped BigOperators ContDiff Nat NNReal Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private noncomputable def shiftedLaguerreCoeff (k r m : ℕ) (u : ℝ) : ℝ :=
  (k.choose (m+r) : ℝ) * ((-u)^m / (m ! : ℝ))

private noncomputable def shiftedLaguerre (k r : ℕ) (u : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (k+1), shiftedLaguerreCoeff k r m u

private theorem shiftedLaguerre_zero (k : ℕ) (u : ℝ) :
    shiftedLaguerre k 0 u = ordinaryLaguerre k u := rfl

private theorem shiftedLaguerreCoeff_succ_hasDerivAt (k r m : ℕ) (u : ℝ) :
    HasDerivAt (shiftedLaguerreCoeff k r (m+1)) (-shiftedLaguerreCoeff k (r+1) m u) u := by
  have h := (((hasDerivAt_id u).neg.pow (m+1)).div_const ((m+1)! : ℝ)).const_mul
    (k.choose (m+1+r) : ℝ)
  convert h using 1
  · rfl
  · simp only [shiftedLaguerreCoeff, Pi.neg_apply, id_eq, Nat.add_sub_cancel_right,
      Nat.factorial_succ, Nat.cast_mul, show m+1+r = m+(r+1) by omega]
    push_cast
    field_simp

private theorem shiftedLaguerre_hasDerivAt (k r : ℕ) (u : ℝ) :
    HasDerivAt (shiftedLaguerre k r) (-shiftedLaguerre k (r+1) u) u := by
  have hzero : HasDerivAt (shiftedLaguerreCoeff k r 0) 0 u := by
    rw [show shiftedLaguerreCoeff k r 0 = (fun _ => (k.choose r : ℝ)) by
      funext x
      simp [shiftedLaguerreCoeff]]
    exact hasDerivAt_const u (k.choose r : ℝ)
  have h := HasDerivAt.fun_sum (u := Finset.range (k+1))
    (A := fun m => shiftedLaguerreCoeff k r m)
    (A' := fun m => m.casesOn 0 fun j => -shiftedLaguerreCoeff k (r+1) j u)
    (fun m _ => by cases m with
      | zero => exact hzero
      | succ m => exact shiftedLaguerreCoeff_succ_hasDerivAt k r m u)
  refine h.congr_deriv ?_
  rw [Finset.sum_range_succ', shiftedLaguerre, Finset.sum_range_succ]
  have hz : shiftedLaguerreCoeff k (r+1) k u = 0 := by
    simp [shiftedLaguerreCoeff, Nat.choose_eq_zero_of_lt (show k < k+(r+1) by omega)]
  simp only [add_zero, ← Finset.sum_neg_distrib, hz]
  exact add_zero _

private theorem ordinaryLaguerre_contDiff (k : ℕ) : ContDiff ℝ ∞ (ordinaryLaguerre k) := by
  unfold ordinaryLaguerre
  fun_prop

private theorem mul_shiftedLaguerre_succ (k r : ℕ) (u : ℝ) :
    u * shiftedLaguerre k (r+1) u =
      - ∑ m ∈ Finset.range (k+1), (m : ℝ) * shiftedLaguerreCoeff k r m u := by
  unfold shiftedLaguerre
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hz : shiftedLaguerreCoeff k (r+1) k u = 0 := by
    simp [shiftedLaguerreCoeff, Nat.choose_eq_zero_of_lt (show k < k+(r+1) by omega)]
  simp only [hz, add_zero, Nat.cast_zero, zero_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  simp only [shiftedLaguerreCoeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    show m+(r+1) = m+1+r by omega, pow_succ]
  field_simp

private theorem laguerre_coeff_recurrence {k m : ℕ} (hm : m ≤ k) :
    ((m : ℝ)+1) * (k.choose (m+1) : ℝ) + (m : ℝ) * (k.choose m : ℝ) =
      (k : ℝ) * (k.choose m : ℝ) := by
  have h : k.choose (m+1) * (m+1) + k.choose m * m = k.choose m * k := by
    rw [Nat.choose_succ_right_eq, ← Nat.mul_add, Nat.sub_add_cancel hm]
  exact_mod_cast (by simpa only [mul_comm] using h : (m+1) * k.choose (m+1) + m * k.choose m =
    k * k.choose m)

/-- The ordinary Laguerre differential equation, obtained from its finite
coefficient recurrence. -/
theorem ordinaryLaguerre_ode (k : ℕ) (u : ℝ) :
    u * deriv (deriv (ordinaryLaguerre k)) u +
      (1-u) * deriv (ordinaryLaguerre k) u + (k : ℝ) * ordinaryLaguerre k u = 0 := by
  have h₁ : deriv (ordinaryLaguerre k) = fun x => -shiftedLaguerre k 1 x := by
    funext x
    exact (shiftedLaguerre_hasDerivAt k 0 x).deriv
  have h₂ : deriv (deriv (ordinaryLaguerre k)) u = shiftedLaguerre k 2 u := by
    rw [h₁]
    change deriv (-shiftedLaguerre k 1) u = _
    simpa only [neg_neg] using (shiftedLaguerre_hasDerivAt k 1 u).neg.deriv
  rw [h₂, h₁, ← shiftedLaguerre_zero]
  calc
    _ = u * shiftedLaguerre k 2 u + u * shiftedLaguerre k 1 u -
          shiftedLaguerre k 1 u + (k : ℝ) * shiftedLaguerre k 0 u := by ring
    _ = ∑ m ∈ Finset.range (k+1),
        (-((m : ℝ) * shiftedLaguerreCoeff k 1 m u) -
          (m : ℝ) * shiftedLaguerreCoeff k 0 m u - shiftedLaguerreCoeff k 1 m u +
            (k : ℝ) * shiftedLaguerreCoeff k 0 m u) := by
      rw [mul_shiftedLaguerre_succ k 1, mul_shiftedLaguerre_succ k 0]
      unfold shiftedLaguerre
      simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, add_comm, sub_eq_add_neg]
    _ = 0 := Finset.sum_eq_zero fun m hm => by
      have h := laguerre_coeff_recurrence (Finset.mem_range_succ_iff.mp hm)
      simp only [shiftedLaguerreCoeff, add_zero]
      linear_combination -((-u)^m / (m ! : ℝ)) * h

/-- The divergence-form operator for the Laguerre polynomial on the t scale,
parameterized by the reciprocal scale. -/
noncomputable def laguerreWeightedOperator (r : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t + (t-r) * deriv f t - r*t * deriv (deriv f) t

/-- The scaled polynomial is an eigenfunction of the weighted operator. -/
theorem laguerreWeightedOperator_eigenfunction {L : ℝ} (hL : L ≠ 0) (k : ℕ) (t : ℝ) :
    laguerreWeightedOperator L⁻¹ (fun x => ordinaryLaguerre k (L*x)) t =
      (k+1 : ℝ) * ordinaryLaguerre k (L*t) := by
  let P := ordinaryLaguerre k
  have hP := ordinaryLaguerre_contDiff k
  have h₁ : deriv (fun x => P (L*x)) = fun x => deriv P (L*x) * L := by
    funext x
    exact (((hP.differentiable (by norm_num)) (L*x)).hasDerivAt.comp x
      ((hasDerivAt_id x).const_mul L)).deriv.trans (by rw [mul_one])
  have hP' : Differentiable ℝ (deriv P) := (hP.iterate_deriv 1).differentiable (by norm_num)
  have h₂ : deriv (deriv (fun x => P (L*x))) t = deriv (deriv P) (L*t) * L^2 := by
    rw [h₁]
    have hd := (((hP' (L*t)).hasDerivAt.comp t ((hasDerivAt_id t).const_mul L)).mul_const L).deriv
    simpa only [Function.comp_def, id_eq, mul_one, pow_two, mul_assoc] using hd
  unfold laguerreWeightedOperator
  change P (L*t) + (t-L⁻¹) * deriv (fun x => P (L*x)) t -
    L⁻¹*t * deriv (deriv (fun x => P (L*x))) t = _
  rw [h₂, h₁]
  have h := ordinaryLaguerre_ode k (L*t)
  change (L*t) * deriv (deriv P) (L*t) + (1-L*t) * deriv P (L*t) +
    (k : ℝ) * P (L*t) = 0 at h
  field_simp
  linear_combination -h

run_cmd do
  for declaration in #[``ordinaryLaguerre_ode, ``laguerreWeightedOperator,
      ``laguerreWeightedOperator_eigenfunction] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
