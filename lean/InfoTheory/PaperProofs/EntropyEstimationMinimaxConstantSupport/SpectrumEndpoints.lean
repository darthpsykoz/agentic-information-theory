import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableSpectrum
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Endpoint jets of the rational lower-certificate polynomial. -/

open Function Polynomial

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private theorem iteratedDeriv_polynomial (p : ℝ[X]) (j : ℕ) :
    iteratedDeriv j (fun t => p.eval t) = fun t => ((derivative^[j]) p).eval t := by
  rw [iteratedDeriv_eq_iterate]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext t
    exact Polynomial.deriv _

private theorem endpoint_of_power_dvd {p : ℝ[X]} {x : ℝ} {j : ℕ}
    (h : (X-C x)^6 ∣ p) (hj : j < 6) :
    ((derivative^[j]) p).eval x = 0 := by
  have h' : (X-C x)^(6-j) ∣ (derivative^[j]) p :=
    pow_sub_dvd_iterate_derivative_of_pow_dvd j h
  have hd : X-C x ∣ (X-C x)^(6-j) := dvd_pow_self _ (by omega)
  exact dvd_iff_isRoot.mp (hd.trans h')

/-- The first six derivative jets vanish at both rational endpoints. -/
theorem spectrum_endpoints (l u : ℚ) (q : ℚ[X]) :
    let p := fun t => ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval t
    ∀ j : ℕ, j < 6 → iteratedDeriv j p (l : ℝ) = 0 ∧ iteratedDeriv j p (u : ℝ) = 0 := by
  intro p j hj
  let P := (computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)
  have hp : P = (X-C (l : ℝ))^6*(X-C (u : ℝ))^6*q.map (Rat.castHom ℝ) := by
    simp [P, computableSpectrumPolynomial]
  change iteratedDeriv j (fun t => P.eval t) (l : ℝ) = 0 ∧
    iteratedDeriv j (fun t => P.eval t) (u : ℝ) = 0
  rw [iteratedDeriv_polynomial]
  constructor
  · apply endpoint_of_power_dvd _ hj
    rw [hp]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · apply endpoint_of_power_dvd _ hj
    rw [hp]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

run_cmd do
  let axioms ← Lean.collectAxioms ``spectrum_endpoints
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "spectrum_endpoints depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
