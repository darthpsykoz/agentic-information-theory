import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-! An exact counterexample to the common-spectrum midpoint example. -/

namespace InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds

open Filter
open scoped Topology

noncomputable section

/-- The usual real inverse hyperbolic cotangent on w > 1. -/
def arccoth (w : ℝ) : ℝ := Real.log ((w + 1) / (w - 1)) / 2

/-- The normalized Gaussian power covariance multiplier
coth(s arccoth w) / w for the symplectic eigenvalue w. -/
def powerMultiplier (w s : ℝ) : ℝ :=
  Real.cosh (s * arccoth w) / (w * Real.sinh (s * arccoth w))

private theorem arccoth_pos {w : ℝ} (hw : 1 < w) : 0 < arccoth w := by
  have hden : 0 < w - 1 := sub_pos.mpr hw
  have hratio : 1 < (w + 1) / (w - 1) := (lt_div_iff₀ hden).mpr (by linarith)
  exact div_pos (Real.log_pos hratio) (by norm_num)

private theorem powerMultiplier_pos {w s : ℝ} (hw : 1 < w) (hs : 0 < s) :
    0 < powerMultiplier w s := by
  exact div_pos (Real.cosh_pos _) (mul_pos (by linarith)
    (Real.sinh_pos_iff.mpr (mul_pos hs (arccoth_pos hw))))

private theorem powerMultiplier_hasDerivAt {w s : ℝ} (hw : 1 < w) (hs : 0 < s) :
    HasDerivAt (powerMultiplier w)
      (-arccoth w / (w * Real.sinh (s * arccoth w) ^ 2)) s := by
  have h0 : 0 < Real.sinh (s * arccoth w) :=
    Real.sinh_pos_iff.mpr (mul_pos hs (arccoth_pos hw))
  have h1 := ((Real.hasDerivAt_cosh _).div (Real.hasDerivAt_sinh _) h0.ne').comp s
    ((hasDerivAt_id s).mul_const (arccoth w))
  have h2 := h1.div_const w
  convert h2 using 1
  · ext r
    simp only [powerMultiplier, Function.comp_apply, id_eq, Pi.div_apply]
    rw [div_div, mul_comm w]
  · simp only [id_eq, one_mul]
    have hsq := Real.cosh_sq_sub_sinh_sq (s * arccoth w)
    have hn : Real.sinh (s * arccoth w) * Real.sinh (s * arccoth w) -
        Real.cosh (s * arccoth w) * Real.cosh (s * arccoth w) = -1 := by nlinarith only [hsq]
    rw [hn]
    field_simp [h0.ne', (show w ≠ 0 by linarith)]

/-- Bob's displacement exponent for a unit position-only displacement.
The amplifier gain is two and the bath mean photon number is one third.
Inputs have covariances diag(2,1/2) and diag(1/2,2), so the output
covariances are diag(17/3,8/3) and diag(8/3,17/3). Their common
symplectic eigenvalue is sqrt((17/3)*(8/3)). -/
def sameSpectrumBobExponent (s : ℝ) : ℝ :=
  let w := Real.sqrt ((17 / 3 : ℝ) * (8 / 3))
  ((17 / 3) * powerMultiplier w s + (8 / 3) * powerMultiplier w (1 - s))⁻¹

/-- The midpoint derivative is strictly positive for this pair despite
the identical input and output covariance spectra. -/
theorem sameSpectrumBobExponent_deriv_pos :
    0 < deriv sameSpectrumBobExponent (1 / 2) := by
  let w := Real.sqrt ((17 / 3 : ℝ) * (8 / 3))
  have hw : 1 < w := by
    dsimp [w]
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  let s : ℝ := 1 / 2
  let f := powerMultiplier w
  let a := -arccoth w / (w * Real.sinh (s * arccoth w) ^ 2)
  have hs : 0 < s := by norm_num [s]
  have hmid : 1 - s = s := by norm_num [s]
  have ha : a < 0 := by
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (arccoth_pos hw)) (mul_pos (by linarith)
      (sq_pos_of_pos (Real.sinh_pos_iff.mpr (mul_pos hs (arccoth_pos hw)))))
  have h₁ : HasDerivAt f a s := powerMultiplier_hasDerivAt hw hs
  have h₂ : HasDerivAt (fun t => f (1 - t)) (-a) s := by
    have hf : HasDerivAt f a ((fun t : ℝ => 1 - t) s) := by
      change HasDerivAt f a (1 - s)
      rwa [hmid]
    have hLin := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
    simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using hf.comp s hLin
  have hd := (h₁.const_mul (17 / 3)).add (h₂.const_mul (8 / 3))
  have hz : 0 < (17 / 3) * f s + (8 / 3) * f (1 - s) := by
    rw [hmid]
    have hf : 0 < f s := powerMultiplier_pos hw hs
    positivity
  have hDeriv : HasDerivAt sameSpectrumBobExponent
      (-((17 / 3) * a + (8 / 3) * (-a)) / ((17 / 3) * f s + (8 / 3) * f (1 - s)) ^ 2) s :=
    hd.inv hz.ne'
  change 0 < deriv sameSpectrumBobExponent s
  rw [hDeriv.deriv]
  exact div_pos (by linarith) (sq_pos_of_pos hz)

/-- Equal spectra alone do not give the midpoint maximizer required by
the improved squeezing exponents of Theorem 1(b). -/
theorem sameSpectrumBobExponent_not_localMax :
    ¬ IsLocalMax sameSpectrumBobExponent (1 / 2) := by
  intro h
  exact sameSpectrumBobExponent_deriv_pos.ne' h.deriv_eq_zero

/-- Scaling the separation by any positive d preserves the failure of
the midpoint criterion. -/
theorem sameSpectrumBobExponent_scaled_deriv_pos {d : ℝ} (hd : 0 < d) :
    0 < deriv (fun s => d ^ 2 * sameSpectrumBobExponent s) (1 / 2) := by
  rw [deriv_const_mul_field]
  exact mul_pos (sq_pos_of_pos hd) sameSpectrumBobExponent_deriv_pos

end
end InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds
