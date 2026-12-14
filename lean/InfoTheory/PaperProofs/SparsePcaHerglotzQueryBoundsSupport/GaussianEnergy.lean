import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Gaussian row-energy tails at the exact thresholds of the signed scan. -/

open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

/-- The law of n independent standard normal coordinates. -/
def gaussianRows (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

instance (n : ℕ) : IsProbabilityMeasure (gaussianRows n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => gaussianReal 0 1)))

/-- The chi-square statistic used by the scan along a fixed spike. -/
def rowEnergy {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, (x i)^2

private theorem gaussian_square_density (t x : ℝ) :
    gaussianPDFReal 0 1 x * exp (t*x^2) = (sqrt (2*π))⁻¹ * exp (-(1/2-t)*x^2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

theorem integrable_gaussian_square_exp {t : ℝ} (ht : t < 1/2) :
    Integrable (fun x : ℝ => exp (t*x^2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF _ _).aemeasurable
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp_rw [toReal_gaussianPDF, smul_eq_mul, gaussian_square_density]
  exact (integrable_exp_neg_mul_sq (sub_pos.mpr ht)).const_mul _

/-- The exact scalar moment-generating function, derived from the Gaussian
density and the Gaussian integral. -/
theorem gaussian_square_exp {t : ℝ} (ht : t < 1/2) :
    (∫ x, exp (t*x^2) ∂gaussianReal 0 1) = exp (-(log (1-2*t))/2) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, gaussian_square_density]
  rw [integral_const_mul, integral_gaussian]
  have h : 0 < 1-2*t := by linarith
  have hπ : 0 < 2*π := by positivity [Real.pi_pos]
  have he : π/(1/2-t) = (2*π)/(1-2*t) := by
    field_simp [h.ne', (sub_pos.mpr ht).ne']
    <;> ring
  rw [he, sqrt_div hπ.le]
  have hcancel : (sqrt (2*π))⁻¹ * (sqrt (2*π)/sqrt (1-2*t)) = (sqrt (1-2*t))⁻¹ := by
    field_simp [(sqrt_pos.2 hπ).ne', (sqrt_pos.2 h).ne']
  rw [hcancel, neg_div, ← log_sqrt h.le, exp_neg, exp_log (sqrt_pos.2 h)]

theorem gaussianRows_energy_integrable {n : ℕ} {t : ℝ} (ht : t < 1/2) :
    Integrable (fun x : Fin n → ℝ => exp (t*rowEnergy x)) (gaussianRows n) := by
  unfold rowEnergy gaussianRows
  simp_rw [mul_sum, exp_sum]
  exact Integrable.fintype_prod (ι := Fin n) (f := fun _ (x : ℝ) => exp (t*x^2))
    (μ := fun _ => gaussianReal 0 1) (fun _ => integrable_gaussian_square_exp ht)

theorem gaussianRows_energy_mgf {n : ℕ} {t : ℝ} (ht : t < 1/2) :
    mgf (@rowEnergy n) (gaussianRows n) t = exp (-(n : ℝ)/2 * log (1-2*t)) := by
  unfold mgf rowEnergy gaussianRows
  simp_rw [mul_sum, exp_sum]
  rw [integral_fintype_prod_eq_pow (ι := Fin n) (μ := gaussianReal 0 1) (fun x : ℝ => exp (t*x^2)),
    gaussian_square_exp ht, Fintype.card_fin, ← exp_nat_mul]
  congr 1
  ring

private theorem log_upper_comparison {δ : ℝ} (hδ : 0 ≤ δ) :
    δ^2/(2*(1+δ)) ≤ δ-log (1+δ) := by
  let f := fun x : ℝ => x - log (1+x) - x^2/(2*(1+x))
  have hd (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt f (x^2/(2*(1+x)^2)) x := by
    have hp : 0 < 1+x := by linarith
    have h₁ := (hasDerivAt_id x).const_add 1
    have hlog := h₁.log hp.ne'
    have hdiv := ((hasDerivAt_id x).pow 2).div (h₁.const_mul 2)
      (show 2*(1+x) ≠ 0 from mul_ne_zero two_ne_zero hp.ne')
    have h := ((hasDerivAt_id x).sub hlog).sub hdiv
    convert h using 1
    · rfl
    · dsimp [id]
      field_simp [hp.ne']
      <;> ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      positivity
  have hh := hm (show (0 : ℝ) ∈ Set.Ici 0 by norm_num) hδ hδ
  simpa [f, sub_nonneg] using hh

private theorem log_lower_comparison {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hδ₁ : δ < 1) :
    δ^2/2 ≤ -δ-log (1-δ) := by
  let f := fun x : ℝ => -x - log (1-x) - x^2/2
  have hd (x : ℝ) (hx : x < 1) :
      HasDerivAt f (x^2/(1-x)) x := by
    have hp : 0 < 1-x := sub_pos.mpr hx
    have h₁ := (hasDerivAt_id x).const_sub 1
    have hlog := h₁.log hp.ne'
    have hdiv := ((hasDerivAt_id x).pow 2).div_const 2
    have h := ((hasDerivAt_id x).neg.sub hlog).sub hdiv
    convert h using 1
    · rfl
    · dsimp [id]
      field_simp [hp.ne']
      <;> ring
  have hm : MonotoneOn f (Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · exact fun x hx => (hd x hx.2).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx).2).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := (show x ∈ Set.Ico (0 : ℝ) 1 from interior_subset hx).2
      rw [(hd x hx').deriv]
      exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr hx'.le)
  have hh := hm (show (0 : ℝ) ∈ Set.Ico 0 1 by norm_num) ⟨hδ.1, hδ₁⟩ hδ.1
  simpa [f, sub_nonneg] using hh

theorem gaussianRows_energy_upper (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (gaussianRows n).real {x | (n : ℝ)*(1+δ) ≤ rowEnergy x} ≤
      exp (-(n : ℝ)*δ^2/(4*(1+δ))) := by
  let t := δ/(2*(1+δ))
  have hp : 0 < 1+δ := by linarith
  have ht : 0 < t := div_pos hδ (by positivity)
  have ht₁ : t < 1/2 := (div_lt_iff₀ (by positivity)).2 (by linarith)
  have hb := measure_ge_le_exp_mul_mgf (μ := gaussianRows n) (X := @rowEnergy n)
    ((n : ℝ)*(1+δ)) ht.le (gaussianRows_energy_integrable ht₁)
  rw [gaussianRows_energy_mgf ht₁, ← exp_add] at hb
  refine hb.trans (exp_le_exp.mpr ?_)
  have he : 1-2*t = (1+δ)⁻¹ := by dsimp [t]; field_simp [hp.ne']; ring
  rw [he, log_inv]
  have htδ : t*((n : ℝ)*(1+δ)) = n*δ/2 := by dsimp [t]; field_simp [hp.ne']
  rw [neg_mul, htδ]
  have hc := mul_le_mul_of_nonneg_left (log_upper_comparison hδ.le)
    (by positivity : 0 ≤ (n : ℝ)/2)
  have hratio : -(n : ℝ)/2 * (δ^2/(2*(1+δ))) = -n*δ^2/(4*(1+δ)) := by
    field_simp [hp.ne']
    <;> ring
  rw [← hratio]
  nlinarith only [hc]

theorem gaussianRows_energy_lower (n : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianRows n).real {x | rowEnergy x ≤ (n : ℝ)*(1-δ)} ≤ exp (-(n : ℝ)*δ^2/4) := by
  let t := -δ/(2*(1-δ))
  have hp : 0 < 1-δ := sub_pos.mpr hδ.2
  have ht : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.1.le) (by positivity)
  have ht₁ : t < 1/2 := ht.trans_lt (by norm_num)
  have hb := measure_le_le_exp_mul_mgf (μ := gaussianRows n) (X := @rowEnergy n)
    ((n : ℝ)*(1-δ)) ht (gaussianRows_energy_integrable ht₁)
  rw [gaussianRows_energy_mgf ht₁, ← exp_add] at hb
  refine hb.trans (exp_le_exp.mpr ?_)
  have he : 1-2*t = (1-δ)⁻¹ := by dsimp [t]; field_simp [hp.ne']; ring
  rw [he, log_inv]
  have htδ : t*((n : ℝ)*(1-δ)) = -(n*δ/2) := by dsimp [t]; field_simp [hp.ne']
  rw [neg_mul, htδ, neg_neg]
  have hc := mul_le_mul_of_nonneg_left (log_lower_comparison ⟨hδ.1.le,hδ.2.le⟩ hδ.2)
    (by positivity : 0 ≤ (n : ℝ)/2)
  linarith only [hc]

/-- The exact upper-tail exponent for the null scan in Proposition 1. -/
theorem scan_null_energy_tail (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (gaussianRows n).real {x | (n : ℝ)*(1+lam/2) ≤ rowEnergy x} ≤
      exp (-(n : ℝ)*lam^2/(16+8*lam)) := by
  refine (gaussianRows_energy_upper n (δ := lam/2) (by positivity)).trans_eq ?_
  congr 1
  have h : 0 < 16 + 8*lam := by positivity
  have h' : 0 < 4 * (1 + lam / 2) := by positivity
  field_simp
  <;> ring

/-- The exact planted-direction lower-tail exponent for Proposition 1,
after scaling the row energy by its variance 1+lam. -/
theorem scan_planted_energy_tail (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (gaussianRows n).real {x | (1+lam)*rowEnergy x ≤ (n : ℝ)*(1+lam/2)} ≤
      exp (-(n : ℝ)*lam^2/(16*(1+lam)^2)) := by
  let δ := lam/(2*(1+lam))
  have hpos : 0 < 1+lam := by positivity
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [δ]; positivity,
    (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  have he : {x : Fin n → ℝ | (1+lam)*rowEnergy x ≤ (n : ℝ)*(1+lam/2)} =
      {x | rowEnergy x ≤ (n : ℝ)*(1-δ)} := by
    ext x
    change (1+lam)*rowEnergy x ≤ (n : ℝ)*(1+lam/2) ↔ rowEnergy x ≤ (n : ℝ)*(1-δ)
    rw [← le_div_iff₀' hpos]
    have hh : (n : ℝ)*(1+lam/2)/(1+lam) = n*(1-δ) := by dsimp [δ]; field_simp; ring
    rw [hh]
  rw [he]
  refine (gaussianRows_energy_lower n hδ).trans_eq ?_
  congr 1
  dsimp [δ]
  field_simp
  <;> ring

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
