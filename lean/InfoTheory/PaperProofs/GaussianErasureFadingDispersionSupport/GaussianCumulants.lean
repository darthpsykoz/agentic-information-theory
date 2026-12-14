import InfoTheory.Solutions.GaussianErasureChannelDispersionSupport.GaussianMoments
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic

/-! Exact Gaussian moments and the Gaussian erasure third-cumulant dichotomy. -/

open MeasureTheory ProbabilityTheory Polynomial
open scoped NNReal ENNReal Polynomial

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion

private noncomputable def repMomentPoly : ℕ → ℝ[X]
  | 0 => 1
  | k+1 => (repMomentPoly k).derivative + X * repMomentPoly k

private noncomputable def normalMGF (t : ℝ) : ℝ := Real.exp (t^2/2)

private theorem normalMGF_hasDerivAt (t : ℝ) : HasDerivAt normalMGF (t * normalMGF t) t := by
  unfold normalMGF
  convert (((hasDerivAt_id t).fun_pow 2).div_const 2).exp using 1
  · rfl
  · simp [id]
    ring

private theorem iteratedDeriv_normalMGF (n : ℕ) :
    iteratedDeriv n normalMGF = fun t => (repMomentPoly n).eval t * normalMGF t := by
  induction n with
  | zero => simp [repMomentPoly]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [(((repMomentPoly n).hasDerivAt t).fun_mul (normalMGF_hasDerivAt t)).deriv]
    simp only [repMomentPoly, eval_add, eval_mul, eval_X]
    ring

/-- Raw moments of the standard normal, expressed by its exact polynomial
recurrence. -/
theorem standardGaussian_moment_recurrence (n : ℕ) :
    (∫ z, z^n ∂gaussianReal 0 1) = (repMomentPoly n).eval 0 := by
  have h := iteratedDeriv_mgf_zero (X := fun z : ℝ => z) (μ := gaussianReal 0 1) (by simp) n
  rw [mgf_fun_id_gaussianReal] at h
  simpa [normalMGF, show (fun t : ℝ => Real.exp (t^2/2)) = normalMGF from rfl,
    iteratedDeriv_normalMGF, Pi.pow_apply] using h.symm

/-- All raw moments of the standard Gaussian needed for the one-use cumulant. -/
theorem standardGaussian_first_six :
    (∫ z, z ∂gaussianReal 0 1) = 0 ∧
    (∫ z, z^2 ∂gaussianReal 0 1) = 1 ∧
    (∫ z, z^3 ∂gaussianReal 0 1) = 0 ∧
    (∫ z, z^4 ∂gaussianReal 0 1) = 3 ∧
    (∫ z, z^5 ∂gaussianReal 0 1) = 0 ∧
    (∫ z, z^6 ∂gaussianReal 0 1) = 15 := by
  rw [← pow_one (fun z : ℝ => z)]
  simp only [Pi.pow_apply, standardGaussian_moment_recurrence]
  norm_num [repMomentPoly, Polynomial.derivative_add, Polynomial.derivative_mul]

private theorem standardGaussian_integrable_pow (n : ℕ) :
    Integrable (fun z : ℝ => z^n) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (n : ℝ≥0)).integrable_norm_pow'
  exact (integrable_norm_iff (by fun_prop)).mp (by simpa [norm_pow] using h)

private theorem standardGaussian_integrable_poly (p : ℝ[X]) :
    Integrable (fun z : ℝ => p.eval z) (gaussianReal 0 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial n r => simpa only [eval_monomial] using (standardGaussian_integrable_pow n).const_mul r

private noncomputable def normalPolyIntegral : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ z, p.eval z ∂gaussianReal 0 1
  map_add' p q := by
    simp only [eval_add]
    exact integral_add (standardGaussian_integrable_poly p) (standardGaussian_integrable_poly q)
  map_smul' r p := by simp [eval_smul, integral_const_mul]

private theorem normalPolyIntegral_one : normalPolyIntegral 1 = 1 := by
  simp [normalPolyIntegral]

private theorem normalPolyIntegral_pow (n : ℕ) :
    normalPolyIntegral (X^n) = ∫ z, z^n ∂gaussianReal 0 1 := by
  simp [normalPolyIntegral]

private noncomputable def centeredQuadratic (a b : ℝ) : ℝ[X] :=
  a • X + b • (X^2 - 1)

/-- Exact first three centered-quadratic moments for the actual standard
Gaussian. The linear and quadratic noise terms may have either sign. -/
theorem standardGaussian_centeredQuadratic_moments (a b : ℝ) :
    (∫ z, (a*z + b*(z^2-1)) ∂gaussianReal 0 1) = 0 ∧
    (∫ z, (a*z + b*(z^2-1))^2 ∂gaussianReal 0 1) = a^2 + 2*b^2 ∧
    (∫ z, (a*z + b*(z^2-1))^3 ∂gaussianReal 0 1) = 6*a^2*b + 8*b^3 := by
  have h1 : normalPolyIntegral X = 0 := by
    rw [← pow_one X, normalPolyIntegral_pow]
    simpa using standardGaussian_first_six.1
  obtain ⟨_, h2, h3, h4, h5, h6⟩ := standardGaussian_first_six
  have hpow (n : ℕ) :
      (∫ z, (a*z+b*(z^2-1))^n ∂gaussianReal 0 1) =
        normalPolyIntegral ((centeredQuadratic a b)^n) := by
    simp [normalPolyIntegral, centeredQuadratic]
  have hsq : centeredQuadratic a b ^ 2 =
      (b^2) • X^4 + (2*a*b) • X^3 + (a^2-2*b^2) • X^2 + (-2*a*b) • X + (b^2) • 1 := by
    simp only [centeredQuadratic, smul_eq_C_mul, map_mul, map_sub, map_pow, map_neg, map_ofNat]
    ring
  have hcu : centeredQuadratic a b ^ 3 =
      (b^3) • X^6 + (3*a*b^2) • X^5 + (3*a^2*b-3*b^3) • X^4 +
        (a^3-6*a*b^2) • X^3 + (3*b^3-3*a^2*b) • X^2 + (3*a*b^2) • X + (-b^3) • 1 := by
    simp only [centeredQuadratic, smul_eq_C_mul, map_mul, map_sub, map_pow, map_neg, map_ofNat]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simpa only [pow_one, centeredQuadratic, map_add, map_smul, map_sub, normalPolyIntegral_pow,
      normalPolyIntegral_one, h1, h2, sub_self, smul_zero, add_zero] using hpow 1
  · rw [hpow, hsq]
    simp only [map_add, map_smul, normalPolyIntegral_pow, normalPolyIntegral_one, h1, h2, h3, h4,
      smul_eq_mul]
    ring
  · rw [hpow, hcu]
    simp only [map_add, map_smul, normalPolyIntegral_pow, normalPolyIntegral_one, h1, h2, h3, h4,
      h5, h6, smul_eq_mul]
    ring

/-- Conditional reference variance in the scalar coherent Gaussian channel. -/
noncomputable def fadingVariance (P : ℝ≥0) (h : ℝ) : ℝ≥0 :=
  (1 + (P : ℝ)*h^2).toNNReal

/-- Actual likelihood ratio of the conditional output density to the
Gaussian-output reference density of the manuscript. -/
noncomputable def fadingLogDensity (P : ℝ≥0) (x h y : ℝ) : ℝ :=
  Real.log (gaussianPDFReal (h*x) 1 y / gaussianPDFReal 0 (fadingVariance P h) y)

noncomputable def fadingConditionalMean (P : ℝ≥0) (x h : ℝ) : ℝ :=
  let s := (fadingVariance P h : ℝ)
  Real.log s / 2 + h^2*(x^2-P)/(2*s)

noncomputable def fadingNoiseResidual (P : ℝ≥0) (x h z : ℝ) : ℝ :=
  let s := (fadingVariance P h : ℝ)
  h*x*z/s - P*h^2*(z^2-1)/(2*s)

/-- The likelihood decomposition holds for every gain and noise realization,
including the erasure gain. -/
theorem fadingLogDensity_noise_decomposition (P : ℝ≥0) (x h z : ℝ) :
    fadingLogDensity P x h (h*x+z) =
      fadingConditionalMean P x h + fadingNoiseResidual P x h z := by
  have hvar : (0 : ℝ) < (fadingVariance P h : ℝ) := by
    rw [fadingVariance, Real.coe_toNNReal _ (by positivity)]
    positivity
  have hlog (m u : ℝ) (a : ℝ≥0) (ha : 0 < (a : ℝ)) :
      Real.log (gaussianPDFReal m a u) =
        -(Real.log (2 * Real.pi) / 2) - Real.log a / 2 - (u-m)^2 / (2*a) := by
    rw [gaussianPDFReal_def, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt (by positivity), Real.log_mul (by positivity) ha.ne',
      Real.log_exp]
    ring
  rw [fadingLogDensity,
    Real.log_div (gaussianPDFReal_pos _ _ _ one_ne_zero).ne'
      (gaussianPDFReal_pos _ _ _ (by exact_mod_cast hvar.ne')).ne',
    hlog _ _ _ (by norm_num), hlog _ _ _ hvar]
  simp only [NNReal.coe_one, Real.log_one, div_one, zero_div, sub_zero, add_sub_cancel_left,
    fadingConditionalMean, fadingNoiseResidual]
  unfold fadingVariance
  rw [Real.coe_toNNReal _ (by positivity)]
  field_simp
  ring

/-- The independent activity and noise law of a single Gaussian erasure use. -/
noncomputable def gecStateNoise (p : unitInterval) : Measure (Bool × ℝ) :=
  (bernoulliMeasure true false p).prod (gaussianReal 0 1)

/-- Information density evaluated on the transmitted signal plus the actual
noise, with gain zero when erased and one when active. -/
noncomputable def gecNoiseLogDensity (P : ℝ≥0) (x : ℝ) (u : Bool × ℝ) : ℝ :=
  let h : ℝ := if u.1 then 1 else 0
  fadingLogDensity P x h (h*x+u.2)

private theorem measurable_eval_bool_poly (q : Bool → ℝ[X]) :
    Measurable (fun u : Bool × ℝ => (q u.1).eval u.2) := by
  have h : (fun u : Bool × ℝ => (q u.1).eval u.2) =
      fun u => if u.1 = true then (q true).eval u.2 else (q false).eval u.2 := by
    funext u
    cases hu : u.1 <;> simp [hu]
  rw [h]
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    ((q true).continuous.measurable.comp measurable_snd)
    ((q false).continuous.measurable.comp measurable_snd)


private theorem integral_bernoulli_gauss_poly (p : unitInterval) (q : Bool → ℝ[X]) :
    (∫ u, (q u.1).eval u.2 ∂gecStateNoise p) =
      (p : ℝ) * normalPolyIntegral (q true) + (1-p : ℝ) * normalPolyIntegral (q false) := by
  have hm := measurable_eval_bool_poly q
  have hi : Integrable (fun u : Bool × ℝ => (q u.1).eval u.2) (gecStateNoise p) :=
    (integrable_prod_iff (μ := bernoulliMeasure true false p)
      (ν := gaussianReal 0 1) hm.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun b => standardGaussian_integrable_poly (q b),
        integrable_bernoulliMeasure _ _ _ _⟩
  rw [gecStateNoise, integral_prod _ hi, integral_bernoulliMeasure]
  rfl

private theorem normalPolyIntegral_C (c : ℝ) : normalPolyIntegral (C c) = c := by
  simp [normalPolyIntegral]

private theorem normalPolyIntegral_quadraticCube (a b m : ℝ) :
    normalPolyIntegral ((C m + centeredQuadratic a b)^3) =
      m^3 + 3*m*(a^2+2*b^2) + (6*a^2*b+8*b^3) := by
  let B := centeredQuadratic a b
  obtain ⟨h1, h2, h3⟩ := standardGaussian_centeredQuadratic_moments a b
  have hB (n : ℕ) :
      normalPolyIntegral (B^n) = ∫ z, (a*z+b*(z^2-1))^n ∂gaussianReal 0 1 := by
    simp [B, centeredQuadratic, normalPolyIntegral]
  have hB₁ : normalPolyIntegral B = 0 := by
    simpa only [pow_one] using (hB 1).trans (by simpa only [pow_one] using h1)
  have hB₂ := (hB 2).trans h2
  have hB₃ := (hB 3).trans h3
  change normalPolyIntegral ((C m+B)^3) = _
  rw [show (C m+B)^3 = C (m^3) + (3*m^2) • B + (3*m) • B^2+B^3 by
    simp only [smul_eq_C_mul, map_mul, map_pow, map_ofNat]
    ring]
  simp only [map_add, map_smul, normalPolyIntegral_C, hB₁, hB₂, hB₃, smul_eq_mul,
    mul_zero, add_zero]

private noncomputable def gecNoisePolynomial (P : ℝ≥0) (x : ℝ) (active : Bool) : ℝ[X] :=
  let m := fadingConditionalMean P x 1
  let s := (fadingVariance P 1 : ℝ)
  let a := x/s
  let b := -(P : ℝ)/(2*s)
  let B := centeredQuadratic a b
  if active then C m + B else 0

private theorem gecNoiseLogDensity_eq_polynomial (P : ℝ≥0) (x : ℝ) :
    gecNoiseLogDensity P x = fun u => (gecNoisePolynomial P x u.1).eval u.2 := by
  let m := fadingConditionalMean P x 1
  let s := (fadingVariance P 1 : ℝ)
  let a := x/s
  let b := -(P : ℝ)/(2*s)
  let B := centeredQuadratic a b
  let L := gecNoiseLogDensity P x
  have hon (z : ℝ) : L (true,z) = m + B.eval z := by
    change fadingLogDensity P x 1 (1*x+z) = _
    rw [fadingLogDensity_noise_decomposition]
    simp only [m, B, centeredQuadratic, eval_add, eval_smul, eval_sub, eval_pow, eval_X, eval_one]
    unfold fadingNoiseResidual a b s
    simp only [one_mul, one_pow, mul_one, smul_eq_mul]
    ring
  have hoff (z : ℝ) : L (false,z) = 0 := by
    change fadingLogDensity P x 0 (0*x+z) = _
    simp [fadingLogDensity, fadingVariance]
  let q (active : Bool) : ℝ[X] := if active then C m+B else 0
  have hL : L = fun u => (q u.1).eval u.2 := by
    funext u
    rcases u with ⟨u, z⟩
    cases u
    · simp [q, hoff]
    · simp [q, hon]
  exact hL

/-- Exact third central moment of the actual Gaussian-erasure likelihood.
The standard normal residual moments are evaluated explicitly. -/
theorem gec_actual_thirdCentralMoment (P : ℝ≥0) (p : unitInterval) (x : ℝ) :
    let m := fadingConditionalMean P x 1
    let s := (fadingVariance P 1 : ℝ)
    let a := x/s
    let b := -(P : ℝ)/(2*s)
    let μ := gecStateNoise p
    let L := gecNoiseLogDensity P x
    (∫ u, L u ∂μ) = (p : ℝ)*m ∧
    (∫ u, (L u - (∫ v, L v ∂μ))^3 ∂μ) =
      (p : ℝ)*(1-p)*(1-2*p)*m^3 + 3*(p : ℝ)*(1-p)*m*(a^2+2*b^2) +
        (p : ℝ)*(6*a^2*b+8*b^3) := by
  dsimp only
  let m := fadingConditionalMean P x 1
  let s := (fadingVariance P 1 : ℝ)
  let a := x/s
  let b := -(P : ℝ)/(2*s)
  let B := centeredQuadratic a b
  let L := gecNoiseLogDensity P x
  let μ := gecStateNoise p
  let q (active : Bool) : ℝ[X] := if active then C m+B else 0
  have hL : L = fun u => (q u.1).eval u.2 := gecNoiseLogDensity_eq_polynomial P x
  have hm : (∫ u, L u ∂μ) = (p : ℝ)*m := by
    rw [hL, integral_bernoulli_gauss_poly]
    have h1 := (standardGaussian_centeredQuadratic_moments a b).1
    have hB : normalPolyIntegral B = 0 := by
      simpa [B, centeredQuadratic, normalPolyIntegral] using h1
    simp [q, normalPolyIntegral_C, hB]
  refine ⟨hm, ?_⟩
  rw [hm]
  have hc : (fun u => (L u - (p : ℝ)*m)^3) =
      fun u => ((q u.1 - C ((p : ℝ)*m))^3).eval u.2 := by
    simp only [hL, eval_pow, eval_sub, eval_C]
  rw [hc, integral_bernoulli_gauss_poly p (fun active => (q active - C ((p : ℝ)*m))^3)]
  simp only [q, Bool.true_eq, Bool.false_eq_true, if_true, if_false, zero_sub]
  rw [show C m + B - C ((p : ℝ)*m) = C ((1-(p : ℝ))*m)+B by
    simp only [map_mul, map_sub, map_one]
    ring]
  rw [normalPolyIntegral_quadraticCube, ← map_neg, ← map_pow, normalPolyIntegral_C]
  ring

private theorem fadingVariance_one (P : ℝ≥0) : (fadingVariance P 1 : ℝ) = 1 + P := by
  rw [fadingVariance, Real.coe_toNNReal _ (by positivity)]
  simp

/-- The third cumulant as an even polynomial in the channel input. -/
noncomputable def gecCumulantPolynomial (P : ℝ≥0) (p : ℝ) : ℝ[X] :=
  let s : ℝ := 1+P
  let m₀ := Real.log s / 2 - P/(2*s)
  let m₁ := (2*s)⁻¹
  let j := (s^2)⁻¹
  let b := -(P : ℝ)/(2*s)
  let U := p*(1-p)*(1-2*p)
  let V := 3*p*(1-p)
  C (U*m₀^3+V*m₀*(2*b^2)+p*(8*b^3)) +
    monomial 2 (3*U*m₀^2*m₁+V*(m₀*j+2*b^2*m₁)+6*p*j*b) +
    monomial 4 (3*U*m₀*m₁^2+V*m₁*j) + monomial 6 (U*m₁^3)

theorem gec_actual_cumulant_eq_polynomial (P : ℝ≥0) (p : unitInterval) (x : ℝ) :
    (∫ u, (gecNoiseLogDensity P x u - (∫ v, gecNoiseLogDensity P x v ∂gecStateNoise p))^3
          ∂gecStateNoise p) = (gecCumulantPolynomial P p).eval x := by
  rw [(gec_actual_thirdCentralMoment P p x).2]
  dsimp only [gecCumulantPolynomial, fadingConditionalMean]
  rw [fadingVariance_one]
  simp only [one_pow, one_mul, eval_add, eval_C, eval_monomial]
  have hP : (0 : ℝ) ≤ P := P.property
  field_simp
  ring

theorem gecCumulantPolynomial_even (P : ℝ≥0) (p x : ℝ) :
    (gecCumulantPolynomial P p).eval (-x) = (gecCumulantPolynomial P p).eval x := by
  simp only [gecCumulantPolynomial, eval_add, eval_C, eval_monomial]
  ring

theorem gecCumulantPolynomial_coeff_six (P : ℝ≥0) (p : ℝ) :
    (gecCumulantPolynomial P p).coeff 6 = p*(1-p)*(1-2*p)/(8*(1+(P : ℝ))^3) := by
  simp only [gecCumulantPolynomial, coeff_add, coeff_C, coeff_monomial_apply]
  norm_num
  have hP : (0 : ℝ) ≤ P := P.property
  field_simp
  ring

theorem gecCumulantPolynomial_coeff_four_fair (P : ℝ≥0) :
    (gecCumulantPolynomial P (1/2)).coeff 4 = 3/(8*(1+(P : ℝ))^3) := by
  simp only [gecCumulantPolynomial, coeff_add, coeff_C, coeff_monomial_apply]
  norm_num
  have hP : (0 : ℝ) ≤ P := P.property
  field_simp
  ring

/-- The active-probability cancellation occurs exactly at one half, where the
polynomial has degree four. For every other interior probability it has degree six. -/
theorem gecCumulantPolynomial_degree (P : ℝ≥0) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ((gecCumulantPolynomial P p).coeff 6 = 0 ↔ p = 1/2) ∧
      (gecCumulantPolynomial P p).natDegree = if p = 1/2 then 4 else 6 := by
  have hP : (0 : ℝ) ≤ P := P.property
  have h₆ : (gecCumulantPolynomial P p).coeff 6 = 0 ↔ p = 1/2 := by
    rw [gecCumulantPolynomial_coeff_six, div_eq_zero_iff]
    simp only [show (8*(1+(P : ℝ))^3 : ℝ) ≠ 0 by positivity, or_false, mul_eq_zero,
      hp₀.ne', sub_ne_zero.mpr hp₁.ne', false_or]
    constructor <;> intro h <;> linarith
  refine ⟨h₆, ?_⟩
  by_cases h : p = 1/2
  · rw [if_pos h, h]
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_) ?_
    · intro k hk
      simp only [gecCumulantPolynomial, coeff_add, coeff_C, coeff_monomial_apply]
      norm_num [show k ≠ 0 by omega, show 2 ≠ k by omega, show 4 ≠ k by omega]
    · rw [gecCumulantPolynomial_coeff_four_fair]
      positivity
  · rw [if_neg h]
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_)
      (fun hz => h (h₆.mp hz))
    intro k hk
    simp only [gecCumulantPolynomial, coeff_add, coeff_C, coeff_monomial_apply,
      show k ≠ 0 by omega, show 2 ≠ k by omega, show 4 ≠ k by omega, show 6 ≠ k by omega,
      ite_false, add_zero]

/-- Dispersion integrand for the general activity probability, evaluated at a
deterministic transmitted scalar. -/
noncomputable def gecSingleUseVariance (P : ℝ≥0) (p x : ℝ) : ℝ :=
  let s : ℝ := 1+P
  p*(1-p)*(fadingConditionalMean P x 1)^2 + p*(x^2/s^2+P^2/(2*s^2))

theorem gec_actual_variance (P : ℝ≥0) (p : unitInterval) (x : ℝ) :
    variance (gecNoiseLogDensity P x) (gecStateNoise p) = gecSingleUseVariance P p x := by
  let μ := gecStateNoise p
  let L := gecNoiseLogDensity P x
  let m := fadingConditionalMean P x 1
  let s := (fadingVariance P 1 : ℝ)
  let a := x/s
  let b := -(P : ℝ)/(2*s)
  let B := centeredQuadratic a b
  let q := gecNoisePolynomial P x
  have hL : L = fun u => (q u.1).eval u.2 := gecNoiseLogDensity_eq_polynomial P x
  have hmeas : Measurable L := hL ▸ measurable_eval_bool_poly q
  change variance L μ = _
  rw [variance_eq_integral hmeas.aemeasurable, (gec_actual_thirdCentralMoment P p x).1]
  have hc : (fun u => (L u - (p : ℝ)*m)^2) =
      fun u => ((q u.1 - C ((p : ℝ)*m))^2).eval u.2 := by
    simp only [hL, eval_pow, eval_sub, eval_C]
  rw [hc, integral_bernoulli_gauss_poly p (fun active => (q active - C ((p : ℝ)*m))^2)]
  have hqT : q true = C m+B := rfl
  have hqF : q false = 0 := rfl
  rw [hqT, hqF, zero_sub]
  have hB (n : ℕ) :
      normalPolyIntegral (B^n) = ∫ z, (a*z+b*(z^2-1))^n ∂gaussianReal 0 1 := by
    simp [B, centeredQuadratic, normalPolyIntegral]
  obtain ⟨h1, h2, _⟩ := standardGaussian_centeredQuadratic_moments a b
  have hB₁ : normalPolyIntegral B = 0 := by simpa using (hB 1).trans (by simpa using h1)
  have hB₂ := (hB 2).trans h2
  let d : ℝ := (1-p)*m
  have hactive : C m+B-C ((p : ℝ)*m) = C d+B := by simp only [d, map_sub, map_mul, map_one]; ring
  rw [hactive, show (C d+B)^2 = C (d^2)+(2*d) • B+B^2 by
    simp only [smul_eq_C_mul, map_mul, map_pow, map_ofNat]
    ring]
  rw [← map_neg, ← map_pow]
  simp only [map_add, map_smul, normalPolyIntegral_C, hB₁, hB₂, smul_eq_mul, mul_zero, add_zero]
  unfold gecSingleUseVariance a b d s m
  rw [fadingVariance_one]
  have hP : (0 : ℝ) ≤ P := P.property
  field_simp
  ring

/-- Exact Gaussian-input average and shell value of the single-use variance,
including the strict gap at all positive powers and interior activity
probabilities. -/
theorem gec_variance_average_and_gap (P : ℝ≥0) (p : unitInterval)
    (hP : 0 < P) (hp₀ : (0 : ℝ) < p) (hp₁ : (p : ℝ) < 1) :
    let s : ℝ := 1+P
    let v := gecSingleUseVariance P p
    let A := ∫ x, v x ∂gaussianReal 0 P
    A = (p : ℝ)*(1-p)/4*(Real.log s)^2 + p*P/s - (p : ℝ)^2*P^2/(2*s^2) ∧
    v (Real.sqrt P) = (p : ℝ)*(1-p)/4*(Real.log s)^2 + p*P*(P+2)/(2*s^2) ∧
    A = v (Real.sqrt P) + (p : ℝ)*(1-p)*P^2/(2*s^2) ∧ v (Real.sqrt P) < A := by
  dsimp only
  let s : ℝ := 1+P
  let c := Real.log s / 2
  let k := (2*s)⁻¹
  let m := c - k*P
  let a := (p : ℝ)*(1-p)
  let b := (p : ℝ)/(s^2)
  let d := (p : ℝ)*P^2/(2*s^2)
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hs : 0 < s := by dsimp [s]; positivity
  have hmean (x : ℝ) : fadingConditionalMean P x 1 = m+k*x^2 := by
    simp only [fadingConditionalMean, fadingVariance_one, one_pow, one_mul]
    dsimp only [s, m, c, k]
    ring
  have hvar (x : ℝ) : gecSingleUseVariance P p x =
      (a*m^2+d) + (2*a*m*k+b)*x^2 + (a*k^2)*x^4 := by
    rw [gecSingleUseVariance, hmean]
    dsimp only [s, a, b, d]
    ring
  have hI₂ : Integrable (fun x : ℝ => x^2) (gaussianReal 0 P) :=
    integrable_pow_of_mem_interior_integrableExpSet (by simp) 2
  have hI₄ : Integrable (fun x : ℝ => x^4) (gaussianReal 0 P) :=
    integrable_pow_of_mem_interior_integrableExpSet (by simp) 4
  have hA : (∫ x, gecSingleUseVariance P p x ∂gaussianReal 0 P) =
      (a*m^2+d)+(2*a*m*k+b)*P+(a*k^2)*(3*P^2) := by
    simp_rw [hvar]
    calc
      _ = (∫ x, (a*m^2+d)+(2*a*m*k+b)*x^2 ∂gaussianReal 0 P) +
          ∫ x, (a*k^2)*x^4 ∂gaussianReal 0 P :=
        integral_add ((integrable_const _).add (hI₂.const_mul _)) (hI₄.const_mul _)
      _ = (∫ _ : ℝ, (a*m^2+d) ∂gaussianReal 0 P) +
          (∫ x, (2*a*m*k+b)*x^2 ∂gaussianReal 0 P) +
          ∫ x, (a*k^2)*x^4 ∂gaussianReal 0 P := by
        rw [show (∫ x, (a*m^2+d)+(2*a*m*k+b)*x^2 ∂gaussianReal 0 P) =
            (∫ _ : ℝ, (a*m^2+d) ∂gaussianReal 0 P) +
            ∫ x, (2*a*m*k+b)*x^2 ∂gaussianReal 0 P from
          integral_add (integrable_const _) (hI₂.const_mul _)]
      _ = _ := by
        simp [integral_const_mul,
          InfoTheory.Solutions.GaussianErasureChannelDispersion.centeredGaussian_secondMoment,
          InfoTheory.Solutions.GaussianErasureChannelDispersion.centeredGaussian_fourthMoment]
  have hshell : gecSingleUseVariance P p (Real.sqrt P) = a*c^2+b*P+d := by
    rw [gecSingleUseVariance, hmean, Real.sq_sqrt hP'.le]
    dsimp only [a, c, b, d, m, k, s]
    ring
  rw [hA, hshell]
  have hgap : 0 < (p : ℝ)*(1-p)*P^2/(2*s^2) :=
    div_pos (mul_pos (mul_pos hp₀ (sub_pos.mpr hp₁)) (sq_pos_of_pos hP')) (by positivity)
  have hgapEq : (a*m^2+d)+(2*a*m*k+b)*P+(a*k^2)*(3*P^2) =
      a*c^2+b*P+d+(p : ℝ)*(1-p)*P^2/(2*s^2) := by
    dsimp only [a, b, c, d, m, k, s]
    field_simp
    ring
  refine ⟨?_, ?_, hgapEq, hgapEq ▸ lt_add_of_pos_right _ hgap⟩
  · rw [hgapEq]
    dsimp only [a, b, c, d, s]
    field_simp
    ring
  · dsimp only [a, b, c, d, s]
    field_simp
    ring

/-- Conditional mean and variance of the actual coherent likelihood at an
arbitrary scalar gain. These are the conditional terms used in Proposition 1. -/
theorem fading_conditional_gaussian_moments (P : ℝ≥0) (x h : ℝ) :
    let s := (fadingVariance P h : ℝ)
    let L := fun z => fadingLogDensity P x h (h*x+z)
    (∫ z, L z ∂gaussianReal 0 1) = fadingConditionalMean P x h ∧
      variance L (gaussianReal 0 1) =
        h^2*x^2/s^2 + 2*(P*h^2/(2*s))^2 := by
  dsimp only
  let s := (fadingVariance P h : ℝ)
  let m := fadingConditionalMean P x h
  let a := h*x/s
  let b := -(P : ℝ)*h^2/(2*s)
  let B := centeredQuadratic a b
  let L := fun z => fadingLogDensity P x h (h*x+z)
  have heq (z : ℝ) : L z = m + (a*z+b*(z^2-1)) := by
    rw [show L z = fadingLogDensity P x h (h*x+z) from rfl, fadingLogDensity_noise_decomposition]
    unfold fadingNoiseResidual a b s
    ring
  have hP : (fun z => L z) = fun z => (C m+B).eval z := by
    funext z
    simp only [heq, B, centeredQuadratic, eval_add, eval_C, eval_smul, eval_sub, eval_pow, eval_X,
      eval_one, smul_eq_mul]
  obtain ⟨h1, h2, _⟩ := standardGaussian_centeredQuadratic_moments a b
  have hmean : ∫ z, L z ∂gaussianReal 0 1 = m := by
    rw [show L = fun z => (C m+B).eval z from hP]
    change normalPolyIntegral (C m+B) = m
    rw [map_add, normalPolyIntegral_C]
    have hB : normalPolyIntegral B = 0 := by
      simpa [B, centeredQuadratic, normalPolyIntegral] using h1
    simp [hB]
  refine ⟨hmean, ?_⟩
  have hmeas : Measurable L := by
    rw [show L = fun z => (C m+B).eval z from hP]
    exact (C m+B).continuous.measurable
  rw [variance_eq_integral hmeas.aemeasurable, hmean]
  have hcenter : (fun z => (L z-m)^2) = fun z => (a*z+b*(z^2-1))^2 := by
    funext z
    rw [heq]
    ring
  rw [hcenter, h2]
  unfold a b s
  ring

open Lean in
run_cmd do
  for result in #[``standardGaussian_moment_recurrence, ``standardGaussian_first_six,
      ``standardGaussian_centeredQuadratic_moments, ``fadingLogDensity_noise_decomposition,
      ``gec_actual_thirdCentralMoment, ``gecCumulantPolynomial, ``gec_actual_cumulant_eq_polynomial,
      ``gecCumulantPolynomial_even, ``gecCumulantPolynomial_coeff_six,
      ``gecCumulantPolynomial_coeff_four_fair, ``gecCumulantPolynomial_degree,
      ``gecSingleUseVariance, ``gec_actual_variance, ``gec_variance_average_and_gap,
      ``fading_conditional_gaussian_moments] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion
