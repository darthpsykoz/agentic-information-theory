import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.ReverseLaplace
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Series representation and exponential bounds for the Rician density. -/
noncomputable section
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders
open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal

/-- I₀(2√x), for nonnegative x, in the series convention of Theorem 4. -/
def besselSeries (x : ℝ) := ∑' n : ℕ, x^n / (n.factorial:ℝ)^2

theorem bessel_majorant {x y : ℝ} (hx : |x| ≤ y) (n : ℕ) :
    ‖x^n / (n.factorial:ℝ)^2‖ ≤ y^n / n.factorial := by
  have hn : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [Real.norm_eq_abs,abs_div,abs_pow,abs_of_nonneg (sq_nonneg (n.factorial:ℝ))]
  exact div_le_div₀ (pow_nonneg ((abs_nonneg _).trans hx) _) (pow_le_pow_left₀ (abs_nonneg x) hx _)
    (by linarith) (by nlinarith [sq_nonneg ((n.factorial:ℝ) - 1)])

theorem bessel_summable (x : ℝ) : Summable fun n : ℕ => x^n / (n.factorial:ℝ)^2 :=
  .of_norm_bounded (Real.summable_pow_div_factorial |x|) (bessel_majorant le_rfl)

theorem bessel_continuous : Continuous besselSeries := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let b := |x|+1
  have hx : x ∈ Ioo (-b) b := abs_lt.mp (lt_add_one _)
  have hc : ContinuousOn besselSeries (Ioo (-b) b) :=
    continuousOn_tsum (f := fun (n : ℕ) (t : ℝ) => t^n / (n.factorial:ℝ)^2)
      (fun _ => by fun_prop) (Real.summable_pow_div_factorial b)
      (fun n _ ht => bessel_majorant (abs_lt.mpr ht).le n)
  exact hc.continuousAt (isOpen_Ioo.mem_nhds hx)

theorem bessel_one_le {x : ℝ} (hx : 0 ≤ x) : 1 ≤ besselSeries x := by
  simpa [besselSeries] using
    (bessel_summable x).le_tsum 0 (fun _ _ => by positivity)

theorem bessel_exp_bound {a x δ : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hd : 0 < δ) :
    besselSeries (a*x) ≤ Real.exp (a/δ + δ*x) := by
  rw [Real.exp_add,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div,← tsum_mul_left]
  refine (bessel_summable _).tsum_le_tsum ?_
    ((Real.summable_pow_div_factorial (δ*x)).mul_left _)
  intro n
  calc
    _ = ((a/δ)^n / n.factorial) * ((δ*x)^n / n.factorial) := by
      rw [div_mul_div_comm,← mul_pow,show a/δ*(δ*x) = a*x by field_simp,sq]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div] using
        Real.pow_div_factorial_le_exp _ (div_nonneg ha hd.le) n) (by positivity)

def ricianDensity (K r x : ℝ) :=
  r * Real.exp (-K - r*x) * besselSeries (K*r*x)

def ricianPDF (K r x : ℝ) : ℝ≥0∞ :=
  if 0 ≤ x then ENNReal.ofReal (ricianDensity K r x) else 0

def ricianMeasure (K r : ℝ) : Measure ℝ := volume.withDensity (ricianPDF K r)

theorem continuous_ricianDensity (K r : ℝ) : Continuous (ricianDensity K r) :=
  (continuous_const.mul (by fun_prop : Continuous fun x => Real.exp (-K-r*x))).mul
    (bessel_continuous.comp (continuous_const.mul continuous_id))

theorem measurable_ricianPDF (K r : ℝ) : Measurable (ricianPDF K r) :=
  Measurable.ite measurableSet_Ici (continuous_ricianDensity K r).measurable.ennreal_ofReal
    measurable_const

theorem finite_ricianPDF (K r : ℝ) : ∀ᵐ x : ℝ ∂volume, ricianPDF K r x < ∞ := by
  apply Eventually.of_forall
  intro x
  unfold ricianPDF
  split <;> simp

theorem ricianDensity_lower {K r x : ℝ} (hk : 0 ≤ K) (hr : 0 < r) (hx : 0 ≤ x) :
    r * Real.exp (-K-r*x) ≤ ricianDensity K r x :=
  le_mul_of_one_le_right (by positivity) (bessel_one_le (by positivity))

theorem ricianPDF_real {K r x : ℝ} (hk : 0 ≤ K) (hr : 0 < r) (hx : 0 ≤ x) :
    (ricianPDF K r x).toReal = ricianDensity K r x := by
  rw [ricianPDF,ite_eq_left hx,ENNReal.toReal_ofReal
    (le_trans (by positivity) (ricianDensity_lower hk hr hx))]

theorem ricianDensity_upper {K r x δ : ℝ} (hk : 0 ≤ K) (hr : 0 < r) (hx : 0 ≤ x)
    (hd : 0 < δ) :
    ricianDensity K r x ≤ r * Real.exp (-K + K*r/δ - (r-δ)*x) := by
  apply (mul_le_mul_of_nonneg_left (bessel_exp_bound (mul_nonneg hk hr.le) hx hd)
    (show 0 ≤ r * Real.exp (-K-r*x) by positivity)).trans
  rw [mul_assoc,← Real.exp_add,show -K-r*x+(K*r/δ+δ*x) = -K+K*r/δ-(r-δ)*x by ring]


theorem ricianDensity_zero (K r : ℝ) : ricianDensity K r 0 = r * Real.exp (-K) := by
  have h : besselSeries 0 = 1 := by
    unfold besselSeries
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  simp [ricianDensity,h]

theorem ricianPDF_mixture {K r : ℝ} (hk : 0 ≤ K) (hr : 0 < r) (x : ℝ) :
    ricianPDF K r x = ∑' n : ℕ, ENNReal.ofReal (Real.exp (-K)*K^n/n.factorial) *
      gammaPDF ((n:ℝ)+1) r x := by
  by_cases hx : 0 ≤ x
  · rw [ricianPDF,ite_eq_left hx,ricianDensity,besselSeries,← tsum_mul_left,
      ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        ((bessel_summable _).mul_left _)]
    refine tsum_congr fun n => ?_
    rw [gammaPDF_of_nonneg hx,← ENNReal.ofReal_mul (by positivity),
      Real.Gamma_nat_eq_factorial,Real.rpow_add_one hr.ne',Real.rpow_natCast,
      add_sub_cancel_right,Real.rpow_natCast,Real.exp_sub,Real.exp_neg (r*x)]
    congr 1
    rw [mul_pow,mul_pow]
    field_simp
  · simp [ricianPDF,hx,gammaPDF_of_neg (lt_of_not_ge hx)]

theorem rician_integral_mixture {K r : ℝ} (hk : 0 ≤ K) (hr : 0 < r)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂ricianMeasure K r) = ∑' n : ℕ, ENNReal.ofReal (Real.exp (-K)*K^n/n.factorial) *
      ∫⁻ x, f x ∂gammaMeasure ((n:ℝ)+1) r := by
  rw [ricianMeasure,lintegral_withDensity_eq_lintegral_mul _ (measurable_ricianPDF _ _) hf]
  simp_rw [Pi.mul_apply,ricianPDF_mixture hk hr,← ENNReal.tsum_mul_right,mul_assoc]
  rw [lintegral_tsum]
  · refine tsum_congr fun n => ?_
    rw [gammaMeasure,lintegral_withDensity_eq_lintegral_mul _ (gamma_density_measurable _ _) hf]
    simp only [Pi.mul_apply]
    exact lintegral_const_mul _ ((gamma_density_measurable _ _).mul hf)
  · intro n
    exact (measurable_const.mul ((gamma_density_measurable _ _).mul hf)).aemeasurable


theorem poisson_weights (K : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-K)*K^n/n.factorial) 1 := by
  have hs : HasSum (fun n : ℕ => K^n / n.factorial) (Real.exp K) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp K
  simpa only [mul_div_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero] using
    hs.mul_left (Real.exp (-K))

theorem poisson_first_moment (K : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-K)*K^n/n.factorial * n) K := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,Nat.cast_zero,mul_zero,sub_zero]
  convert (poisson_weights K).mul_left K using 1
  · funext n
    simp only [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp
  · exact (mul_one K).symm

theorem rician_probability {K r : ℝ} (hk : 0 ≤ K) (hr : 0 < r) :
    IsProbabilityMeasure (ricianMeasure K r) := by
  constructor
  have he := rician_integral_mixture hk hr (f := fun _ => 1) measurable_const
  have hi (n : ℕ) : IsProbabilityMeasure (gammaMeasure ((n:ℝ)+1) r) :=
    isProbabilityMeasure_gammaMeasure (by positivity) hr
  have hh := ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    (poisson_weights K).summable
  rw [(poisson_weights K).tsum_eq,ENNReal.ofReal_one] at hh
  simpa [lintegral_const,hh.symm] using he

theorem rician_nonnegative (K r : ℝ) : ∀ᵐ x ∂ricianMeasure K r, 0 ≤ x := by
  rw [ae_iff]
  simp only [not_le]
  change ricianMeasure K r (Iio 0) = 0
  rw [ricianMeasure,withDensity_apply _ measurableSet_Iio]
  apply setLIntegral_eq_zero measurableSet_Iio
  exact fun ⦃x⦄ hx => by simp [ricianPDF,not_le.mpr (show x < 0 from hx)]


theorem rician_mean {K r : ℝ} (hk : 0 ≤ K) (hr : 0 < r) :
    Integrable id (ricianMeasure K r) ∧ (∫ x, x ∂ricianMeasure K r) = (K+1)/r := by
  have hs : HasSum (fun n : ℕ => Real.exp (-K)*K^n/n.factorial * (((n:ℝ)+1)/r))
      ((K+1)/r) := by
    convert ((poisson_first_moment K).add (poisson_weights K)).div_const r using 1
    funext n
    ring
  have hi (n : ℕ) : (∫⁻ x, ENNReal.ofReal x ∂gammaMeasure ((n:ℝ)+1) r) =
      ENNReal.ofReal (((n:ℝ)+1)/r) := by
    obtain ⟨ht,he⟩ := gammaGainMean (show 0 < (n:ℝ)+1 by positivity) hr
    rw [← ofReal_integral_eq_lintegral_ofReal ht (gamma_nonnegative _ _),he]
  have he : (∫⁻ x, ENNReal.ofReal x ∂ricianMeasure K r) = ENNReal.ofReal ((K+1)/r) := by
    rw [rician_integral_mixture hk hr ENNReal.measurable_ofReal,← hs.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable]
    refine tsum_congr fun n => ?_
    rw [hi,ENNReal.ofReal_mul (by positivity)]
  have hnn := rician_nonnegative K r
  constructor
  · refine ⟨measurable_id.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
    rw [he]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn measurable_id.aestronglyMeasurable,
      he,ENNReal.toReal_ofReal (by positivity)]


run_cmd do
  for result in #[``bessel_majorant, ``bessel_summable, ``bessel_continuous, ``bessel_one_le, ``bessel_exp_bound, ``continuous_ricianDensity, ``measurable_ricianPDF, ``finite_ricianPDF, ``ricianDensity_lower, ``ricianPDF_real, ``ricianDensity_upper, ``ricianDensity_zero, ``ricianPDF_mixture, ``rician_integral_mixture, ``poisson_weights, ``poisson_first_moment, ``rician_probability, ``rician_nonnegative, ``rician_mean] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
