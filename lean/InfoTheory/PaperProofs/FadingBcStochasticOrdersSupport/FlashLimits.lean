import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FlashCircular
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Moment-free averaging of the normalized flash probe over the gain. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The scalar normalized mutual-information expression from Lemma 2. -/
noncomputable def normalizedFlash (a Δ s : ℝ) : ℝ :=
  flashGaussianLogIntegrals a Δ s / (Δ^2 * Real.exp (-a * Δ^2))

private lemma measurable_normalizedFlash (a Δ : ℝ) : Measurable (normalizedFlash a Δ) := by
  let ε := Real.exp (-a * Δ^2)
  let f : ℝ × ℝ → ℝ := fun p =>
    p.1 * Δ^2 + 2 * Real.sqrt p.1 * Δ * p.2 -
      Real.log (1 - ε + Real.exp (p.1 * Δ^2 + 2 * Real.sqrt p.1 * Δ * p.2 - a * Δ^2))
  let g : ℝ × ℝ → ℝ := fun p =>
    -Real.log (1 - ε + ε * Real.exp (2 * (Real.sqrt p.1 * Δ) * p.2 - (Real.sqrt p.1 * Δ)^2))
  have hL : Measurable (fun p : ℝ × ℝ => p.1 * Δ^2 + 2 * Real.sqrt p.1 * Δ * p.2) := by
    fun_prop
  have hf : Measurable f := by
    refine hL.sub (Real.measurable_log.comp ?_)
    fun_prop
  have hg : Measurable g := by
    exact (Real.measurable_log.comp (by fun_prop)).neg
  have hi := hf.stronglyMeasurable.integral_prod_right' (ν := halfNormal)
  have hj := hg.stronglyMeasurable.integral_prod_right' (ν := halfNormal)
  exact ((hi.measurable.const_mul ε).add (hj.measurable.const_mul (1 - ε))).div_const _

private lemma flash_eventually (a : ℝ) (ha : 0 < a) :
    ∀ᶠ Δ : ℝ in atTop, 1 ≤ Δ ∧ Real.exp (-a * Δ^2) ≤ 1 / 2 := by
  have h : Tendsto (fun Δ : ℝ => Real.exp (-a * Δ^2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  filter_upwards [eventually_ge_atTop (1 : ℝ), h.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)]
    with Δ hΔ hε
  exact ⟨hΔ, hε.le⟩

theorem normalizedFlash_tendsto (a s : ℝ) (ha : 0 < a) (hs : 0 ≤ s) :
    Tendsto (fun Δ => normalizedFlash a Δ s) atTop (𝓝 (min s a)) := by
  have h₁ : Tendsto (fun Δ : ℝ => Δ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h₂ : Tendsto (fun Δ : ℝ => (Δ^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have h : Tendsto (fun Δ : ℝ =>
      2 * Real.sqrt s / (Real.sqrt Real.pi * Δ) + (1 + Real.log 2) / Δ^2) atTop (𝓝 0) := by
    simpa only [← div_eq_mul_inv, div_mul_eq_div_div, add_zero, mul_zero] using
      (h₁.const_mul (2 * Real.sqrt s / Real.sqrt Real.pi)).add
        (h₂.const_mul (1 + Real.log 2))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [flash_eventually a ha] with Δ hΔ
  rw [Real.dist_eq]
  exact flashGaussianLogIntegrals_bound a Δ s (zero_lt_one.trans_le hΔ.1) hs hΔ.2

/-- For any nonnegative squared gain law, the normalized flash information
converges in mean to the truncated gain. No moment hypothesis is used. -/
theorem integral_normalizedFlash_tendsto (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ s ∂μ, 0 ≤ s) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun Δ => ∫ s, normalizedFlash a Δ s ∂μ) atTop (𝓝 (∫ s, min s a ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => a + 1)
  · exact .of_forall fun Δ => (measurable_normalizedFlash a Δ).aestronglyMeasurable
  · filter_upwards [flash_eventually a ha] with Δ hΔ
    filter_upwards [hμ] with s hs
    have h := flashGaussianLogIntegrals_uniform a Δ s hΔ.1 hs hΔ.2
    simpa only [Real.norm_eq_abs, normalizedFlash, abs_of_nonneg h.1] using h.2
  · exact integrable_const _
  · exact hμ.mono fun s hs => normalizedFlash_tendsto a s ha hs

/-- The complex binary input has the exact average power used in the probe. -/
theorem flashCircularJoint_input_power (a Δ s : ℝ) :
    (∫ x, ‖x‖ ^ 2 ∂(flashCircularJoint a Δ s).fst) = Δ^2 * Real.exp (-a * Δ^2) := by
  rw [flashCircularJoint_fst, integral_add_measure, integral_smul_measure, integral_smul_measure]
  · simp [ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.norm_real, sq_abs, mul_comm]
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem flashInputPower_tendsto (a : ℝ) (ha : 0 < a) :
    Tendsto (fun Δ : ℝ => Δ^2 * Real.exp (-a * Δ^2)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.rpow_one, neg_mul] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha).comp (tendsto_pow_atTop two_ne_zero)

end InfoTheory.PaperProofs.FadingBcStochasticOrders
