import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Oscillatory decay of the angular integral used in the Bessel kernel. -/

open Filter MeasureTheory Set
open scoped Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The angular integral as a function of its scalar frequency. -/
noncomputable def angularCosIntegral (w : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (w * Real.cos θ)

theorem angularCosIntegral_continuous : Continuous angularCosIntegral := by
  unfold angularCosIntegral
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

private noncomputable def angularError (n : ℕ) (θ : ℝ) : ℝ := (Real.cos θ ^ 2) ^ (n + 1)

private noncomputable def angularAmplitude (n : ℕ) (θ : ℝ) : ℝ :=
  Real.sin θ * ∑ j ∈ Finset.range (n + 1), (Real.cos θ ^ 2) ^ j

private theorem angularAmplitude_mul_sin (n : ℕ) (θ : ℝ) :
    angularAmplitude n θ * Real.sin θ = 1 - angularError n θ := by
  unfold angularAmplitude angularError
  rw [show Real.sin θ * (∑ j ∈ Finset.range (n + 1), (Real.cos θ ^ 2) ^ j) * Real.sin θ =
    (∑ j ∈ Finset.range (n + 1), (Real.cos θ ^ 2) ^ j) * Real.sin θ ^ 2 by ring]
  rw [show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
    geom_sum_mul_neg]

private theorem angularError_nonneg (n : ℕ) (θ : ℝ) : 0 ≤ angularError n θ :=
  pow_nonneg (sq_nonneg _) _

private theorem angularError_continuous (n : ℕ) : Continuous (angularError n) :=
  (Real.continuous_cos.pow 2).pow (n + 1)

private theorem angularAmplitude_contDiff (n : ℕ) : ContDiff ℝ 1 (angularAmplitude n) := by
  unfold angularAmplitude
  exact Real.contDiff_sin.mul (ContDiff.sum fun j _ => (Real.contDiff_cos.pow 2).pow j)

private theorem ae_sin_ne_zero : ∀ᵐ θ ∂(volume : Measure ℝ), Real.sin θ ≠ 0 := by
  have hset : {θ : ℝ | Real.sin θ = 0} = range (fun z : ℤ => (z : ℝ) * Real.pi) := by
    ext θ
    exact Real.sin_eq_zero_iff
  rw [ae_iff]
  simpa only [not_ne_iff, hset] using (countable_range _).measure_zero (volume : Measure ℝ)

private theorem angularErrorIntegral_tendsto :
    Tendsto (fun n : ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi), angularError n θ) atTop (𝓝 0) := by
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  simp only [intervalIntegral.integral_of_le hπ]
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) (F := angularError)
    (l := (atTop : Filter ℕ)) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
    (Eventually.of_forall fun n => (angularError_continuous n).aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ fun θ => by
      rw [Real.norm_of_nonneg (angularError_nonneg n θ)]
      exact pow_le_one₀ (sq_nonneg _) (by linarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]))
    (integrable_const (1 : ℝ)) ?_
  · simpa using h
  · filter_upwards [ae_restrict_of_ae ae_sin_ne_zero] with θ hθ
    have hcos : Real.cos θ ^ 2 < 1 := by
      linarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_ne_zero hθ]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hcos).comp (tendsto_add_atTop_nat 1)

private noncomputable def angularCutIntegral (n : ℕ) (w : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - angularError n θ) * Real.cos (w * Real.cos θ)

private noncomputable def angularDerivativeBound (n : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv (angularAmplitude n) θ‖

private theorem angularCutIntegral_bound (n : ℕ) {w : ℝ} (hw : 0 < w) :
    ‖angularCutIntegral n w‖ ≤ angularDerivativeBound n / w := by
  let wave (θ : ℝ) := Real.sin (w * Real.cos θ)
  let dw (θ : ℝ) := (-w) * Real.sin θ * Real.cos (w * Real.cos θ)
  have hwderiv (θ : ℝ) : HasDerivAt wave (dw θ) θ := by
    convert ((Real.hasDerivAt_cos θ).const_mul w).sin using 1
    dsimp [dw]
    ring
  have hG := angularAmplitude_contDiff n
  have hG' := hG.continuous_deriv_one
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := angularAmplitude n) (u' := deriv (angularAmplitude n))
    (v := wave) (v' := dw) (a := 0) (b := 2 * Real.pi)
    hG.continuous.continuousOn (by unfold wave; fun_prop)
    (fun θ _ => (hG.differentiable_one θ).hasDerivAt) (fun θ _ => hwderiv θ)
    (hG'.intervalIntegrable ..) ((by unfold dw; fun_prop : Continuous dw).intervalIntegrable ..)
  have h₀ : angularAmplitude n 0 = 0 := by simp [angularAmplitude]
  have hperiod : angularAmplitude n (2 * Real.pi) = 0 := by simp [angularAmplitude, Real.sin_two_pi]
  have hf (θ : ℝ) : angularAmplitude n θ * dw θ =
      (-w) * ((1 - angularError n θ) * Real.cos (w * Real.cos θ)) := by
    dsimp [dw]
    rw [show angularAmplitude n θ * (-w * Real.sin θ * Real.cos (w * Real.cos θ)) =
        (-w) * ((angularAmplitude n θ * Real.sin θ) * Real.cos (w * Real.cos θ)) by ring,
      angularAmplitude_mul_sin]
  simp only [h₀, hperiod, zero_mul, sub_self, zero_sub, hf, intervalIntegral.integral_const_mul] at hIBP
  have he : w * angularCutIntegral n w =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (angularAmplitude n) θ * wave θ := by
    unfold angularCutIntegral
    linarith only [hIBP]
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hb : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (angularAmplitude n) θ * wave θ‖ ≤
      angularDerivativeBound n := by
    unfold angularDerivativeBound
    rw [intervalIntegral.integral_of_le hπ, intervalIntegral.integral_of_le hπ]
    refine norm_integral_le_of_norm_le hG'.norm.integrableOn_Ioc (ae_of_all _ fun θ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by
      dsimp [wave]
      exact (Real.norm_eq_abs _).trans_le (Real.abs_sin_le_one _))
  rw [← he, norm_mul, Real.norm_of_nonneg hw.le, mul_comm w] at hb
  exact (le_div_iff₀ hw).2 hb

private theorem angularCosIntegral_bound (n : ℕ) {w : ℝ} (hw : 0 < w) :
    ‖angularCosIntegral w‖ ≤ angularDerivativeBound n / w +
      ∫ θ in (0 : ℝ)..(2 * Real.pi), angularError n θ := by
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcos : Continuous (fun θ => Real.cos (w * Real.cos θ)) := by fun_prop
  have hE := angularError_continuous n
  have he : angularCosIntegral w = angularCutIntegral n w +
      ∫ θ in (0 : ℝ)..(2 * Real.pi), angularError n θ * Real.cos (w * Real.cos θ) := by
    unfold angularCosIntegral angularCutIntegral
    have hw₁ : IntervalIntegrable (fun θ => (1 - angularError n θ) *
        Real.cos (w * Real.cos θ)) volume 0 (2 * Real.pi) :=
      ((continuous_const.sub hE).mul hcos).intervalIntegrable ..
    have hw₂ : IntervalIntegrable (fun θ => angularError n θ *
        Real.cos (w * Real.cos θ)) volume 0 (2 * Real.pi) :=
      (hE.mul hcos).intervalIntegrable ..
    rw [← intervalIntegral.integral_add hw₁ hw₂]
    apply intervalIntegral.integral_congr
    intro θ _
    ring
  have hb : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), angularError n θ * Real.cos (w * Real.cos θ)‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), angularError n θ := by
    rw [intervalIntegral.integral_of_le hπ, intervalIntegral.integral_of_le hπ]
    refine norm_integral_le_of_norm_le hE.integrableOn_Ioc (ae_of_all _ fun θ => ?_)
    rw [norm_mul, Real.norm_of_nonneg (angularError_nonneg n θ), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (angularError_nonneg n θ) (Real.abs_cos_le_one _)
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (angularCutIntegral_bound n hw) hb)

/-- The angular integral tends to zero at positive infinite frequency.
Smooth cutoffs remove the zeroes of the phase derivative. Integration by
parts controls the cut-off integrals, and dominated convergence bounds the
discarded contribution uniformly in the frequency. -/
theorem angularCosIntegral_tendsto_zero : Tendsto angularCosIntegral atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε₂ := half_pos hε
  obtain ⟨n, hn⟩ := (angularErrorIntegral_tendsto.eventually (Iio_mem_nhds hε₂)).exists
  have hdec : Tendsto (fun w : ℝ => angularDerivativeBound n / w) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.const_mul (angularDerivativeBound n))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hdec.eventually (Iio_mem_nhds hε₂)] with w hw hbound
  rw [dist_zero_right]
  exact (angularCosIntegral_bound n hw).trans_lt (by linarith)

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
