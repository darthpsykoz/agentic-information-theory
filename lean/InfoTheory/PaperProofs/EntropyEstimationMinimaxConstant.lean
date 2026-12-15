import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.WeightedSpectrum
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.InverseDecay
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.InverseEnvelope
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SpectrumEndpoints
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SpectrumDensity
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalDerivatives
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalPolynomial
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CosineStrict
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SpectrumWindow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.FieldSimp
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.AngularDecay
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinWeights
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinUpperKernel
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinFejerWindow
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinEntropySeries
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinUpperBound
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinPeriodization
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinPolynomialDual
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinLowerValue
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.MomentAffineMajorant
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BesselComputability
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalQuadrature
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableSpectrum
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CosineWitnessApproximation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.MomentNorm
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.DistanceDual
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.JordanEnvelope
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.LaguerrePoisson
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.LaguerreSzego
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.LaguerreVariance
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.HankelPoisson
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.LaguerreDiscrepancyTail
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CosineGap
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SignedRadius
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SignedRiesz
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PositiveSpectrum
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PoissonBias
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PoissonRisk
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.FixedSampleMinimax
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PoissonClockTail
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.EntropyPriorMoments
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.EntropyPriorLimitConverse
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.EntropyTrajectoryLimits
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.EntropyScalingExamples
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Scalar and kernel estimates for the sharp entropy estimation constant. -/

open Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Every scalar sequence satisfying the finite-degree Bernstein sandwich
has the limit asserted in Theorem 2. -/
theorem tendsto_of_bernstein_sandwich (E : ℕ → ℝ) (C : ℝ)
    (h : ∀ d : ℕ, 1 ≤ d →
      (d : ℝ)^2 * E d ≤ C ∧ C ≤ ((d : ℝ)+1)^2 * E d + 1/(2*d*(d+2))) :
    Tendsto (fun d : ℕ => (d : ℝ)^2 * E d) atTop (𝓝 C) := by
  let q (d : ℕ) : ℝ := 1 / (d : ℝ)
  have hq : Tendsto q atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hz :
      Tendsto (fun d : ℕ => (C-(q d)^2/(2*(1+2*q d)))/(1+q d)^2)
        atTop (𝓝 C) := by
    have h₁ := (hq.const_mul 2).const_add 1
    have h₂ := (h₁.const_mul 2)
    have h₃ := ((hq.pow 2).div h₂ (by norm_num)).const_sub C
    have h₄ := (hq.const_add 1).pow 2
    simpa [Pi.div_def] using h₃.div h₄ (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hz tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
    have hd₀ : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hq₀ : 0 < q d := by positivity
    have hsq : 0 < (1+q d)^2 := by positivity
    have he : ((1+q d)^2)*(d : ℝ)^2 = ((d : ℝ)+1)^2 := by
      dsimp [q]
      field_simp
    have hrem : (q d)^2 / (2*(1+2*q d)) = 1/(2*(d : ℝ)*(d+2)) := by
      dsimp [q]
      field_simp
    rw [div_le_iff₀ hsq, hrem, mul_comm _ ((1+q d)^2), ← mul_assoc, he]
    linarith [(h d hd).2]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd using (h d hd).1

/-- Angular representation of the Bessel kernel in the manuscript. -/
noncomputable def besselKernel (t y : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..(2*Real.pi), Real.cos (2*Real.sqrt (t*y)*Real.cos θ)) /
    (2*Real.pi)

/-- The high-frequency entropy target. -/
noncomputable def entropyTarget (y : ℝ) : ℝ :=
  ∫ t in Set.Ioi (1 : ℝ), besselKernel t y * t ^ (-(2 : ℝ))

private theorem cos_fourth_remainder (u : ℝ) :
    Real.cos u - 1 + u^2/2 ≤ u^4/24 := by
  suffices hp : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ 1 - x^2/2 + x^4/24 by
    have he : |u|^4 = u^4 := Even.pow_abs ⟨2, by decide⟩ _
    have h := hp |u| (abs_nonneg u)
    rw [Real.cos_abs, sq_abs, he] at h
    linarith
  let p (x : ℝ) := 1-x^2/2+x^4/24-Real.cos x
  let g (x : ℝ) := -x+x^3/6+Real.sin x
  have hg (x : ℝ) : HasDerivAt g (-1+x^2/2+Real.cos x) x := by
    convert (((hasDerivAt_id x).neg.add ((hasDerivAt_id x).pow 3 |>.div_const 6)).add
      (Real.hasDerivAt_sin x)) using 1
    · rfl
    · simp
      ring
  have hp (x : ℝ) : HasDerivAt p (g x) x := by
    convert (((((hasDerivAt_id x).pow 2 |>.div_const 2).const_sub 1).add
      ((hasDerivAt_id x).pow 4 |>.div_const 24)).sub (Real.hasDerivAt_cos x)) using 1
    · rfl
    · simp [g]
      ring
  have hgm : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (hg x).continuousAt.continuousWithinAt)
      (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
    intro x _
    rw [(hg x).deriv]
    linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hpm : MonotoneOn p (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (hp x).continuousAt.continuousWithinAt)
      (fun x _ => (hp x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hp x).deriv]
    simpa [g] using hgm (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr (by norm_num))
      (interior_subset hx) (interior_subset hx)
  intro x hx
  have h := hpm (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr (by norm_num)) hx hx
  simp [p] at h
  linarith

private theorem angular_cos_sq : ∫ θ in (0 : ℝ)..(2*Real.pi), Real.cos θ ^ 2 = Real.pi := by
  rw [integral_cos_sq]
  simp [Real.sin_two_pi]

private theorem angular_cos_four :
    ∫ θ in (0 : ℝ)..(2*Real.pi), Real.cos θ ^ 4 = 3*Real.pi/4 := by
  rw [show (4 : ℕ) = 2+2 by decide, integral_cos_pow 2, angular_cos_sq]
  simp [Real.sin_two_pi]
  ring

/-- The kernel estimate in Lemma 1, with no small-argument restriction. -/
theorem besselKernel_taylor {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) :
    0 ≤ besselKernel t y - 1 + t*y ∧
      besselKernel t y - 1 + t*y ≤ (t*y)^2/4 := by
  let b := 2*Real.sqrt (t*y)
  have hb : b^2 = 4*(t*y) := by
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ht hy)]
    norm_num
  have hc (θ : ℝ) : 1 - b^2/2 * Real.cos θ^2 ≤ Real.cos (b * Real.cos θ) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := b * Real.cos θ)
    rw [mul_pow] at h
    linarith only [h, show (b^2*Real.cos θ^2)/2 = b^2/2*Real.cos θ^2 by ring]
  have hcu (θ : ℝ) : Real.cos (b * Real.cos θ) ≤
      1 - b^2/2 * Real.cos θ^2 + b^4/24 * Real.cos θ^4 := by
    have h := cos_fourth_remainder (b * Real.cos θ)
    rw [mul_pow, mul_pow] at h
    linarith only [h, show (b^2*Real.cos θ^2)/2 = b^2/2*Real.cos θ^2 by ring,
      show (b^4*Real.cos θ^4)/24 = b^4/24*Real.cos θ^4 by ring]
  have hπ : 0 < 2*Real.pi := by positivity
  have hcInt : IntervalIntegrable (fun θ => Real.cos (b * Real.cos θ)) volume 0 (2*Real.pi) :=
    (by fun_prop : Continuous (fun θ => Real.cos (b * Real.cos θ))).intervalIntegrable ..
  have hlInt : IntervalIntegrable (fun θ => 1 - b^2/2 * Real.cos θ^2) volume 0 (2*Real.pi) :=
    (by fun_prop : Continuous (fun θ => 1 - b^2/2 * Real.cos θ^2)).intervalIntegrable ..
  have huInt : IntervalIntegrable (fun θ => 1 - b^2/2 * Real.cos θ^2 + b^4/24*Real.cos θ^4)
      volume 0 (2*Real.pi) :=
    (by fun_prop : Continuous (fun θ => 1 - b^2/2 * Real.cos θ^2 + b^4/24*Real.cos θ^4)).intervalIntegrable ..
  have hL := intervalIntegral.integral_mono_on hπ.le hlInt hcInt (fun θ _ => hc θ)
  have hU := intervalIntegral.integral_mono_on hπ.le hcInt huInt (fun θ _ => hcu θ)
  have hl : (∫ θ in (0 : ℝ)..(2*Real.pi), 1 - b^2/2*Real.cos θ^2) =
      (2*Real.pi)*(1-t*y) := by
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, angular_cos_sq, hb]
    · simp
      ring
    all_goals apply Continuous.intervalIntegrable <;> fun_prop
  have hu : (∫ θ in (0 : ℝ)..(2*Real.pi), 1 - b^2/2*Real.cos θ^2 + b^4/24*Real.cos θ^4) =
      (2*Real.pi)*(1-t*y+(t*y)^2/4) := by
    rw [intervalIntegral.integral_add hlInt ((by fun_prop : Continuous
      (fun θ => b^4/24*Real.cos θ^4)).intervalIntegrable ..), hl,
      intervalIntegral.integral_const_mul, angular_cos_four, show b^4 = (b^2)^2 by ring, hb]
    ring
  constructor
  · have h : 1-t*y ≤ besselKernel t y := by
      unfold besselKernel
      apply (le_div_iff₀ hπ).mpr
      simpa only [hl, mul_comm (2*Real.pi) (1-t*y)] using hL
    linarith
  · have h : besselKernel t y ≤ 1-t*y+(t*y)^2/4 := by
      unfold besselKernel
      apply (div_le_iff₀ hπ).mpr
      simpa only [hu, mul_comm (2*Real.pi) (1-t*y+(t*y)^2/4)] using hU
    linarith

theorem besselKernel_abs_le_one (t y : ℝ) : |besselKernel t y| ≤ 1 := by
  unfold besselKernel
  have hπ : 0 < 2*Real.pi := by positivity
  rw [abs_div, abs_of_pos hπ, div_le_one hπ]
  have hbound (θ : ℝ) : ‖Real.cos (2*Real.sqrt (t*y)*Real.cos θ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0)
    (b := 2*Real.pi) (fun θ _ => hbound θ)
  simpa [Real.norm_eq_abs, abs_of_pos hπ] using h

theorem entropyTarget_zero : entropyTarget 0 = 1 := by
  unfold entropyTarget
  simp [besselKernel, (show 2 * Real.pi ≠ 0 by positivity)]
  simpa using (integral_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).trans
    (by norm_num : -(1 : ℝ) ^ ((-2 : ℝ) + 1) / (-2 + 1) = 1)

theorem entropyTarget_abs_le_one (y : ℝ) : |entropyTarget y| ≤ 1 := by
  have hI : IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ))) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  unfold entropyTarget
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hI ?_).trans_eq
    ((integral_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).trans (by norm_num))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp : 0 < t := zero_lt_one.trans ht
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) (besselKernel_abs_le_one t y)


/-- Joint continuity for the manuscript's angular-integral kernel. -/
theorem besselKernel_continuous : Continuous (fun p : ℝ × ℝ => besselKernel p.1 p.2) := by
  change Continuous (fun p : ℝ × ℝ => angularCosIntegral (2 * Real.sqrt (p.1 * p.2)) / (2 * Real.pi))
  exact (angularCosIntegral_continuous.comp
    ((Real.continuous_sqrt.comp (continuous_fst.mul continuous_snd)).const_mul 2)).div_const _

/-- Every positive frequency gives a kernel which vanishes as the argument grows. -/
theorem besselKernel_tendsto_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (besselKernel t) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun y : ℝ => t * y) atTop atTop := (tendsto_const_mul_atTop_of_pos ht).2 tendsto_id
  have h₂ : Tendsto (fun y : ℝ => 2 * Real.sqrt (t * y)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).2 (Real.tendsto_sqrt_atTop.comp h₁)
  change Tendsto (fun y => angularCosIntegral (2 * Real.sqrt (t * y)) / (2 * Real.pi)) atTop (𝓝 0)
  simpa only [zero_div, Function.comp_apply] using
    (angularCosIntegral_tendsto_zero.comp h₂).div_const (2 * Real.pi)

private theorem tendsto_entropyTarget_of_kernel {l : Filter ℝ} [l.IsCountablyGenerated]
    (g : ℝ → ℝ) (h : ∀ t > 1, Tendsto (besselKernel t) l (𝓝 (g t))) :
    Tendsto entropyTarget l (𝓝 (∫ t in Set.Ioi (1 : ℝ), g t * t ^ (-(2 : ℝ)))) := by
  let μ := (volume : Measure ℝ).restrict (Set.Ioi 1)
  have hI : Integrable (fun t : ℝ => t ^ (-(2 : ℝ))) μ :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hs (y : ℝ) : AEStronglyMeasurable (fun t => besselKernel t y * t ^ (-(2 : ℝ))) μ :=
    ((besselKernel_continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).mul
      hI.aestronglyMeasurable
  unfold entropyTarget
  refine tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun t => t ^ (-(2 : ℝ)))
    (Eventually.of_forall hs) (Eventually.of_forall fun y => ?_) hI ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnonneg : 0 ≤ t ^ (-(2 : ℝ)) := Real.rpow_nonneg (zero_lt_one.trans ht).le _
    rw [norm_mul, Real.norm_of_nonneg hnonneg, Real.norm_eq_abs]
    exact mul_le_of_le_one_left hnonneg (besselKernel_abs_le_one t y)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (h t ht).mul_const _

/-- Continuity of the high-frequency entropy target in Lemma 1. -/
theorem entropyTarget_continuous : Continuous entropyTarget := by
  rw [continuous_iff_continuousAt]
  intro y
  exact tendsto_entropyTarget_of_kernel (fun t => besselKernel t y) fun t _ =>
    (besselKernel_continuous.comp (continuous_const.prodMk continuous_id)).continuousAt

/-- The high-frequency entropy target vanishes at infinity. -/
theorem entropyTarget_tendsto_zero : Tendsto entropyTarget atTop (𝓝 0) := by
  simpa only [zero_mul, integral_zero] using
    tendsto_entropyTarget_of_kernel (fun _ => (0 : ℝ)) (fun t ht =>
      besselKernel_tendsto_zero (zero_lt_one.trans ht))

/-- The positive-frequency kernel as the element of `C₀([0,∞))` in Lemma 1. -/
noncomputable def besselKernel_c0 {t : ℝ} (ht : 0 < t) : ZeroAtInftyContinuousMap ℝ≥0 ℝ where
  toFun y := besselKernel t y
  continuous_toFun := (besselKernel_continuous.comp (continuous_const.prodMk continuous_id)).comp
    NNReal.continuous_coe
  zero_at_infty' := by
    rw [cocompact_eq_atTop]
    exact besselKernel_tendsto_zero ht |>.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)

/-- The entropy target as the element of `C₀([0,∞))` in Lemma 1. -/
noncomputable def entropyTarget_c0 : ZeroAtInftyContinuousMap ℝ≥0 ℝ where
  toFun y := entropyTarget y
  continuous_toFun := entropyTarget_continuous.comp NNReal.continuous_coe
  zero_at_infty' := by
    rw [cocompact_eq_atTop]
    exact entropyTarget_tendsto_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)

/-- The renormalized integrand in the Bessel–entropy identity. -/
noncomputable def entropyKernelIntegrand (t y : ℝ) : ℝ :=
  (besselKernel t y - 1 + (if t ≤ 1 then t * y else 0)) / t ^ 2

/-- The universal linear-term coefficient in the Bessel–entropy identity. -/
noncomputable def entropyKernelConstant : ℝ := ∫ t in Set.Ioi (0 : ℝ), entropyKernelIntegrand t 1

private noncomputable def scaledKernelIntegrand (cutoff t : ℝ) : ℝ :=
  (besselKernel t 1 - 1 + (if t ≤ cutoff then t else 0)) / t ^ 2

private theorem measurable_entropyKernelIntegrand (y : ℝ) :
    Measurable (fun t => entropyKernelIntegrand t y) := by
  have hJ : Measurable (fun t => besselKernel t y) :=
    (besselKernel_continuous.comp (continuous_id.prodMk continuous_const)).measurable
  have hc : Measurable (fun t : ℝ => if t ≤ 1 then t * y else 0) :=
    Measurable.ite measurableSet_Iic (by fun_prop) measurable_const
  unfold entropyKernelIntegrand
  fun_prop

/-- The integral in Lemma 3 is absolutely convergent at every nonnegative argument. -/
theorem entropyKernelIntegrand_integrable {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun t => entropyKernelIntegrand t y) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one, integrableOn_union]
  constructor
  · refine (integrable_const (y ^ 2 / 4)).mono'
      (measurable_entropyKernelIntegrand y).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨h₀, h₁⟩ := besselKernel_taylor ht.1.le hy
    have hsq : 0 < t ^ 2 := sq_pos_of_pos ht.1
    rw [Real.norm_eq_abs, entropyKernelIntegrand, ite_eq_left ht.2, abs_of_nonneg (div_nonneg h₀ hsq.le),
      div_le_iff₀ hsq]
    convert h₁ using 1
    ring
  · have hI : IntegrableOn (fun t : ℝ => 2 * t ^ (-(2 : ℝ))) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul 2
    refine hI.mono' (measurable_entropyKernelIntegrand y).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hpos : 0 < t := zero_lt_one.trans ht
    have hbound : |besselKernel t y - 1| ≤ 2 := by
      have h := abs_sub (besselKernel t y) 1
      norm_num at h
      linarith [besselKernel_abs_le_one t y]
    rw [entropyKernelIntegrand, ite_eq_right (not_le.mpr ht), add_zero, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (sq_nonneg t), Real.rpow_neg hpos.le]
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hbound (by positivity : 0 ≤ (t ^ 2)⁻¹)

private theorem scaledKernel_at_one (t : ℝ) :
    scaledKernelIntegrand 1 t = entropyKernelIntegrand t 1 := by
  simp [scaledKernelIntegrand, entropyKernelIntegrand]

private theorem scaledKernel_change {a b t : ℝ} (hab : a ≤ b) (ht : 0 < t) :
    scaledKernelIntegrand b t =
      scaledKernelIntegrand a t + (Set.Ioc a b).indicator (fun u : ℝ => u⁻¹) t := by
  unfold scaledKernelIntegrand
  by_cases hta : t ≤ a
  · simp [hta, hta.trans hab, not_lt.mpr hta]
  · by_cases htb : t ≤ b
    · simp [hta, htb, lt_of_not_ge hta]
      field_simp
    · simp [hta, htb]

private theorem integrable_inv_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun u : ℝ => u⁻¹) (Set.Ioc a b) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact continuousOn_id.inv₀ (fun _ hu => (ha.trans_le hu.1).ne')

private theorem inv_indicator_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Set.Ioi (0 : ℝ), (Set.Ioc a b).indicator (fun u : ℝ => u⁻¹) t) =
      Real.log (b / a) := by
  have hsub : Set.Ioc a b ⊆ Set.Ioi 0 := fun _ ht => ha.trans ht.1
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr hsub, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab)]

private theorem integral_scaledKernelIntegrand {y : ℝ} (hy : 0 < y) :
    (∫ t in Set.Ioi (0 : ℝ), scaledKernelIntegrand y t) =
      entropyKernelConstant + Real.log y := by
  have hbase : IntegrableOn (scaledKernelIntegrand 1) (Set.Ioi (0 : ℝ)) := by
    convert entropyKernelIntegrand_integrable (y := 1) zero_le_one using 1
    exact funext scaledKernel_at_one
  unfold entropyKernelConstant
  rcases le_total 1 y with h | h
  · let f := (Set.Ioc 1 y).indicator (fun u : ℝ => u⁻¹)
    have hf : Integrable f := (integrable_indicator_iff measurableSet_Ioc).mpr (integrable_inv_Ioc zero_lt_one h)
    have he : scaledKernelIntegrand y =ᵐ[volume.restrict (Set.Ioi 0)]
        (fun t => scaledKernelIntegrand 1 t + f t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact scaledKernel_change h ht
    rw [integral_congr_ae he, integral_add hbase hf.integrableOn,
      inv_indicator_integral zero_lt_one h, div_one]
    simp only [scaledKernel_at_one]
  · let f := (Set.Ioc y 1).indicator (fun u : ℝ => u⁻¹)
    have hf : Integrable f := (integrable_indicator_iff measurableSet_Ioc).mpr (integrable_inv_Ioc hy h)
    have he : scaledKernelIntegrand y =ᵐ[volume.restrict (Set.Ioi 0)]
        (fun t => scaledKernelIntegrand 1 t - f t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact eq_sub_of_add_eq (scaledKernel_change h ht).symm
    rw [integral_congr_ae he, integral_sub hbase hf.integrableOn,
      inv_indicator_integral hy h, one_div, Real.log_inv, sub_neg_eq_add]
    simp only [scaledKernel_at_one]

/-- The exact Bessel–entropy kernel identity, including the zero argument. -/
theorem bessel_entropy_kernel_identity {y : ℝ} (hy : 0 ≤ y) :
    (∫ t in Set.Ioi (0 : ℝ), entropyKernelIntegrand t y) =
      y * Real.log y + entropyKernelConstant * y := by
  rcases hy.eq_or_lt with h | hy
  · subst y
    simp [entropyKernelIntegrand, besselKernel, (show 2 * Real.pi ≠ 0 by positivity)]
  · have he : (fun t => entropyKernelIntegrand t y) =ᵐ[volume.restrict (Set.Ioi 0)]
        (fun t => y ^ 2 * scaledKernelIntegrand y (y * t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hcut : y * t ≤ y ↔ t ≤ 1 := by
        simpa only [mul_one] using (mul_le_mul_iff_right₀ hy : y * t ≤ y * 1 ↔ t ≤ 1)
      have hJ : besselKernel t y = besselKernel (y * t) 1 := by
        simp [besselKernel, mul_comm t y]
      simp only [entropyKernelIntegrand, scaledKernelIntegrand, hcut, hJ, mul_comm t y]
      have htp : 0 < t := ht
      field_simp [htp.ne', hy.ne']
    rw [integral_congr_ae he, integral_const_mul, integral_comp_mul_left_Ioi _ 0 hy, mul_zero,
      smul_eq_mul, integral_scaledKernelIntegrand hy]
    field_simp
    ring

private theorem entropyTarget_integrand_integrable (y : ℝ) :
    IntegrableOn (fun t => besselKernel t y * t ^ (-(2 : ℝ))) (Set.Ioi 1) := by
  have hI : IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ))) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hm : AEStronglyMeasurable (fun t => besselKernel t y) (volume.restrict (Set.Ioi 1)) :=
    (besselKernel_continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  refine hI.mono' (hm.mul hI.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp : 0 ≤ t ^ (-(2 : ℝ)) := Real.rpow_nonneg (zero_lt_one.trans ht).le _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hp]
  exact mul_le_of_le_one_left hp (besselKernel_abs_le_one t y)

/-- Splitting the renormalized Bessel kernel at the unit cutoff gives the
low-frequency integral and exactly the high-frequency entropy target minus one. -/
theorem bessel_entropy_kernel_split {y : ℝ} (hy : 0 ≤ y) :
    y * Real.log y + entropyKernelConstant * y =
      (∫ t in (0 : ℝ)..1, (besselKernel t y - 1 + t * y) / t ^ 2) + entropyTarget y - 1 := by
  have hInt := entropyKernelIntegrand_integrable hy
  have hlow : IntegrableOn (fun t => entropyKernelIntegrand t y) (Set.Ioc 0 1) :=
    hInt.mono_set Set.Ioc_subset_Ioi_self
  have hhigh : IntegrableOn (fun t => entropyKernelIntegrand t y) (Set.Ioi 1) :=
    hInt.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hlo : (fun t => entropyKernelIntegrand t y) =ᵐ[volume.restrict (Set.Ioc 0 1)]
      (fun t => (besselKernel t y - 1 + t * y) / t ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [entropyKernelIntegrand, ht.2, ite_true]
  have hhi : (fun t => entropyKernelIntegrand t y) =ᵐ[volume.restrict (Set.Ioi 1)]
      (fun t => besselKernel t y * t ^ (-(2 : ℝ)) - t ^ (-(2 : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := zero_lt_one.trans ht
    rw [entropyKernelIntegrand, ite_eq_right (not_le.mpr ht), add_zero, Real.rpow_neg hp.le]
    change (besselKernel t y - 1) / t ^ 2 = besselKernel t y * (t ^ 2)⁻¹ - (t ^ 2)⁻¹
    simp only [div_eq_mul_inv, sub_mul, one_mul, Real.rpow_ofNat]
  rw [← bessel_entropy_kernel_identity hy,
    ← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hlow hhigh,
    integral_congr_ae hlo, integral_congr_ae hhi,
    integral_sub (entropyTarget_integrand_integrable y)
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one),
    ← intervalIntegral.integral_of_le zero_le_one, ← entropyTarget,
    integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num
  ring

/-- The integral against a finite signed measure, computed from its Jordan parts. -/
noncomputable def witnessIntegral (σ : SignedMeasure ℝ≥0) (f : ℝ≥0 → ℝ) : ℝ :=
  (∫ y, f y ∂σ.toJordanDecomposition.posPart) -
    ∫ y, f y ∂σ.toJordanDecomposition.negPart

/-- Bessel transform of a finite signed measure on the nonnegative half-line. -/
noncomputable def witnessBesselTransform (σ : SignedMeasure ℝ≥0) (t : ℝ) : ℝ :=
  witnessIntegral σ (fun y => besselKernel t y)

private noncomputable def lowKernel (t : ℝ) (y : ℝ≥0) : ℝ :=
  (besselKernel t y - 1 + t * (y : ℝ)) / t ^ 2

private theorem lowKernel_bounds {t : ℝ} (ht : 0 < t) (y : ℝ≥0) :
    0 ≤ lowKernel t y ∧ lowKernel t y ≤ (y : ℝ)^2 / 4 := by
  obtain ⟨h₀, h₁⟩ := besselKernel_taylor ht.le y.coe_nonneg
  have hsq : 0 < t ^ 2 := by positivity
  refine ⟨div_nonneg h₀ hsq.le, (div_le_iff₀ hsq).mpr ?_⟩
  nlinarith

private theorem measure_integrable_first_moment (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (h₂ : Integrable (fun y : ℝ≥0 => (y : ℝ)^2) μ) :
    Integrable (fun y : ℝ≥0 => (y : ℝ)) μ := by
  apply (h₂.add (integrable_const (1 : ℝ))).mono' NNReal.continuous_coe.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun y => ?_
  rw [Real.norm_of_nonneg y.coe_nonneg, Pi.add_apply]
  nlinarith [sq_nonneg ((y : ℝ) - 1)]

private theorem measure_integrable_bessel (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun y : ℝ≥0 => besselKernel t y) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    ((besselKernel_continuous.comp (continuous_const.prodMk NNReal.continuous_coe)).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun y => besselKernel_abs_le_one t y

private theorem measure_integrable_target (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Integrable (fun y : ℝ≥0 => entropyTarget y) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    (entropyTarget_continuous.comp NNReal.continuous_coe).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => entropyTarget_abs_le_one y

private theorem measure_lowKernel_product (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (h₂ : Integrable (fun y : ℝ≥0 => (y : ℝ)^2) μ) :
    Integrable (fun p : ℝ × ℝ≥0 => lowKernel p.1 p.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod μ) := by
  let κ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)
  let : IsFiniteMeasure κ := isFiniteMeasure_restrict.mpr (by simp : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤)
  have hm : Measurable (fun p : ℝ × ℝ≥0 => besselKernel p.1 p.2) :=
    (besselKernel_continuous.comp (continuous_fst.prodMk
      (NNReal.continuous_coe.comp continuous_snd))).measurable
  have hy : Measurable (fun p : ℝ × ℝ≥0 => (p.2 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp measurable_snd
  have hf : Measurable (fun p : ℝ × ℝ≥0 => lowKernel p.1 p.2) := by
    unfold lowKernel
    exact ((hm.sub measurable_const).add (measurable_fst.mul hy)).div (measurable_fst.pow_const 2)
  refine ((h₂.div_const (4 : ℝ)).comp_snd κ).mono' hf.aestronglyMeasurable ?_
  have ht : ∀ᵐ p : ℝ × ℝ≥0 ∂κ.prod μ, p.1 ∈ Set.Ioc (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).2 <| by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact Filter.Eventually.of_forall fun _ => ht
  filter_upwards [ht] with p hp
  obtain ⟨h₀, h₁⟩ := lowKernel_bounds hp.1 p.2
  rw [Real.norm_of_nonneg h₀]
  exact h₁

private theorem measure_lowKernel_slice (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (t : ℝ)
    (h₁ : Integrable (fun y : ℝ≥0 => (y : ℝ)) μ) :
    (∫ y, lowKernel t y ∂μ) =
      ((∫ y, besselKernel t y ∂μ) - μ.real Set.univ +
        t * (∫ y : ℝ≥0, (y : ℝ) ∂μ)) / t ^ 2 := by
  have hs : Integrable (fun y : ℝ≥0 => besselKernel t y - 1) μ :=
    (measure_integrable_bessel μ t).sub (integrable_const _)
  have hm : Integrable (fun y : ℝ≥0 => t * (y : ℝ)) μ := h₁.const_mul _
  simp only [lowKernel, integral_div]
  rw [integral_add hs hm, integral_sub (measure_integrable_bessel μ t) (integrable_const _),
    integral_const, integral_const_mul, smul_eq_mul, mul_one]

private theorem measure_lowKernel_integral_bound (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (h₂ : Integrable (fun y : ℝ≥0 => (y : ℝ)^2) μ) {t : ℝ} (ht : 0 < t) :
    0 ≤ (∫ y, lowKernel t y ∂μ) ∧
      (∫ y, lowKernel t y ∂μ) ≤ ∫ y : ℝ≥0, (y : ℝ)^2 / 4 ∂μ := by
  constructor
  · exact integral_nonneg fun y => (lowKernel_bounds ht y).1
  · have h₁ := measure_integrable_first_moment μ h₂
    have hf : Integrable (fun y => lowKernel t y) μ :=
      (((measure_integrable_bessel μ t).sub (integrable_const _)).add (h₁.const_mul _)).div_const _
    exact integral_mono hf (h₂.div_const _) fun y => (lowKernel_bounds ht y).2

private theorem signed_lowKernel_slice (σ : SignedMeasure ℝ≥0) (t : ℝ)
    (hp : Integrable (fun y : ℝ≥0 => (y : ℝ)) σ.toJordanDecomposition.posPart)
    (hn : Integrable (fun y : ℝ≥0 => (y : ℝ)) σ.toJordanDecomposition.negPart) :
    witnessIntegral σ (lowKernel t) =
      (witnessBesselTransform σ t - σ Set.univ +
        t * witnessIntegral σ (fun y : ℝ≥0 => (y : ℝ))) / t ^ 2 := by
  unfold witnessBesselTransform witnessIntegral
  rw [measure_lowKernel_slice _ _ hp, measure_lowKernel_slice _ _ hn,
    σ.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ]
  ring

private noncomputable def lowFrequencyMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 1)

private theorem lowKernel_commute (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (h₂ : Integrable (fun y : ℝ≥0 => (y : ℝ)^2) μ) :
    (∫ y, (∫ t, lowKernel t y ∂lowFrequencyMeasure) ∂μ) =
      ∫ t, (∫ y, lowKernel t y ∂μ) ∂lowFrequencyMeasure := by
  have hp := measure_lowKernel_product μ h₂
  exact (integral_prod_symm _ hp).symm.trans (integral_prod _ hp)

private theorem measure_entropy_pairing_decomposition (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (h₂ : Integrable (fun y : ℝ≥0 => (y : ℝ)^2) μ)
    (h₁ : Integrable (fun y : ℝ≥0 => (y : ℝ)) μ) :
    (∫ y : ℝ≥0, (y : ℝ) * Real.log (y : ℝ) ∂μ) =
        (∫ y, (∫ t, lowKernel t y ∂lowFrequencyMeasure) ∂μ) + (∫ y, entropyTarget y ∂μ) -
        μ.real Set.univ - entropyKernelConstant * (∫ y : ℝ≥0, (y : ℝ) ∂μ) := by
  have hsplit (y : ℝ≥0) :
      (y : ℝ) * Real.log (y : ℝ) =
        (∫ t, lowKernel t y ∂lowFrequencyMeasure) + entropyTarget y - 1 -
          entropyKernelConstant * (y : ℝ) := by
    have h := bessel_entropy_kernel_split y.coe_nonneg
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    exact eq_sub_of_add_eq h
  have hlo : Integrable (fun y => ∫ t, lowKernel t y ∂lowFrequencyMeasure) μ :=
    (measure_lowKernel_product μ h₂).integral_prod_right
  have hB := measure_integrable_target μ
  have hsum : Integrable (fun y : ℝ≥0 =>
      (∫ t, lowKernel t y ∂lowFrequencyMeasure) + entropyTarget y) μ := hlo.add hB
  have hsub : Integrable (fun y : ℝ≥0 =>
      (∫ t, lowKernel t y ∂lowFrequencyMeasure) + entropyTarget y - 1) μ :=
    hsum.sub (integrable_const _)
  have hmul : Integrable (fun y : ℝ≥0 => entropyKernelConstant * (y : ℝ)) μ := h₁.const_mul _
  simp_rw [hsplit]
  rw [integral_sub hsub hmul, integral_sub hsum (integrable_const _), integral_add hlo hB,
    integral_const, integral_const_mul, smul_eq_mul, mul_one]

/-- The moment cancellation and entropy pairing of Lemma 3. The proof needs only
the spectral gap and a finite second absolute moment, both satisfied by its smooth witnesses. -/
theorem bessel_gap_entropy_pairing (σ : SignedMeasure ℝ≥0)
    (h₂ : Integrable (fun y : ℝ≥0 => (y : ℝ)^2) σ.totalVariation)
    (hgap : ∀ t ∈ Set.Icc (0 : ℝ) 1, witnessBesselTransform σ t = 0) :
    σ Set.univ = 0 ∧ witnessIntegral σ (fun y : ℝ≥0 => (y : ℝ)) = 0 ∧
      witnessIntegral σ (fun y : ℝ≥0 => (y : ℝ) * Real.log (y : ℝ)) =
        witnessIntegral σ (fun y => entropyTarget y) := by
  let μ := σ.toJordanDecomposition.posPart
  let ν := σ.toJordanDecomposition.negPart
  have hp₂ : Integrable (fun y : ℝ≥0 => (y : ℝ)^2) μ := h₂.mono_measure (Measure.le_add_right le_rfl)
  have hn₂ : Integrable (fun y : ℝ≥0 => (y : ℝ)^2) ν := h₂.mono_measure (Measure.le_add_left le_rfl)
  have hp := measure_integrable_first_moment μ hp₂
  have hn := measure_integrable_first_moment ν hn₂
  have hmass : σ Set.univ = 0 := by
    have hz := hgap 0 ⟨le_rfl, zero_le_one⟩
    rw [witnessBesselTransform, witnessIntegral] at hz
    have hzero (y : ℝ≥0) : besselKernel 0 y = 1 := by
      simp [besselKernel, (show 2 * Real.pi ≠ 0 by positivity)]
    simp_rw [hzero, integral_const, smul_eq_mul, mul_one] at hz
    simpa [σ.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ] using hz
  let m := witnessIntegral σ (fun y : ℝ≥0 => (y : ℝ))
  let C := (∫ y : ℝ≥0, (y : ℝ)^2 / 4 ∂μ) + ∫ y : ℝ≥0, (y : ℝ)^2 / 4 ∂ν
  have hC : 0 ≤ C := add_nonneg (integral_nonneg (fun _ => by positivity))
    (integral_nonneg (fun _ => by positivity))
  have hmoment : m = 0 := by
    by_contra hnzero
    have hmpos : 0 < |m| := abs_pos.mpr hnzero
    let t : ℝ := min 1 (|m| / (C + 1))
    have ht₀ : 0 < t := lt_min zero_lt_one (div_pos hmpos (by positivity))
    have ht₁ : t ≤ 1 := min_le_left _ _
    have htl : t ≤ |m| / (C + 1) := min_le_right _ _
    have hB : |witnessIntegral σ (lowKernel t)| ≤ C := by
      obtain ⟨hμ₀, hμ₁⟩ := measure_lowKernel_integral_bound μ hp₂ ht₀
      obtain ⟨hν₀, hν₁⟩ := measure_lowKernel_integral_bound ν hn₂ ht₀
      rw [abs_le]
      change -( _ + _) ≤ (∫ y, lowKernel t y ∂μ) - ∫ y, lowKernel t y ∂ν ∧
        (∫ y, lowKernel t y ∂μ) - ∫ y, lowKernel t y ∂ν ≤ _ + _
      have hμ := integral_nonneg (μ := μ) (fun y : ℝ≥0 => show 0 ≤ (y : ℝ)^2 / 4 by positivity)
      have hν := integral_nonneg (μ := ν) (fun y : ℝ≥0 => show 0 ≤ (y : ℝ)^2 / 4 by positivity)
      constructor <;> linarith
    rw [signed_lowKernel_slice σ t hp hn, hgap t ⟨ht₀.le, ht₁⟩, hmass, sub_zero, zero_add,
      abs_div, abs_mul, abs_of_pos ht₀, abs_of_nonneg (sq_nonneg t)] at hB
    change t * |m| / t ^ 2 ≤ C at hB
    have hcancel : t * |m| / t ^ 2 = |m| / t := by field_simp
    rw [hcancel] at hB
    have hBC : |m| ≤ C * t := (div_le_iff₀ ht₀).mp hB
    have hLt : t * (C + 1) ≤ |m| := by
      have := (le_div_iff₀ (by positivity : 0 < C + 1)).mp htl
      linarith
    nlinarith
  refine ⟨hmass, hmoment, ?_⟩
  have hzero :
      (∫ y, (∫ t, lowKernel t y ∂lowFrequencyMeasure) ∂μ) -
        (∫ y, (∫ t, lowKernel t y ∂lowFrequencyMeasure) ∂ν) = 0 := by
    rw [lowKernel_commute μ hp₂, lowKernel_commute ν hn₂]
    have hμ : Integrable (fun t => ∫ y, lowKernel t y ∂μ) lowFrequencyMeasure :=
      (measure_lowKernel_product μ hp₂).integral_prod_left
    have hν : Integrable (fun t => ∫ y, lowKernel t y ∂ν) lowFrequencyMeasure :=
      (measure_lowKernel_product ν hn₂).integral_prod_left
    rw [← integral_sub' hμ hν]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    change witnessIntegral σ (lowKernel t) = 0
    have hm0 : witnessIntegral σ (fun y : ℝ≥0 => (y : ℝ)) = 0 := hmoment
    rw [signed_lowKernel_slice σ t hp hn, hgap t ⟨ht.1.le, ht.2⟩, hmass, hm0]
    simp
  have hm' : (∫ y : ℝ≥0, (y : ℝ) ∂μ) - (∫ y : ℝ≥0, (y : ℝ) ∂ν) = 0 := hmoment
  have hmass' : μ.real Set.univ - ν.real Set.univ = 0 :=
    (σ.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ).symm.trans hmass
  change (∫ y : ℝ≥0, (y : ℝ) * Real.log (y : ℝ) ∂μ) -
      (∫ y : ℝ≥0, (y : ℝ) * Real.log (y : ℝ) ∂ν) =
    (∫ y, entropyTarget y ∂μ) - (∫ y, entropyTarget y ∂ν)
  rw [measure_entropy_pairing_decomposition μ hp₂ hp, measure_entropy_pairing_decomposition ν hn₂ hn]
  linear_combination hzero - hmass' - entropyKernelConstant * hm'


private theorem measure_bessel_transform_continuous (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Continuous (fun t : ℝ => ∫ y : ℝ≥0, besselKernel t y ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1 : ℝ))
  · exact Filter.Eventually.of_forall fun s => (measure_integrable_bessel μ s).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun s =>
      Filter.Eventually.of_forall fun y => besselKernel_abs_le_one s y
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun y =>
      (besselKernel_continuous.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- Finite signed measures have continuous Bessel transforms, so the endpoints in
the spectral annihilator condition follow from the open frequency interval. -/
theorem witnessBesselTransform_continuous (σ : SignedMeasure ℝ≥0) :
    Continuous (witnessBesselTransform σ) :=
  (measure_bessel_transform_continuous _).sub (measure_bessel_transform_continuous _)

theorem witness_gap_iff (σ : SignedMeasure ℝ≥0) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, witnessBesselTransform σ t = 0) ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, witnessBesselTransform σ t = 0 := by
  constructor
  · intro h t ht
    have hc : IsClosed {u | witnessBesselTransform σ u = 0} :=
      isClosed_eq (witnessBesselTransform_continuous _) continuous_const
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {u | witnessBesselTransform σ u = 0} := fun x hx => h x hx
    exact closure_minimal hsub hc (by rwa [closure_Ioo zero_ne_one])
  · exact fun h t ht => h t ⟨ht.1.le, ht.2.le⟩

set_option maxHeartbeats 500000 in
private theorem measure_entropyTarget_spectral (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    (∫ y : ℝ≥0, entropyTarget y ∂μ) =
      ∫ t in Set.Ioi (1 : ℝ), (∫ y : ℝ≥0, besselKernel t y ∂μ) * t ^ (-(2 : ℝ)) := by
  let κ := (volume : Measure ℝ).restrict (Set.Ioi 1)
  let f (p : ℝ × ℝ≥0) := besselKernel p.1 p.2 * p.1 ^ (-(2 : ℝ))
  have hi : Integrable (fun t : ℝ => t ^ (-(2 : ℝ))) κ :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hF : Integrable f (κ.prod μ) := by
    have hEmb : Continuous (fun p : ℝ × ℝ≥0 => (p.1, (p.2 : ℝ))) :=
      continuous_fst.prodMk (NNReal.continuous_coe.comp continuous_snd)
    have hJ : Measurable (fun p : ℝ × ℝ≥0 => besselKernel p.1 p.2) :=
      (besselKernel_continuous.comp hEmb).measurable
    have hb : Integrable (fun p : ℝ × ℝ≥0 => p.1 ^ (-(2 : ℝ))) (κ.prod μ) := hi.comp_fst μ
    refine hb.mono' (hJ.aestronglyMeasurable.mul hb.aestronglyMeasurable) ?_
    have ht : ∀ᵐ p : ℝ × ℝ≥0 ∂κ.prod μ, p.1 ∈ Set.Ioi (1 : ℝ) :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)).2 <| by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
        exact Filter.Eventually.of_forall fun _ => ht
    filter_upwards [ht] with p hp
    have hnonneg : 0 ≤ p.1 ^ (-(2 : ℝ)) := Real.rpow_nonneg (zero_lt_one.trans hp).le _
    change ‖besselKernel p.1 p.2 * p.1 ^ (-(2 : ℝ))‖ ≤ p.1 ^ (-(2 : ℝ))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hnonneg]
    exact mul_le_of_le_one_left hnonneg (besselKernel_abs_le_one p.1 p.2)
  have hr := (integral_prod_symm f hF).symm.trans (integral_prod f hF)
  change (∫ y : ℝ≥0, (∫ t, f (t, y) ∂κ) ∂μ) =
    ∫ t, (∫ y : ℝ≥0, besselKernel t y ∂μ) * t ^ (-(2 : ℝ)) ∂κ
  rw [hr]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  change (∫ y : ℝ≥0, besselKernel t y * t ^ (-(2 : ℝ)) ∂μ) =
    (∫ y : ℝ≥0, besselKernel t y ∂μ) * t ^ (-(2 : ℝ))
  exact integral_mul_const _ _

/-- The first equality in Lemma 8(2) holds for every finite signed measure, with
no moment or gap premise. -/
theorem witness_entropyTarget_spectral (σ : SignedMeasure ℝ≥0) :
    witnessIntegral σ (fun y => entropyTarget y) =
      ∫ t in Set.Ioi (1 : ℝ), witnessBesselTransform σ t * t ^ (-(2 : ℝ)) := by
  let μ := σ.toJordanDecomposition.posPart
  let ν := σ.toJordanDecomposition.negPart
  let κ := (volume : Measure ℝ).restrict (Set.Ioi 1)
  unfold witnessBesselTransform witnessIntegral
  rw [measure_entropyTarget_spectral μ, measure_entropyTarget_spectral ν]
  have hi : Integrable (fun t : ℝ => t ^ (-(2 : ℝ))) κ :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hin (m : Measure ℝ≥0) [IsFiniteMeasure m] :
      Integrable (fun t => (∫ y : ℝ≥0, besselKernel t y ∂m) * t ^ (-(2 : ℝ))) κ := by
    apply (hi.const_mul (m.real Set.univ)).mono'
      ((measure_bessel_transform_continuous m).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have hnonneg : 0 ≤ t ^ (-(2 : ℝ)) := Real.rpow_nonneg (zero_lt_one.trans ht).le _
    rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg hnonneg]
    apply mul_le_mul_of_nonneg_right _ hnonneg
    simpa using norm_integral_le_of_norm_le_const (μ := m) (C := (1 : ℝ))
      (Filter.Eventually.of_forall fun y : ℝ≥0 => show ‖besselKernel t y‖ ≤ 1 from besselKernel_abs_le_one t y)
  rw [← integral_sub (hin μ) (hin ν)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => (sub_mul _ _ _).symm

/-- The actual signed-measure Bessel transform is the angular average of its
cosine profile at the square-root spectral coordinate. -/
theorem witnessBesselTransform_cosineAngular (σ : SignedMeasure ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    witnessBesselTransform σ t = cosineAngularAverage (signedCosineProfile σ) (Real.sqrt t) := by
  have he (y : ℝ≥0) : besselKernel t y =
      (∫ θ in (0 : ℝ)..(2*Real.pi),
        Real.cos (2*Real.sqrt t*Real.sqrt (y : ℝ)*Real.cos θ)) / (2*Real.pi) := by
    simp only [besselKernel, Real.sqrt_mul ht, ← mul_assoc]
  simp only [witnessBesselTransform, witnessIntegral, he, signedCosineProfile_angular]

/-- Lemma 8(1), for the paper's actual signed-measure Bessel and cosine transforms. -/
theorem witnessBesselTransform_cosine_gap_iff (σ : SignedMeasure ℝ≥0) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, witnessBesselTransform σ t = 0) ↔
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, signedCosineProfile σ s = 0 := by
  have he :
      (∀ t ∈ Set.Icc (0 : ℝ) 1, witnessBesselTransform σ t = 0) ↔
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          cosineAngularAverage (signedCosineProfile σ) (Real.sqrt t) = 0 := by
    constructor <;> intro h t ht <;> simpa only [← witnessBesselTransform_cosineAngular σ ht.1] using h t ht
  exact he.trans (cosineAngularAverage_spectral_gap_iff
    (signedCosineProfile_continuous σ) (signedCosineProfile_even σ))

/-- Lemma 8(2), from the actual Bessel gap through the spectral Fubini identity
to the cosine tail. A finite signed witness needs no moment premise. -/
theorem witness_entropyTarget_cosine_tail (σ : SignedMeasure ℝ≥0)
    (hgap : ∀ t ∈ Set.Icc (0 : ℝ) 1, witnessBesselTransform σ t = 0) :
    witnessIntegral σ (fun y => entropyTarget y) =
      ∫ s in Set.Ioi (1 : ℝ), signedCosineProfile σ s * s ^ (-(3 : ℝ)) := by
  rw [witness_entropyTarget_spectral]
  calc
    _ = ∫ t in Set.Ioi (1 : ℝ), cosineAngularAverage (signedCosineProfile σ) (Real.sqrt t) *
        t ^ (-(2 : ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact congrArg (fun z => z * t ^ (-(2 : ℝ)))
        (witnessBesselTransform_cosineAngular σ (zero_lt_one.trans ht).le)
    _ = ∫ s in Set.Ioi (1 : ℝ), signedCosineProfile σ s * (s^3)⁻¹ :=
      cosineAngularAverage_spectral_tail (signedCosineProfile_continuous σ) (signedCosineProfile_even σ)
        (signedCosineProfile_bound σ) (fun s hs => (witnessBesselTransform_cosine_gap_iff σ).mp hgap s
          ⟨by linarith [hs.1],hs.2⟩)
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      dsimp only
      rw [Real.rpow_neg (zero_lt_one.trans hs).le, Real.rpow_ofNat]

/-- The actual span of Bessel kernels with frequencies strictly between zero and one. -/
noncomputable def subunitBesselSpan : Submodule ℝ (ZeroAtInftyContinuousMap ℝ≥0 ℝ) :=
  Submodule.span ℝ (Set.range fun t : Set.Ioo (0 : ℝ) 1 => besselKernel_c0 t.property.1)

/-- The explicit modulus for the Bessel kernel in the entropy coordinate. -/
theorem besselKernel_lipschitz_entropyCoordinate {t y z : ℝ}
    (ht : 0 ≤ t) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |besselKernel t y-besselKernel t z| ≤ t*|y-z| := by
  have h := angularBesselKernel_product_lipschitz (mul_nonneg ht hy) (mul_nonneg ht hz)
  change |besselKernel t y-besselKernel t z| ≤ |t*y-t*z| at h
  rwa [← mul_sub, abs_mul, abs_of_nonneg ht] at h

/-- The explicit modulus for the Bessel kernel in its spectral frequency. -/
theorem besselKernel_lipschitz_frequency {t u y : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hy : 0 ≤ y) :
    |besselKernel t y-besselKernel u y| ≤ y*|t-u| := by
  have he (x z : ℝ) : besselKernel x z = besselKernel z x := by
    simp [besselKernel, mul_comm x z]
  rw [he t y,he u y]
  exact besselKernel_lipschitz_entropyCoordinate hy ht hu

/-- Rational evaluation of the actual Bessel kernel, with an exact rational error bound. -/
theorem besselKernel_rational_certificate (t y : ℚ) (ht : 0 ≤ t) (hy : 0 ≤ y) {M : ℕ}
    (hM : 2*(t*y) ≤ ((M : ℚ)+1)^2) :
    |besselKernel (t : ℝ) (y : ℝ)-(besselRationalPartial (t*y) M : ℝ)| ≤
      (besselRationalRemainder (t*y) M : ℝ) := by
  have hz : 0 ≤ (t : ℝ)*(y : ℝ) := by exact_mod_cast mul_nonneg ht hy
  have he : (2*Real.sqrt ((t : ℝ)*(y : ℝ)))^2/4 = (t : ℝ)*(y : ℝ) := by
    rw [mul_pow,Real.sq_sqrt hz]
    ring
  unfold besselKernel
  rw [angularIntegral_eq_series, he]
  simpa only [Rat.cast_mul] using besselSeries_rational_truncation (mul_nonneg ht hy) hM

/-- The actual entropy target truncated at the finite cutoff `T`. -/
noncomputable def entropyTargetTruncated (T y : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..T, besselKernel t y*t ^ (-(2 : ℝ))

/-- The explicit uniform absolute truncation error in the rational-upper-bound procedure. -/
theorem entropyTargetTruncated_abs_error {T : ℝ} (hT : 1 ≤ T) (y : ℝ) :
    |entropyTarget y-entropyTargetTruncated T y| ≤ 1/T := by
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  let f (t : ℝ) := besselKernel t y*t ^ (-(2 : ℝ))
  have hfi := entropyTarget_integrand_integrable y
  have hsplit : entropyTarget y-entropyTargetTruncated T y = ∫ t in Set.Ioi T, f t := by
    unfold entropyTarget entropyTargetTruncated
    rw [intervalIntegral.integral_of_le hT, ← Set.Ioc_union_Ioi_eq_Ioi hT,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hfi.mono_set fun _ h => h.1) (hfi.mono_set (Set.Ioi_subset_Ioi hT)), add_sub_cancel_left]
  rw [hsplit, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT₀) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioi T) measurableSet_Ioi] with t ht
    have hp : 0 < t := hT₀.trans ht
    dsimp [f]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) (besselKernel_abs_le_one t y)
  · rw [integral_Ioi_rpow_of_lt (by norm_num) hT₀]
    norm_num
    rw [Real.rpow_neg hT₀.le, Real.rpow_one]

/-- The explicit `log T` modulus of the truncated integral on the entropy half-line. -/
theorem entropyTargetTruncated_lipschitz {T y z : ℝ} (hT : 1 ≤ T) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |entropyTargetTruncated T y-entropyTargetTruncated T z| ≤ Real.log T * |y-z| := by
  let f (t : ℝ) := besselKernel t y*t ^ (-(2 : ℝ))
  let g (t : ℝ) := besselKernel t z*t ^ (-(2 : ℝ))
  have hfi : IntervalIntegrable f volume 1 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact (entropyTarget_integrand_integrable y).mono_set fun _ h => h.1
  have hgi : IntervalIntegrable g volume 1 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact (entropyTarget_integrand_integrable z).mono_set fun _ h => h.1
  have hcont : ContinuousOn (fun t : ℝ => |y-z| * t⁻¹) (Set.Icc 1 T) := by
    have hc : ContinuousOn (fun t : ℝ => t) (Set.Icc 1 T) := continuousOn_id
    exact (hc.inv₀ (fun _ h => (zero_lt_one.trans_le h.1).ne')).const_mul _
  have hi : IntervalIntegrable (fun t : ℝ => |y-z| * t⁻¹) volume 1 T :=
    ContinuousOn.intervalIntegrable_of_Icc hT hcont
  have hcompare : (∫ t in (1 : ℝ)..T, |f t-g t|) ≤ ∫ t in (1 : ℝ)..T, |y-z| * t⁻¹ := by
    apply intervalIntegral.integral_mono_on hT (hfi.sub hgi).abs hi
    intro t ht
    have hp : 0 < t := zero_lt_one.trans_le ht.1
    change |f t-g t| ≤ _
    unfold f g
    rw [← sub_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
    calc
      _ ≤ (t*|y-z|)*t ^ (-(2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (besselKernel_lipschitz_entropyCoordinate hp.le hy hz)
          (Real.rpow_nonneg hp.le _)
      _ = _ := by
        rw [Real.rpow_neg hp.le,Real.rpow_ofNat]
        field_simp
  change |(∫ t in (1 : ℝ)..T, f t)-(∫ t in (1 : ℝ)..T, g t)| ≤ _
  rw [← intervalIntegral.integral_sub hfi hgi]
  refine (intervalIntegral.abs_integral_le_integral_abs hT).trans (hcompare.trans_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_inv (by
    rw [Set.uIcc_of_le hT]
    exact fun h => (by norm_num : ¬ (1 : ℝ) ≤ 0) h.1), div_one, mul_comm]

private theorem entropyTarget_integrand_lipschitz_frequency {t u y : ℝ}
    (ht : 1 ≤ t) (hu : 1 ≤ u) (hy : 0 ≤ y) :
    |besselKernel t y*t ^ (-(2 : ℝ))-besselKernel u y*u ^ (-(2 : ℝ))| ≤ (y+2)*|t-u| := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have ht' : t ^ (-(2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg ht₀.le,Real.rpow_ofNat,inv_le_one₀ (by positivity : 0 < t^2)]
    nlinarith
  have he : |t ^ (-(2 : ℝ))-u ^ (-(2 : ℝ))| ≤ 2*|t-u| := by
    rw [Real.rpow_neg ht₀.le,Real.rpow_neg hu₀.le,Real.rpow_ofNat,Real.rpow_ofNat,
      show (t^2)⁻¹-(u^2)⁻¹ = (u-t)*(u+t)/(t^2*u^2) by field_simp; ring,
      abs_div,abs_mul,abs_sub_comm u t,abs_of_nonneg (by positivity : 0 ≤ u+t),
      abs_of_nonneg (by positivity : 0 ≤ t^2*u^2)]
    have hnt : t ≤ t^2 := by nlinarith
    have hnu : u ≤ u^2 := by nlinarith
    have hu2 : 1 ≤ u^2 := by nlinarith
    have ht2 : 1 ≤ t^2 := by nlinarith
    have htprod := hnt.trans (le_mul_of_one_le_right (sq_nonneg t) hu2)
    have hupro := hnu.trans (le_mul_of_one_le_left (sq_nonneg u) ht2)
    calc
      _ = |t-u| * ((u+t)/(t^2*u^2)) := by ring
      _ ≤ |t-u| * 2 := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (by positivity)).2 (by linarith)) (abs_nonneg _)
      _ = _ := by ring
  have h := abs_add_le ((besselKernel t y-besselKernel u y)*t ^ (-(2 : ℝ)))
    (besselKernel u y*(t ^ (-(2 : ℝ))-u ^ (-(2 : ℝ))))
  rw [show (besselKernel t y-besselKernel u y)*t ^ (-(2 : ℝ)) +
      besselKernel u y*(t ^ (-(2 : ℝ))-u ^ (-(2 : ℝ))) =
      besselKernel t y*t ^ (-(2 : ℝ))-besselKernel u y*u ^ (-(2 : ℝ)) by ring,
    abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg ht₀.le _)] at h
  have h₁ := (mul_le_of_le_one_right (abs_nonneg (besselKernel t y-besselKernel u y)) ht').trans
    (besselKernel_lipschitz_frequency ht₀.le hu₀.le hy)
  have h₂ := (mul_le_of_le_one_left (abs_nonneg (t ^ (-(2 : ℝ))-u ^ (-(2 : ℝ))))
    (besselKernel_abs_le_one u y)).trans he
  have hh := h.trans (add_le_add h₁ h₂)
  exact hh.trans_eq (by ring)

/-- The rational approximation to the high-frequency entropy target. -/
def entropyTargetRationalQuadrature (T y : ℚ) (N M : ℕ) : ℚ :=
  let Δ := (T-1)/(N : ℚ)
  Δ * ∑ i ∈ Finset.range N,
    besselRationalPartial ((1+(i : ℚ)*Δ)*y) M/(1+(i : ℚ)*Δ)^2

/-- The actual target is enclosed by explicit truncation, mesh, and rational Bessel errors. -/
theorem entropyTarget_rational_certificate {T y : ℚ} (hT : 1 ≤ T) (hy : 0 ≤ y)
    {N M : ℕ} (hN : 0 < N) (hM : 2*(T*y) ≤ ((M : ℚ)+1)^2) :
    |entropyTarget (y : ℝ)-(entropyTargetRationalQuadrature T y N M : ℝ)| ≤
      (1/(T : ℝ)) + ((y : ℝ)+2)*((T : ℝ)-1)^2/(N : ℝ) +
        ((T : ℝ)-1)*(besselRationalRemainder (T*y) M : ℝ) := by
  let Δ : ℚ := (T-1)/(N : ℚ)
  let t (i : ℕ) : ℚ := 1+(i : ℚ)*Δ
  let f (u : ℝ) := besselKernel u (y : ℝ)*u ^ (-(2 : ℝ))
  have hΔ : 0 ≤ Δ := div_nonneg (sub_nonneg.mpr hT) (Nat.cast_nonneg _)
  have hT' : 1 ≤ (T : ℝ) := by exact_mod_cast hT
  have hy' : 0 ≤ (y : ℝ) := by exact_mod_cast hy
  have hnode (i : ℕ) (hi : i ≤ N) : (t i : ℚ) ∈ Set.Icc 1 T := by
    have hi' : (i : ℚ) ≤ (N : ℚ) := by exact_mod_cast hi
    have hh := mul_le_mul_of_nonneg_right hi' hΔ
    have he : (N : ℚ)*Δ = T-1 := by
      unfold Δ
      field_simp [show (N : ℚ) ≠ 0 by exact_mod_cast hN.ne']
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hΔ),by unfold t; linarith⟩
  have hf : ContinuousOn f (Set.Icc 1 (T : ℝ)) := by
    unfold f
    apply ((besselKernel_continuous.comp (continuous_id.prodMk continuous_const))).continuousOn.mul
    exact continuousOn_id.rpow_const (fun t ht => Or.inl (zero_lt_one.trans_le ht.1).ne')
  have hR := lipschitz_intervalIntegral_left_sum_error hT' (show 0 ≤ (y : ℝ)+2 by linarith) hN hf
    (fun u hu v hv => entropyTarget_integrand_lipschitz_frequency hu.1 hv.1 hy')
  let Q : ℝ := (Δ : ℝ) * ∑ i ∈ Finset.range N, f (t i : ℝ)
  have hsum : |entropyTargetTruncated (T : ℝ) (y : ℝ)-Q| ≤ ((y : ℝ)+2)*((T : ℝ)-1)^2/(N : ℝ) := by
    change |(∫ x in (1 : ℝ)..(T : ℝ), f x)-Q| ≤ _
    simpa [Q,t,Δ] using hR
  have hTerm (i : ℕ) (hi : i < N) :
      |f (t i : ℝ)-((besselRationalPartial (t i*y) M/(t i)^2 : ℚ) : ℝ)| ≤
        (besselRationalRemainder (T*y) M : ℝ) := by
    have hn := hnode i hi.le
    have hpos : 0 < (t i : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn.1)
    have hn' : (1 : ℝ) ≤ (t i : ℝ) := by exact_mod_cast hn.1
    have hq := besselKernel_rational_certificate (t i) y (zero_le_one.trans hn.1) hy
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn.2 hy) (by norm_num)).trans hM)
    have hrem : (besselRationalRemainder (t i*y) M : ℝ) ≤
        (besselRationalRemainder (T*y) M : ℝ) := by
      exact_mod_cast (show besselRationalRemainder (t i*y) M ≤ besselRationalRemainder (T*y) M from
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hn.1) hy)
            (mul_le_mul_of_nonneg_right hn.2 hy) _) (by norm_num)) (sq_nonneg _))
    have he : ((t i : ℝ)^2)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity : 0 < (t i : ℝ)^2)]
      nlinarith
    unfold f
    push_cast
    rw [Real.rpow_neg hpos.le,Real.rpow_ofNat,div_eq_mul_inv,← sub_mul,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((t i : ℝ)^2)⁻¹)]
    exact ((mul_le_of_le_one_right (abs_nonneg _) he).trans hq).trans hrem
  have he : |Q-(entropyTargetRationalQuadrature T y N M : ℝ)| ≤
      ((T : ℝ)-1)*(besselRationalRemainder (T*y) M : ℝ) := by
    unfold Q entropyTargetRationalQuadrature
    change |(Δ : ℝ)*∑ i ∈ Finset.range N, f (t i : ℝ) -
      ((Δ * ∑ i ∈ Finset.range N, besselRationalPartial (t i*y) M/(t i)^2 : ℚ) : ℝ)| ≤ _
    rw [Rat.cast_mul,Rat.cast_sum,← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (by exact_mod_cast hΔ)]
    have ht := (Finset.abs_sum_le_sum_abs (fun i =>
      f (t i : ℝ)-((besselRationalPartial (t i*y) M/(t i)^2 : ℚ) : ℝ)) (Finset.range N)).trans
      (Finset.sum_le_sum fun i hi => hTerm i (Finset.mem_range.mp hi))
    refine (mul_le_mul_of_nonneg_left ht (by exact_mod_cast hΔ)).trans_eq ?_
    simp [Δ]
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  have htail := entropyTargetTruncated_abs_error hT' (y : ℝ)
  have heq : entropyTarget (y : ℝ)-(entropyTargetRationalQuadrature T y N M : ℝ) =
      (entropyTarget (y : ℝ)-entropyTargetTruncated (T : ℝ) (y : ℝ)) +
      (entropyTargetTruncated (T : ℝ) (y : ℝ)-Q) +(Q-(entropyTargetRationalQuadrature T y N M : ℝ)) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add htail hsum)) he)

/-- Rational frequencies strictly below one supply the generators used by the effective procedure. -/
noncomputable def rationalSubunitBesselSpan :
    Submodule ℚ (ZeroAtInftyContinuousMap ℝ≥0 ℝ) :=
  Submodule.span ℚ (Set.range (fun q : {q : ℚ // (q : ℝ) ∈ Set.Ioo 0 1} =>
    besselKernel_c0 q.property.1))

/-- A single subunit Bessel generator has arbitrarily close rational-frequency generators in sup norm. -/
theorem besselKernel_c0_rational_approximation {t ε : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) (hε : 0 < ε) :
    ∃ q : {q : ℚ // (q : ℝ) ∈ Set.Ioo 0 1},
      ‖besselKernel_c0 q.property.1-besselKernel_c0 ht‖ < ε := by
  obtain ⟨q,hq₀,hq₁,hbound⟩ := exists_rational_dilation_uniform (besselKernel 1)
    (fun x y hx hy => by simpa using besselKernel_lipschitz_entropyCoordinate zero_le_one hx hy)
    (besselKernel_tendsto_zero zero_lt_one) ht ht₁ hε
  refine ⟨⟨q,hq₀,hq₁⟩,lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  change ‖(besselKernel_c0 hq₀-besselKernel_c0 ht).toBCF‖ ≤ ε/2
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).2
  intro y
  change ‖besselKernel (q : ℝ) y-besselKernel t y‖ ≤ ε/2
  have he (s : ℝ) : besselKernel s y = besselKernel 1 (s*y) := by simp [besselKernel]
  rw [Real.norm_eq_abs,he q,he t]
  exact hbound y y.property

/-- Rational finite Bessel combinations are dense in the actual subunit approximation space. -/
theorem subunitBesselSpan_subset_rational_closure :
    (subunitBesselSpan : Set (ZeroAtInftyContinuousMap ℝ≥0 ℝ)) ⊆
      closure (rationalSubunitBesselSpan : Set (ZeroAtInftyContinuousMap ℝ≥0 ℝ)) := by
  unfold subunitBesselSpan rationalSubunitBesselSpan
  apply real_span_subset_rat_span_closure
  rintro _ ⟨t,rfl⟩
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨q,hq⟩ := besselKernel_c0_rational_approximation t.property.1 t.property.2 hε
  refine ⟨besselKernel_c0 q.property.1, Submodule.subset_span ⟨q,rfl⟩, ?_⟩
  rw [dist_comm,dist_eq_norm]
  exact hq

/-- The paper's finite-budget approximation constant. -/
noncomputable def entropyApproximationConstant (a : ℝ) : ℝ :=
  sInf (Set.range fun h : subunitBesselSpan => momentNorm a (entropyTarget_c0 - h.val))

/-- The paper's infinite-budget approximation constant, using the supremum norm. -/
noncomputable def entropyUniformApproximationConstant : ℝ :=
  sInf (Set.range fun h : subunitBesselSpan => ‖(entropyTarget_c0 - h.val).toBCF‖)

/-- A continuous supporting functional, bounded by the actual moment-constrained seminorm,
attains the finite-budget approximation constant and annihilates the subunit Bessel span. -/
theorem exists_entropyApproximation_supportingFunctional {a : ℝ} (ha : 0 ≤ a) :
    ∃ L : ZeroAtInftyContinuousMap ℝ≥0 ℝ →L[ℝ] ℝ,
      (∀ h ∈ subunitBesselSpan, L h = 0) ∧
      (∀ g, |L g| ≤ momentNorm a g) ∧ L entropyTarget_c0 = entropyApproximationConstant a := by
  obtain ⟨L, hzero, hbound, hB⟩ :=
    exists_supportingFunctional (momentSeminorm ha) subunitBesselSpan entropyTarget_c0
  have hc (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) : ‖L g‖ ≤ 1 * ‖g‖ := by
    rw [Real.norm_eq_abs, one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact (hbound g).trans (momentNorm_le_uniform ha g)
  exact ⟨L.mkContinuous 1 hc, hzero, hbound, hB⟩

/-- The uniform approximation constant has the analogous exact supporting functional. -/
theorem exists_entropyUniformApproximation_supportingFunctional :
    ∃ L : ZeroAtInftyContinuousMap ℝ≥0 ℝ →L[ℝ] ℝ,
      (∀ h ∈ subunitBesselSpan, L h = 0) ∧
      (∀ g, |L g| ≤ ‖g.toBCF‖) ∧ L entropyTarget_c0 = entropyUniformApproximationConstant := by
  obtain ⟨L, hzero, hbound, hB⟩ :=
    exists_supportingFunctional (normSeminorm ℝ (ZeroAtInftyContinuousMap ℝ≥0 ℝ))
      subunitBesselSpan entropyTarget_c0
  have hc (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) : ‖L g‖ ≤ 1 * ‖g‖ := by
    simpa only [Real.norm_eq_abs, one_mul, coe_normSeminorm] using hbound g
  exact ⟨L.mkContinuous 1 hc, hzero, hbound, hB⟩

private theorem entropyApproximationValues_bdd {a : ℝ} (ha : 0 ≤ a) :
    BddBelow (Set.range fun h : subunitBesselSpan => momentNorm a (entropyTarget_c0 - h.val)) :=
  ⟨0, by rintro _ ⟨h,rfl⟩; exact momentNorm_nonneg ha _⟩

theorem entropyApproximationConstant_nonneg {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ entropyApproximationConstant a := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨h,rfl⟩
  exact momentNorm_nonneg ha _

private theorem entropyApproximationConstant_le_error {a : ℝ} (ha : 0 ≤ a)
    (h : subunitBesselSpan) : entropyApproximationConstant a ≤ momentNorm a (entropyTarget_c0 - h.val) :=
  csInf_le (entropyApproximationValues_bdd ha) ⟨h,rfl⟩

/-- Analytic completeness of the rational upper certificates in Proposition 1. -/
theorem exists_entropyApproximation_rational_affine {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ h : rationalSubunitBesselSpan, ∃ u v : ℚ, 0 < u ∧ 0 < v ∧
      (∀ y : ℝ≥0, |entropyTarget y-h.val y| < (u : ℝ)+(v : ℝ)*y) ∧
      (u : ℝ)+a*(v : ℝ) < entropyApproximationConstant a+ε := by
  have hε₀ : 0 < ε/3 := by positivity
  obtain ⟨_,⟨h,rfl⟩,hh⟩ := Real.lt_sInf_add_pos
    (Set.range_nonempty (fun g : subunitBesselSpan => momentNorm a (entropyTarget_c0-g.val))) hε₀
  change momentNorm a (entropyTarget_c0-h.val) < entropyApproximationConstant a+ε/3 at hh
  have hc := subunitBesselSpan_subset_rational_closure h.property
  obtain ⟨g,hg,hgn⟩ := Metric.mem_closure_iff.1 hc (ε/3) hε₀
  have hnorm : ‖(h.val-g).toBCF‖ < ε/3 := by
    rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, ← dist_eq_norm]
    exact hgn
  have hM : momentNorm a (entropyTarget_c0-g) < entropyApproximationConstant a+2*(ε/3) := by
    have ht := momentNorm_add_le ha.le (entropyTarget_c0-h.val) (h.val-g)
    rw [sub_add_sub_cancel] at ht
    have hg' := (momentNorm_le_uniform ha.le (h.val-g)).trans_lt hnorm
    linarith
  obtain ⟨u,v,hu,hv,hm,hupper⟩ :=
    exists_rational_strict_momentNorm_majorant ha hε₀ (entropyTarget_c0-g)
  exact ⟨⟨g,hg⟩,u,v,hu,hv,hm,by linarith⟩

theorem entropyApproximationConstant_le_one {a : ℝ} (ha : 0 ≤ a) :
    entropyApproximationConstant a ≤ 1 := by
  have h := entropyApproximationConstant_le_error ha 0
  have h' : entropyApproximationConstant a ≤ momentNorm a entropyTarget_c0 := by simpa using h
  refine h'.trans ((momentNorm_le_uniform ha _).trans ?_)
  apply (BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 1)).2
  intro y
  exact entropyTarget_abs_le_one y

/-- The finite-budget constants are monotone on nonnegative budgets. -/
theorem entropyApproximationConstant_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    entropyApproximationConstant a ≤ entropyApproximationConstant b := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨h,rfl⟩
  exact (entropyApproximationConstant_le_error ha h).trans (momentNorm_mono ha hab _)

/-- The exact two-budget inequality in Lemma 3 follows directly from the primal norm. -/
theorem entropyApproximationConstant_budget_scale {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (a/b) * entropyApproximationConstant b ≤ entropyApproximationConstant a := by
  have hb : 0 < b := ha.trans_le hab
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨h,rfl⟩
  exact (mul_le_mul_of_nonneg_left (entropyApproximationConstant_le_error hb.le h)
    (div_nonneg ha.le hb.le)).trans (momentNorm_budget_scale ha hab _)

/-- Every finite-budget constant is bounded by the exact uniform approximation constant. -/
theorem entropyApproximationConstant_le_uniform {a : ℝ} (ha : 0 ≤ a) :
    entropyApproximationConstant a ≤ entropyUniformApproximationConstant := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨h,rfl⟩
  exact (entropyApproximationConstant_le_error ha h).trans (momentNorm_le_uniform ha _)

private theorem entropyApproximationConstant_sub_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    entropyApproximationConstant b - entropyApproximationConstant a ≤ (b-a)/b := by
  have hb := ha.trans_le hab
  calc
    _ ≤ entropyApproximationConstant b - (a/b) * entropyApproximationConstant b :=
      sub_le_sub_left (entropyApproximationConstant_budget_scale ha hab) _
    _ = ((b-a)/b) * entropyApproximationConstant b := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (div_nonneg (sub_nonneg.mpr hab) hb.le)
      (entropyApproximationConstant_le_one hb.le)

/-- The continuity in the positive finite-budget range in Lemma 3. -/
theorem entropyApproximationConstant_continuousOn :
    ContinuousOn entropyApproximationConstant (Set.Ioi 0) := by
  intro a ha
  have ha' : 0 < a := ha
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let δ := ε*a
  have hδ : 0 < δ := mul_pos hε ha'
  refine ⟨δ,hδ,fun x hx hd => ?_⟩
  have hx' : 0 < x := hx
  rw [Real.dist_eq] at hd ⊢
  have hL : |x-a|/a < ε := (div_lt_iff₀ ha').2 hd
  by_cases hxa : x ≤ a
  · rw [abs_of_nonpos (sub_nonpos.mpr (entropyApproximationConstant_mono hx'.le hxa)),
      neg_sub]
    have h := entropyApproximationConstant_sub_bound hx' hxa
    rw [abs_of_nonpos (sub_nonpos.mpr hxa), neg_sub] at hL
    exact h.trans_lt hL
  · have hax : a ≤ x := le_of_lt (lt_of_not_ge hxa)
    rw [abs_of_nonneg (sub_nonneg.mpr (entropyApproximationConstant_mono ha'.le hax))]
    have h := entropyApproximationConstant_sub_bound ha' hax
    rw [abs_of_nonneg (sub_nonneg.mpr hax)] at hL
    exact (h.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hax) ha' hax)).trans_lt hL

private theorem besselKernel_right_zero (t : ℝ) : besselKernel t 0 = 1 := by
  simp [besselKernel, Real.pi_ne_zero]

/-- The actual primal approximation constant tends to zero as its moment budget tends to zero. -/
theorem entropyApproximationConstant_tendsto_zero :
    Tendsto entropyApproximationConstant (𝓝[Set.Ici 0] 0) (𝓝 0) := by
  let t : Set.Ioo (0 : ℝ) 1 := ⟨1/2, by norm_num⟩
  let k := besselKernel_c0 t.property.1
  have hk : k ∈ subunitBesselSpan := Submodule.subset_span ⟨t,rfl⟩
  have hzero : (entropyTarget_c0 - k) 0 = 0 := by
    change entropyTarget 0 - besselKernel (1/2) 0 = 0
    rw [entropyTarget_zero, besselKernel_right_zero, sub_self]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (momentNorm_tendsto_zero_of_eval_zero _ hzero) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact entropyApproximationConstant_nonneg ha
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact entropyApproximationConstant_le_error ha ⟨k,hk⟩

/-- The total variation measure of the finite signed spectral witness. -/
noncomputable def witnessVariation (σ : SignedMeasure ℝ≥0) : Measure ℝ≥0 :=
  σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart

/-- The two paper size bounds for a finite-budget signed measure. -/
def WitnessMomentBudget (a : ℝ) (σ : SignedMeasure ℝ≥0) : Prop :=
  witnessVariation σ Set.univ ≤ 1 ∧
  Integrable (fun y : ℝ≥0 => (y : ℝ)) (witnessVariation σ) ∧
  (∫ y : ℝ≥0, (y : ℝ) ∂witnessVariation σ) ≤ a

private theorem witnessVariation_finite (σ : SignedMeasure ℝ≥0) :
    IsFiniteMeasure (witnessVariation σ) := by
  unfold witnessVariation
  infer_instance

private theorem c0_integrable_for_finite (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ)
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : Integrable (fun y => g y) μ :=
  BoundedContinuousFunction.integrable μ g.toBCF

private theorem witnessIntegral_le_abs_variation (σ : SignedMeasure ℝ≥0)
    (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) :
    witnessIntegral σ g ≤ ∫ y, |g y| ∂witnessVariation σ := by
  let J := σ.toJordanDecomposition
  have hp := c0_integrable_for_finite g J.posPart
  have hn := c0_integrable_for_finite g J.negPart
  change (∫ y, g y ∂J.posPart) - (∫ y, g y ∂J.negPart) ≤ ∫ y, |g y| ∂(J.posPart + J.negPart)
  rw [integral_add_measure hp.abs hn.abs]
  have h₁ : (∫ y, g y ∂J.posPart) ≤ ∫ y, |g y| ∂J.posPart :=
    integral_mono hp hp.abs fun y => le_abs_self _
  have h₂ : (∫ y, -(g y) ∂J.negPart) ≤ ∫ y, |g y| ∂J.negPart :=
    integral_mono hn.neg hn.abs fun y => neg_le_abs _
  rw [integral_neg] at h₂
  linarith

/-- Filling the unused variation mass at zero proves the signed-measure bound on the norm. -/
theorem witnessIntegral_le_momentNorm {a : ℝ} (σ : SignedMeasure ℝ≥0)
    (hσ : WitnessMomentBudget a σ) (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) :
    witnessIntegral σ g ≤ momentNorm a g := by
  let ν := witnessVariation σ
  letI : IsFiniteMeasure ν := witnessVariation_finite σ
  let c : ℝ≥0∞ := 1 - ν Set.univ
  let Q : Measure ℝ≥0 := c • Measure.dirac 0
  have hc : c ≠ ∞ := ne_of_lt ((tsub_le_self : c ≤ 1).trans_lt ENNReal.one_lt_top)
  have hmQ : Integrable (fun y : ℝ≥0 => (y : ℝ)) Q :=
    (integrable_dirac (by simp)).smul_measure hc
  have hmean : (∫ y : ℝ≥0, (y : ℝ) ∂(ν + Q)) ≤ a := by
    rw [integral_add_measure hσ.2.1 hmQ]
    have hz : (∫ y : ℝ≥0, (y : ℝ) ∂Q) = 0 := by simp [Q, integral_smul_measure]
    rw [hz, add_zero]
    exact hσ.2.2
  have hp : IsProbabilityMeasure (ν + Q) := ⟨by
    simp only [Q, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, c]
    exact add_tsub_cancel_of_le hσ.1⟩
  let P : MomentBudget a := ⟨ν+Q,hp,hσ.2.1.add_measure hmQ,hmean⟩
  have hv := (c0_integrable_for_finite g ν).abs
  have hQ : Integrable (fun y : ℝ≥0 => |g y|) Q := (integrable_dirac (by simp)).smul_measure hc
  have hcompare : (∫ y, |g y| ∂ν) ≤ ∫ y, |g y| ∂P.law := by
    change _ ≤ ∫ y, |g y| ∂(ν+Q)
    rw [integral_add_measure hv hQ]
    exact le_add_of_nonneg_right (integral_nonneg fun y => abs_nonneg _)
  exact (witnessIntegral_le_abs_variation σ g).trans (hcompare.trans (integral_abs_le_momentNorm P g))

/-- Splitting a probability law by the sign of the function gives an actual signed
measure attaining that law's absolute-value expectation. -/
theorem exists_signed_witness_of_momentLaw {a : ℝ} (P : MomentBudget a)
    (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) :
    ∃ σ : SignedMeasure ℝ≥0, WitnessMomentBudget a σ ∧ witnessIntegral σ g = ∫ y, |g y| ∂P.law := by
  letI := P.probability
  let s : Set ℝ≥0 := {y | 0 ≤ g y}
  have hs : MeasurableSet s := measurableSet_le measurable_const g.continuous.measurable
  let J : JordanDecomposition ℝ≥0 :=
    ⟨P.law.restrict s, P.law.restrict sᶜ, ⟨sᶜ, hs.compl, by
      simp [Measure.restrict_apply, hs.compl], by
      simp [Measure.restrict_apply, hs]⟩⟩
  let σ := J.toSignedMeasure
  have hJ : σ.toJordanDecomposition = J := J.toJordanDecomposition_toSignedMeasure
  have hvar : witnessVariation σ = P.law := by
    unfold witnessVariation
    rw [hJ]
    exact Measure.restrict_add_restrict_compl hs
  refine ⟨σ, ⟨by simp [hvar], by simpa [hvar] using P.integrable,
    by simpa [hvar] using P.mean_le⟩, ?_⟩
  have hp := (c0_integrable_for_finite g J.posPart).abs
  have hn := (c0_integrable_for_finite g J.negPart).abs
  have hsplit := integral_add_measure hp hn
  have hparts : witnessVariation σ = J.posPart + J.negPart := by rw [witnessVariation,hJ]
  rw [← hparts, hvar] at hsplit
  rw [hsplit, witnessIntegral, hJ]
  have hpos : (∫ y, |g y| ∂J.posPart) = ∫ y, g y ∂J.posPart := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hs (μ := P.law)] with y hy
    exact abs_of_nonneg hy
  have hneg : (∫ y, |g y| ∂J.negPart) = -(∫ y, g y ∂J.negPart) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hs.compl (μ := P.law)] with y hy
    exact abs_of_nonpos (le_of_not_ge hy)
  rw [hpos, hneg, sub_eq_add_neg]

/-- The exact signed-measure support-function description used in Proposition 2. -/
theorem momentNorm_eq_signed_sup {a : ℝ} (ha : 0 ≤ a) (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) :
    momentNorm a g = sSup {v : ℝ | ∃ σ : SignedMeasure ℝ≥0,
      WitnessMomentBudget a σ ∧ witnessIntegral σ g = v} := by
  let S := {v : ℝ | ∃ σ : SignedMeasure ℝ≥0, WitnessMomentBudget a σ ∧ witnessIntegral σ g = v}
  have hσ₀ : WitnessMomentBudget a (0 : SignedMeasure ℝ≥0) := by
    simp [WitnessMomentBudget, witnessVariation, SignedMeasure.toJordanDecomposition_zero, ha]
  have hS : S.Nonempty := ⟨_, 0, hσ₀, rfl⟩
  have hupper (v : ℝ) (hv : v ∈ S) : v ≤ momentNorm a g := by
    obtain ⟨σ,hσ,hv⟩ := hv
    rw [← hv]
    exact witnessIntegral_le_momentNorm σ hσ g
  have hB : BddAbove S := ⟨_, hupper⟩
  refine le_antisymm ?_ (csSup_le hS hupper)
  apply momentNorm_le_of_integrals ha
  intro P
  obtain ⟨σ,hσ,he⟩ := exists_signed_witness_of_momentLaw P g
  exact le_csSup hB ⟨σ,hσ,he⟩

private noncomputable def witnessLinearOnC0 (σ : SignedMeasure ℝ≥0) :
    ZeroAtInftyContinuousMap ℝ≥0 ℝ →ₗ[ℝ] ℝ where
  toFun g := witnessIntegral σ g
  map_add' g h := by
    unfold witnessIntegral
    change (∫ y, g y + h y ∂σ.toJordanDecomposition.posPart) -
        (∫ y, g y + h y ∂σ.toJordanDecomposition.negPart) = _
    rw [integral_add (c0_integrable_for_finite g _)
        (c0_integrable_for_finite h _),
      integral_add (c0_integrable_for_finite g _)
        (c0_integrable_for_finite h _)]
    ring
  map_smul' c g := by
    unfold witnessIntegral
    change (∫ y, c*g y ∂σ.toJordanDecomposition.posPart) -
        (∫ y, c*g y ∂σ.toJordanDecomposition.negPart) = c * _
    simp only [integral_const_mul, mul_sub]

/-- Every admissible gap witness gives a lower bound for the primal approximation
constant, the weak-duality direction of Proposition 2. -/
theorem witnessEntropyTarget_le_approximationConstant {a : ℝ} (ha : 0 ≤ a)
    (σ : SignedMeasure ℝ≥0) (hσ : WitnessMomentBudget a σ)
    (hgap : ∀ t ∈ Set.Icc (0 : ℝ) 1, witnessBesselTransform σ t = 0) :
    witnessIntegral σ entropyTarget_c0 ≤ entropyApproximationConstant a := by
  let L := witnessLinearOnC0 σ
  have hspan : subunitBesselSpan ≤ L.ker := by
    apply Submodule.span_le.mpr
    intro g hg
    obtain ⟨t,rfl⟩ := hg
    change witnessBesselTransform σ t.val = 0
    exact hgap t ⟨t.property.1.le,t.property.2.le⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨h,rfl⟩
  have hvan : L h.val = 0 := hspan h.property
  have he : L (entropyTarget_c0 - h.val) = L entropyTarget_c0 := by rw [map_sub, hvan, sub_zero]
  change L entropyTarget_c0 ≤ momentNorm a (entropyTarget_c0 - h.val)
  rw [← he]
  exact witnessIntegral_le_momentNorm σ hσ (entropyTarget_c0 - h.val)

/-- Continuous signed tests bounded by one identify the variation mass bound. -/
theorem witnessVariation_mass_le_one_of_tests (σ : SignedMeasure ℝ≥0)
    (h : ∀ g : ZeroAtInftyContinuousMap ℝ≥0 ℝ, (∀ y, |g y| ≤ 1) →
      witnessIntegral σ g ≤ 1) : witnessVariation σ Set.univ ≤ 1 := by
  let J := σ.toJordanDecomposition
  have hv := envelopeIntegral_le_of_signedTests J.posPart J.negPart J.mutuallySingular
    (fun _ => 1) continuous_const (fun _ => zero_le_one) (fun _ => le_rfl) h
  letI := witnessVariation_finite σ
  change (∫ _ : ℝ≥0, (1 : ℝ) ∂witnessVariation σ) ≤ 1 at hv
  rw [integral_const, smul_eq_mul, mul_one, Measure.real_def] at hv
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mp
    (by simpa only [ENNReal.toReal_one] using hv)

/-- Domination by the actual moment norm implies both signed witness budgets. -/
theorem witnessMomentBudget_of_momentNorm_tests {a : ℝ} (ha : 0 ≤ a) (σ : SignedMeasure ℝ≥0)
    (h : ∀ g : ZeroAtInftyContinuousMap ℝ≥0 ℝ, witnessIntegral σ g ≤ momentNorm a g) :
    WitnessMomentBudget a σ := by
  have hmass := witnessVariation_mass_le_one_of_tests σ (fun g hg =>
    (h g).trans ((momentNorm_le_uniform ha g).trans
      ((BoundedContinuousFunction.norm_le zero_le_one).2 hg)))
  refine ⟨hmass, ?_⟩
  letI := witnessVariation_finite σ
  apply firstMoment_le_of_truncations (witnessVariation σ) ha
  intro n
  let J := σ.toJordanDecomposition
  let w (y : ℝ≥0) : ℝ := min (y : ℝ) (n : ℝ)
  exact envelopeIntegral_le_of_signedTests J.posPart J.negPart J.mutuallySingular w
    (NNReal.continuous_coe.min continuous_const)
    (fun y => le_min y.property (Nat.cast_nonneg n)) (fun _ => min_le_right _ _)
    (fun g hg => (h g).trans (by
      simpa only [zero_add, one_mul] using
        (momentNorm_le_of_affine ha (b := 0) zero_le_one g
          (fun y => by simpa only [zero_add, one_mul] using (hg y).trans (min_le_left _ _)))))

private theorem witnessIntegral_le_uniform_of_mass (σ : SignedMeasure ℝ≥0)
    (hσ : witnessVariation σ Set.univ ≤ 1) (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) :
    witnessIntegral σ g ≤ ‖g.toBCF‖ := by
  letI := witnessVariation_finite σ
  have hμ : (witnessVariation σ).real Set.univ ≤ 1 := by
    simpa only [Measure.real_def, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top hσ
  calc
    _ ≤ ∫ y, |g y| ∂witnessVariation σ := witnessIntegral_le_abs_variation σ g
    _ ≤ ∫ _ : ℝ≥0, ‖g.toBCF‖ ∂witnessVariation σ := integral_mono
      (c0_integrable_for_finite g _).abs (integrable_const _)
      (BoundedContinuousFunction.norm_coe_le_norm g.toBCF)
    _ ≤ _ := by
      rw [integral_const, smul_eq_mul]
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right hμ (norm_nonneg g.toBCF))

private theorem witnessEntropyTarget_le_uniformApproximationConstant
    (σ : SignedMeasure ℝ≥0) (hσ : witnessVariation σ Set.univ ≤ 1)
    (hgap : ∀ t ∈ Set.Icc (0 : ℝ) 1, witnessBesselTransform σ t = 0) :
    witnessIntegral σ entropyTarget_c0 ≤ entropyUniformApproximationConstant := by
  let L := witnessLinearOnC0 σ
  have hspan : subunitBesselSpan ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    change witnessBesselTransform σ t.val = 0
    exact hgap t ⟨t.property.1.le, t.property.2.le⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨g, rfl⟩
  have hg : L (entropyTarget_c0 - g.val) = L entropyTarget_c0 := by
    rw [map_sub, show L g.val = 0 from hspan g.property, sub_zero]
  change L entropyTarget_c0 ≤ _
  rw [← hg]
  exact witnessIntegral_le_uniform_of_mass σ hσ _

private theorem witness_gap_of_representation
    {L : ZeroAtInftyContinuousMap ℝ≥0 ℝ →L[ℝ] ℝ}
    (hL : ∀ g ∈ subunitBesselSpan, L g = 0) (σ : SignedMeasure ℝ≥0)
    (hσ : ∀ g : ZeroAtInftyContinuousMap ℝ≥0 ℝ, L g = witnessIntegral σ g) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, witnessBesselTransform σ t = 0 := by
  apply (witness_gap_iff σ).mp
  intro t ht
  let k := besselKernel_c0 ht.1
  have hk : k ∈ subunitBesselSpan := Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩
  change witnessIntegral σ k = 0
  rw [← hσ k, hL k hk]

/-- The exact finite-budget dual in Proposition 2. -/
theorem entropyApproximationConstant_eq_signed_sup
    {a : ℝ} (ha : 0 ≤ a) :
    entropyApproximationConstant a = sSup
      {v : ℝ | ∃ σ : SignedMeasure ℝ≥0, WitnessMomentBudget a σ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, witnessBesselTransform σ t = 0) ∧
        v = witnessIntegral σ entropyTarget_c0} := by
  obtain ⟨L, hvan, hnorm, htarget⟩ := exists_entropyApproximation_supportingFunctional ha
  obtain ⟨σ, hσ⟩ := exists_signedRiesz_zeroAtInfty L
  change ∀ g : ZeroAtInftyContinuousMap ℝ≥0 ℝ, L g = witnessIntegral σ g at hσ
  have hbudget := witnessMomentBudget_of_momentNorm_tests ha σ (fun g => by
    rw [← hσ]
    exact (le_abs_self _).trans (hnorm g))
  have hgap := witness_gap_of_representation hvan σ hσ
  have hupper : ∀ v ∈ {v : ℝ | ∃ τ : SignedMeasure ℝ≥0, WitnessMomentBudget a τ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, witnessBesselTransform τ t = 0) ∧
      v = witnessIntegral τ entropyTarget_c0}, v ≤ entropyApproximationConstant a := by
    rintro _ ⟨τ, hτ, hτgap, rfl⟩
    exact witnessEntropyTarget_le_approximationConstant ha τ hτ hτgap
  exact le_antisymm (le_csSup ⟨_, hupper⟩ ⟨σ, hbudget, hgap, htarget.symm.trans (hσ _)⟩)
    (csSup_le ⟨_, σ, hbudget, hgap, rfl⟩ hupper)

/-- The exact infinite-budget dual in Proposition 2 with no moment constraint. -/
theorem entropyUniformApproximationConstant_eq_signed_sup :
    entropyUniformApproximationConstant = sSup
      {v : ℝ | ∃ σ : SignedMeasure ℝ≥0, witnessVariation σ Set.univ ≤ 1 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, witnessBesselTransform σ t = 0) ∧
        v = witnessIntegral σ entropyTarget_c0} := by
  obtain ⟨L, hvan, hnorm, htarget⟩ := exists_entropyUniformApproximation_supportingFunctional
  obtain ⟨σ, hσ⟩ := exists_signedRiesz_zeroAtInfty L
  change ∀ g : ZeroAtInftyContinuousMap ℝ≥0 ℝ, L g = witnessIntegral σ g at hσ
  have hmass := witnessVariation_mass_le_one_of_tests σ (fun g hg => by
    rw [← hσ]
    exact (le_abs_self _).trans ((hnorm g).trans ((BoundedContinuousFunction.norm_le zero_le_one).2 hg)))
  have hgap := witness_gap_of_representation hvan σ hσ
  have hupper : ∀ v ∈ {v : ℝ | ∃ τ : SignedMeasure ℝ≥0, witnessVariation τ Set.univ ≤ 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, witnessBesselTransform τ t = 0) ∧
      v = witnessIntegral τ entropyTarget_c0}, v ≤ entropyUniformApproximationConstant := by
    rintro _ ⟨τ, hτ, hτgap, rfl⟩
    exact witnessEntropyTarget_le_uniformApproximationConstant τ hτ hτgap
  exact le_antisymm (le_csSup ⟨_, hupper⟩ ⟨σ, hmass, hgap, htarget.symm.trans (hσ _)⟩)
    (csSup_le ⟨_, σ, hmass, hgap, rfl⟩ hupper)

/-- At cutoff one, the real-line cosine objectives are exactly the objectives
of the signed Bessel dual on the entropy scale. -/
theorem realCosineGapValues_one_eq_signed :
    realCosineGapValues 1 =
      {v : ℝ | ∃ σ : SignedMeasure ℝ≥0, witnessVariation σ Set.univ ≤ 1 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, witnessBesselTransform σ t = 0) ∧
        v = witnessIntegral σ entropyTarget_c0} := by
  have hobj (σ : SignedMeasure ℝ≥0)
      (hgap : ∀ t ∈ Set.Icc (0 : ℝ) 1, witnessBesselTransform σ t = 0) :
      realCosineTail (signedRadiusMeasure σ) 1 = witnessIntegral σ entropyTarget_c0 := by
    unfold realCosineTail
    simp only [realSignedCosineTransform_radius]
    exact (witness_entropyTarget_cosine_tail σ hgap).symm
  ext v
  constructor
  · rintro ⟨ν,heven,hnorm,hgap,hv⟩
    let σ : SignedMeasure ℝ≥0 := ν.map entropyRadiusSquared
    have hν : signedRadiusMeasure σ = ν := signedRadiusMeasure_map_inverse ν heven
    have hn : witnessVariation σ Set.univ ≤ 1 := by
      change σ.totalVariation Set.univ ≤ 1
      rw [← signedRadiusMeasure_totalVariation σ, hν]
      exact hnorm
    have hσgap := (witnessBesselTransform_cosine_gap_iff σ).mpr (fun s hs => by
      rw [← realSignedCosineTransform_radius, hν]
      exact hgap s hs)
    exact ⟨σ,hn,hσgap,hv.symm.trans ((congrArg (fun ν => realCosineTail ν 1) hν.symm).trans
      (hobj σ hσgap))⟩
  · rintro ⟨σ,hnorm,hgap,hv⟩
    refine ⟨signedRadiusMeasure σ, signedRadiusMeasure_even σ, ?_, ?_, (hobj σ hgap).trans hv.symm⟩
    · rw [signedRadiusMeasure_totalVariation]
      exact hnorm
    · intro s hs
      rw [realSignedCosineTransform_radius]
      exact (witnessBesselTransform_cosine_gap_iff σ).mp hgap s hs

/-- Lemma 8(3), including signed radius correspondence and exact scaling. -/
theorem entropyUniformApproximationConstant_cosine_gap_scaled
    {D : ℝ} (hD : 0 < D) :
    entropyUniformApproximationConstant / D^2 = sSup (realCosineGapValues D) := by
  have hbdd : BddAbove (realCosineGapValues 1) := by
    rw [realCosineGapValues_one_eq_signed]
    refine ⟨entropyUniformApproximationConstant, ?_⟩
    rintro _ ⟨σ,hnorm,hgap,rfl⟩
    exact witnessEntropyTarget_le_uniformApproximationConstant σ hnorm hgap
  rw [realCosineGapValues_sSup_scale hD hbdd, realCosineGapValues_one_eq_signed,
    ← entropyUniformApproximationConstant_eq_signed_sup]

/-- The exact upper inequality of Theorem 2 for the actual entropy constant
and degree-constrained polynomial approximation error. -/
theorem entropyUniformApproximationConstant_le_bernstein {d : ℕ} (hd : 1 ≤ d) :
    entropyUniformApproximationConstant ≤
      ((d : ℝ)+1)^2*bernsteinBestPolynomialError d+1/(2*(d : ℝ)*((d : ℝ)+2)) := by
  let D := ((d : ℝ)+1)/(d : ℝ)
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hD : 0 < D := by unfold D; positivity
  have he : entropyUniformApproximationConstant/D^2 ≤
      (d : ℝ)^2*bernsteinBestPolynomialError d + (d : ℝ)/(2*((d : ℝ)+1)^2*((d : ℝ)+2)) := by
    rw [entropyUniformApproximationConstant_cosine_gap_scaled hD]
    refine csSup_le (realCosineGapValues_nonempty D) ?_
    rintro _ ⟨ν,_,hnorm,hgap,rfl⟩
    refine bernsteinCosineTail_le ν hnorm hd ?_
    intro s hs
    exact hgap s (by simpa only [D, neg_div] using hs)
  calc
    _ ≤ D^2*((d : ℝ)^2*bernsteinBestPolynomialError d +
        (d : ℝ)/(2*((d : ℝ)+1)^2*((d : ℝ)+2))) := by
      rw [mul_comm (D^2)]
      exact (div_le_iff₀ (sq_pos_of_pos hD)).1 he
    _ = _ := by
      dsimp only [D]
      field_simp [hd0.ne', (show (d : ℝ)+1 ≠ 0 by positivity), (show (d : ℝ)+2 ≠ 0 by positivity)]

/-- The exact lower finite-degree inequality, by periodizing an attaining compact dual pair. -/
theorem bernstein_le_entropyUniformApproximationConstant {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ)^2*bernsteinBestPolynomialError d ≤ entropyUniformApproximationConstant := by
  obtain ⟨μ,ν,hμ,hν,hm,hpoly,hE⟩ := exists_bernsteinPolynomial_dual_pair d
  letI := hμ
  letI := hν
  have hz (k : ℤ) (hk : k.natAbs ≤ d) : bernsteinCosineMoment μ k = bernsteinCosineMoment ν k :=
    bernstein_dual_cosine_moment_zero μ ν hpoly k hk
  let σ := bernsteinPeriodizedSigned (d : ℝ) μ ν
  let τ := signedRadiusMeasure σ
  have hv : τ.totalVariation Set.univ ≤ 1 := by
    change (signedRadiusMeasure σ).totalVariation Set.univ ≤ 1
    rw [signedRadiusMeasure_totalVariation]
    exact (bernsteinPeriodizedSigned_variation (d : ℝ) μ ν).trans hm
  have hτgap : ∀ s ∈ Set.Icc (-1 : ℝ) 1, realSignedCosineTransform τ s = 0 :=
    bernsteinPeriodizedSigned_gap μ ν hz
  have hobj : realCosineTail τ 1 = (d : ℝ)^2*bernsteinBestPolynomialError d := by
    change realCosineTail (signedRadiusMeasure (bernsteinPeriodizedSigned (d : ℝ) μ ν)) 1 = _
    rw [bernsteinPeriodizedSigned_tail hd μ ν hm hz,
      ← bernstein_entropy_cosine_moment_tail μ ν hd hz, hE]
  have hdual : entropyUniformApproximationConstant = sSup (realCosineGapValues 1) := by
    simpa using entropyUniformApproximationConstant_cosine_gap_scaled (D := 1) zero_lt_one
  have hb : BddAbove (realCosineGapValues 1) := by
    rw [realCosineGapValues_one_eq_signed]
    refine ⟨entropyUniformApproximationConstant, ?_⟩
    rintro _ ⟨σ',hnorm,hgap,rfl⟩
    exact witnessEntropyTarget_le_uniformApproximationConstant σ' hnorm hgap
  rw [hdual]
  exact le_csSup hb ⟨τ,signedRadiusMeasure_even σ,hv,hτgap,hobj⟩

/-- Theorem 2, the two-sided nonasymptotic Bernstein sandwich for the actual entropy problem. -/
theorem entropyBernstein_sandwich {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ)^2*bernsteinBestPolynomialError d ≤ entropyUniformApproximationConstant ∧
    entropyUniformApproximationConstant ≤
      ((d : ℝ)+1)^2*bernsteinBestPolynomialError d+1/(2*(d : ℝ)*((d : ℝ)+2)) :=
  ⟨bernstein_le_entropyUniformApproximationConstant hd, entropyUniformApproximationConstant_le_bernstein hd⟩

/-- Theorem 2, convergence of the scaled degree error to the actual infinite-budget constant. -/
theorem entropyBernstein_tendsto :
    Tendsto (fun d : ℕ => (d : ℝ)^2*bernsteinBestPolynomialError d) atTop
      (𝓝 entropyUniformApproximationConstant) :=
  tendsto_of_bernstein_sandwich _ _ (fun _ => entropyBernstein_sandwich)

/-- Actual unit-gap cosine objective values with the finite squared-radius moment budget. -/
def realCosineGapBudgetValues (a : ℝ) : Set ℝ :=
  {v | ∃ ν : SignedMeasure ℝ,
    ν.map (fun r => -r) = ν ∧ ν.totalVariation Set.univ ≤ 1 ∧
    Integrable (fun r : ℝ => r^2) ν.totalVariation ∧
    (∫ r : ℝ, r^2 ∂ν.totalVariation) ≤ 4*a ∧
    (∀ s ∈ Set.Icc (-1 : ℝ) 1, realSignedCosineTransform ν s = 0) ∧
    v = realCosineTail ν 1}

/-- The exact finite-budget cosine dual in the lower-bound procedure of Proposition 1. -/
theorem entropyApproximationConstant_eq_cosine_gap_budget_sup {a : ℝ} (ha : 0 ≤ a) :
    entropyApproximationConstant a = sSup (realCosineGapBudgetValues a) := by
  rw [entropyApproximationConstant_eq_signed_sup ha]
  congr 1
  have hobj (σ : SignedMeasure ℝ≥0)
      (hgap : ∀ t ∈ Set.Icc (0 : ℝ) 1, witnessBesselTransform σ t = 0) :
      realCosineTail (signedRadiusMeasure σ) 1 = witnessIntegral σ entropyTarget_c0 := by
    unfold realCosineTail
    simp only [realSignedCosineTransform_radius]
    exact (witness_entropyTarget_cosine_tail σ hgap).symm
  ext v
  constructor
  · rintro ⟨σ,⟨hnorm,hint,hmom⟩,hgap,rfl⟩
    refine ⟨signedRadiusMeasure σ, signedRadiusMeasure_even σ, ?_, ?_, ?_, ?_, (hobj σ hgap).symm⟩
    · rw [signedRadiusMeasure_totalVariation]
      exact hnorm
    · exact (signedRadiusMeasure_integrable_sq_iff σ).2 hint
    · rw [signedRadiusMeasure_sq_moment]
      exact mul_le_mul_of_nonneg_left hmom (by norm_num)
    · intro s hs
      rw [realSignedCosineTransform_radius]
      exact (witnessBesselTransform_cosine_gap_iff σ).1 hgap s hs
  · rintro ⟨ν,heven,hnorm,hint,hmom,hgap,rfl⟩
    let σ : SignedMeasure ℝ≥0 := ν.map entropyRadiusSquared
    have hν : signedRadiusMeasure σ = ν := signedRadiusMeasure_map_inverse ν heven
    have hσgap : ∀ t ∈ Set.Icc (0 : ℝ) 1, witnessBesselTransform σ t = 0 := by
      apply (witnessBesselTransform_cosine_gap_iff σ).2
      intro s hs
      rw [← realSignedCosineTransform_radius, hν]
      exact hgap s hs
    refine ⟨σ,⟨?_,?_,?_⟩,hσgap,?_⟩
    · change σ.totalVariation Set.univ ≤ 1
      rw [← signedRadiusMeasure_totalVariation σ, hν]
      exact hnorm
    · exact (signedRadiusMeasure_integrable_sq_iff σ).1 (hν.symm ▸ hint)
    · change (∫ y : ℝ≥0, (y : ℝ) ∂σ.totalVariation) ≤ a
      rw [← hν, signedRadiusMeasure_sq_moment] at hmom
      linarith
    · rw [← hν]
      exact hobj σ hσgap

/-- The actual Poisson–Laguerre expectation equals the paper's Bessel kernel. -/
theorem laguerrePoisson_unbiased {t y L : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) (hL : 0 < L) :
    (∫ k, ordinaryLaguerre k (L*t) ∂ProbabilityTheory.poissonMeasure ⟨y/L, div_nonneg hy hL.le⟩) =
      besselKernel t y := ordinaryLaguerre_poisson_eq_angular ht hy hL

/-- The exact discrepancy of the two Poisson mixtures in Lemma 6. The common
measure contains the shared tail and atom and cancels in the signed difference. -/
theorem witness_poissonMixture_discrepancy (σ : SignedMeasure ℝ≥0)
    (common : Measure ℝ≥0) [IsFiniteMeasure common] {L b B : ℝ}
    (hL : 0 < L) (hb : 0 < b) (hbB : b ≤ B)
    (hgap : ∀ t ∉ Set.Icc b B, witnessBesselTransform σ t = 0) (k : ℕ) :
    mixedPoissonMass ((2 : ℝ≥0) • σ.toJordanDecomposition.posPart + common) L k -
      mixedPoissonMass ((2 : ℝ≥0) • σ.toJordanDecomposition.negPart + common) L k =
        2*L * ∫ t in b..B, witnessBesselTransform σ t * Real.exp (-(L*t)) *
          ordinaryLaguerre k (L*t) :=
  mixedPoissonMass_discrepancy σ common hL hb hbB hgap k

private theorem witnessVariation_real_unit_iff (σ : SignedMeasure ℝ≥0) :
    σ.totalVariation.real Set.univ ≤ 1 ↔ witnessVariation σ Set.univ ≤ 1 := by
  rw [measureReal_def, ← ENNReal.toReal_one,
    ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top]
  rfl

/-- The infinite-budget entropy dual is unchanged when restricted to the
four smooth-witness conditions. -/
theorem entropyUniformApproximationConstant_eq_smooth_signed_sup :
    entropyUniformApproximationConstant = sSup
      {v : ℝ | ∃ σ : SignedMeasure ℝ≥0, IsSmoothSpectralWitnessAtBudget ⊤ σ ∧
        v = witnessIntegral σ entropyTarget_c0} := by
  rw [entropyUniformApproximationConstant_eq_signed_sup]
  have hset : {v : ℝ | ∃ σ : SignedMeasure ℝ≥0, witnessVariation σ Set.univ ≤ 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, witnessBesselTransform σ t = 0) ∧
      v = witnessIntegral σ entropyTarget_c0} =
    {v : ℝ | ∃ σ : SignedMeasure ℝ≥0, IsSpectralWitnessAtBudget ⊤ σ ∧
      v = smoothWitnessPairing σ entropyTarget_c0} := by
    ext v
    apply exists_congr
    intro σ
    have hTV := witnessVariation_real_unit_iff σ
    change (_ ∧ _ ∧ v = smoothWitnessPairing σ entropyTarget_c0) ↔
      IsSpectralWitnessAtBudget ⊤ σ ∧ v = smoothWitnessPairing σ entropyTarget_c0
    simp only [IsSpectralWitnessAtBudget, hTV, ne_eq, not_true_eq_false, false_implies, true_and]
    exact and_assoc.symm
  rw [hset]
  exact spectralWitness_sSup_eq_smooth ENNReal.top_ne_zero entropyTarget_c0.continuous
    (fun y => by
      change ‖entropyTarget (y : ℝ)‖ ≤ 1
      exact entropyTarget_abs_le_one (y : ℝ))

/-- The finite positive-budget entropy dual is unchanged when restricted to
the four smooth-witness conditions. -/
theorem entropyApproximationConstant_eq_smooth_signed_sup {a : ℝ} (ha : 0 < a) :
    entropyApproximationConstant a = sSup
      {v : ℝ | ∃ σ : SignedMeasure ℝ≥0, IsSmoothSpectralWitnessAtBudget (ENNReal.ofReal a) σ ∧
        v = witnessIntegral σ entropyTarget_c0} := by
  rw [entropyApproximationConstant_eq_signed_sup ha.le]
  have hset : {v : ℝ | ∃ σ : SignedMeasure ℝ≥0, WitnessMomentBudget a σ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, witnessBesselTransform σ t = 0) ∧
      v = witnessIntegral σ entropyTarget_c0} =
    {v : ℝ | ∃ σ : SignedMeasure ℝ≥0, IsSpectralWitnessAtBudget (ENNReal.ofReal a) σ ∧
      v = smoothWitnessPairing σ entropyTarget_c0} := by
    ext v
    apply exists_congr
    intro σ
    have hTV := witnessVariation_real_unit_iff σ
    have hfinite : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
    constructor
    · rintro ⟨⟨htv, hi, hm⟩, hgap, rfl⟩
      refine ⟨⟨hTV.mpr htv, fun _ => ⟨hi, ?_⟩, hgap⟩, rfl⟩
      rw [ENNReal.toReal_ofReal ha.le]
      exact hm
    · rintro ⟨⟨htv, hm, hgap⟩, rfl⟩
      obtain ⟨hi, hl⟩ := hm hfinite
      rw [ENNReal.toReal_ofReal ha.le] at hl
      exact ⟨⟨hTV.mp htv, hi, hl⟩, hgap, rfl⟩
  rw [hset]
  exact spectralWitness_sSup_eq_smooth (ne_of_gt (ENNReal.ofReal_pos.mpr ha)) entropyTarget_c0.continuous
    (fun y => by
      change ‖entropyTarget (y : ℝ)‖ ≤ 1
      exact entropyTarget_abs_le_one (y : ℝ))

private theorem entropyApproximationConstant_one_pos :
    0 < entropyApproximationConstant 1 := by
  obtain ⟨σ, ⟨hTV, hmoment, hgap⟩, hpos⟩ := exists_positiveSpectralWitness_at_one
  have hTV' := (witnessVariation_real_unit_iff σ).mp hTV
  obtain ⟨hi, hm⟩ := hmoment ENNReal.one_ne_top
  have hbudget : WitnessMomentBudget 1 σ := by
    refine ⟨hTV', hi, ?_⟩
    change (∫ y : ℝ≥0, (y : ℝ) ∂σ.totalVariation) ≤ 1
    simpa only [ENNReal.toReal_one] using hm
  have hp : 0 < witnessIntegral σ entropyTarget_c0 := by
    change 0 < witnessIntegral σ (fun y => entropyTarget y)
    rw [witness_entropyTarget_spectral]
    exact hpos
  exact hp.trans_le (witnessEntropyTarget_le_approximationConstant zero_le_one σ hbudget hgap)

/-- The finite-budget entropy approximation constant is strictly positive
for every positive budget. -/
theorem entropyApproximationConstant_pos {a : ℝ} (ha : 0 < a) :
    0 < entropyApproximationConstant a := by
  by_cases ha1 : a ≤ 1
  · have hp : 0 < (a/1) * entropyApproximationConstant 1 :=
      mul_pos (div_pos ha zero_lt_one) entropyApproximationConstant_one_pos
    exact hp.trans_le (entropyApproximationConstant_budget_scale ha ha1)
  · exact entropyApproximationConstant_one_pos.trans_le
      (entropyApproximationConstant_mono zero_le_one (le_of_not_ge ha1))

/-- The entropy approximation constant with no budget is strictly positive. -/
theorem entropyUniformApproximationConstant_pos :
    0 < entropyUniformApproximationConstant :=
  entropyApproximationConstant_one_pos.trans_le (entropyApproximationConstant_le_uniform zero_le_one)

/-- The finite-budget entropy approximation constants tend to the
uniform approximation constant as the budget tends to infinity. -/
theorem entropyApproximationConstant_tendsto_uniform :
    Tendsto entropyApproximationConstant atTop (𝓝 entropyUniformApproximationConstant) := by
  let S := {v : ℝ | ∃ σ : SignedMeasure ℝ≥0, IsSmoothSpectralWitnessAtBudget ⊤ σ ∧
    v = witnessIntegral σ entropyTarget_c0}
  have hsup : entropyUniformApproximationConstant = sSup S :=
    entropyUniformApproximationConstant_eq_smooth_signed_sup
  have hS : S.Nonempty := by
    obtain ⟨τ, ⟨hTV, -, hgap⟩, -⟩ := exists_positiveSpectralWitness_at_one
    obtain ⟨σ, b, B, hb, hB, hTv, hm, hp, hs, hband, hden, -⟩ :=
      exists_smoothSpectralWitness_near (a := ⊤) τ ENNReal.top_ne_zero hTV
        (by simp) hgap entropyTarget_c0.continuous
        (C := 1) (fun y => by
          change ‖entropyTarget (y : ℝ)‖ ≤ 1
          exact entropyTarget_abs_le_one y) zero_lt_one
    exact ⟨_, σ, ⟨hTv, hm, hp, hs, ⟨b, B, hb, hB, hband⟩, hden⟩, rfl⟩
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨_, ⟨σ, ⟨hTV, -, hI, -, ⟨b, B, hb, -, hs⟩, -⟩, rfl⟩, hvσ⟩ :=
      exists_lt_of_lt_csSup hS (hsup ▸ hv)
    have hTV' := (witnessVariation_real_unit_iff σ).mp hTV.le
    have hI' : Integrable (fun y : ℝ≥0 => (y : ℝ)) (witnessVariation σ) := by
      change Integrable (fun y : ℝ≥0 => (y : ℝ)) σ.totalVariation
      simpa only [Real.rpow_one] using hI 1 le_rfl
    have hgap (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : witnessBesselTransform σ t = 0 := by
      by_contra hz
      have ht' : t ∈ tsupport (poissonWitnessTransform σ) := subset_closure hz
      exact (not_le_of_gt (ht.2.trans_lt hb)) (hs ht').1
    let m := ∫ y : ℝ≥0, (y : ℝ) ∂witnessVariation σ
    filter_upwards [eventually_ge_atTop (max 0 m)] with a ha
    exact hvσ.trans_le (witnessEntropyTarget_le_approximationConstant
      ((le_max_left _ _).trans ha) σ ⟨hTV', hI', (le_max_right _ _).trans ha⟩ hgap)
  · intro v hv
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    exact (entropyApproximationConstant_le_uniform ha).trans_lt hv

private theorem entropyBiasKernel_intervalIntegrable {a b : ℝ} {y : ℝ≥0}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun t => (besselKernel t y-1+t*(y : ℝ))/t^2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hi : IntegrableOn (fun t => entropyKernelIntegrand t y) (Set.Ioc a b) :=
    (entropyKernelIntegrand_integrable y.coe_nonneg).mono_set (fun t ht => ha.trans_lt ht.1)
  apply hi.congr_fun _ measurableSet_Ioc
  intro t ht
  simp only [entropyKernelIntegrand, ht.2.trans hb, ite_true]

private theorem entropyBias_invSq_integral {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    (∫ t in q..(1 : ℝ), (t^2)⁻¹) = 1/q-1 := by
  have h0 : (0 : ℝ) ∉ Set.uIcc q 1 := by
    rw [Set.uIcc_of_le hq1]
    exact fun h => hq.not_ge h.1
  have h := integral_zpow (a := q) (b := 1) (n := -2) (Or.inr ⟨by norm_num, h0⟩)
  norm_num [zpow_neg] at h
  rw [h, one_div]
  ring

private theorem entropyBias_cutoff_integral {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (y : ℝ≥0) :
    (∫ x in q..(1 : ℝ), (besselKernel x y-1+x*(y : ℝ))/x^2) =
      (∫ x in q..(1 : ℝ), besselKernel x y*(x^2)⁻¹) - (1/q-1) +
        (y : ℝ)*Real.log (1/q) := by
  have h0 (x : ℝ) (hx : x ∈ Set.uIcc q 1) : x ≠ 0 := by
    rw [Set.uIcc_of_le hq1] at hx
    exact (hq.trans_le hx.1).ne'
  have h0' : (0 : ℝ) ∉ Set.uIcc q 1 := fun h => h0 0 h rfl
  have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc q 1) :=
    continuousOn_inv₀.mono h0
  have h2 : ContinuousOn (fun x : ℝ => (x^2)⁻¹) (Set.uIcc q 1) := by
    have h : ContinuousOn (fun x : ℝ => x⁻¹^2) (Set.uIcc q 1) := hc.pow 2
    simpa only [inv_pow] using h
  have hB : ContinuousOn (fun x : ℝ => besselKernel x (y : ℝ)) (Set.uIcc q 1) :=
    (besselKernel_continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  have he :
      (∫ x in q..(1 : ℝ), (besselKernel x y-1+x*(y : ℝ))/x^2) =
        ∫ x in q..(1 : ℝ), besselKernel x y*(x^2)⁻¹ - (x^2)⁻¹ + (y : ℝ)*x⁻¹ := by
    apply intervalIntegral.integral_congr
    intro x hx
    field_simp [h0 x hx] <;> ring
  have hJ : IntervalIntegrable (fun x => besselKernel x y*(x^2)⁻¹) volume q 1 :=
    (hB.mul h2).intervalIntegrable
  have hsub : IntervalIntegrable (fun x => besselKernel x y*(x^2)⁻¹ - (x^2)⁻¹) volume q 1 :=
    hJ.sub h2.intervalIntegrable
  have hmul : IntervalIntegrable (fun x => (y : ℝ)*x⁻¹) volume q 1 :=
    hc.intervalIntegrable.const_mul _
  rw [he, intervalIntegral.integral_add hsub hmul,
    intervalIntegral.integral_sub hJ h2.intervalIntegrable, entropyBias_invSq_integral hq hq1,
    intervalIntegral.integral_const_mul, integral_inv h0']

/-- The paper's exact pointwise Poisson bias, with the entropy target and
the residual integral above the estimator cutoff. -/
theorem laguerreEntropyEstimator_poisson_bias {J : Type*} (terms : Finset J)
    {L q : ℝ} (b t : J → ℝ) (hL : 0 < L) (hq : 0 < q) (hq1 : q ≤ 1)
    (hfreq : ∀ j ∈ terms, 0 ≤ t j) (y : ℝ≥0) :
    let r : ℝ≥0 := ⟨(y : ℝ)/L, div_nonneg y.coe_nonneg hL.le⟩
    (y : ℝ)*Real.log y -
      (∫ k, laguerreEntropyEstimator terms L q entropyKernelConstant b t k ∂ProbabilityTheory.poissonMeasure r) =
    entropyTarget y - (∑ j ∈ terms, b j * besselKernel (t j) y) +
      ∫ x in q..(1 : ℝ), besselKernel x y*(x^2)⁻¹ := by
  intro r
  let F (x : ℝ) := (besselKernel x y-1+x*(y : ℝ))/x^2
  have hsplit : (∫ x in (0 : ℝ)..q, F x) + (∫ x in q..(1 : ℝ), F x) =
      ∫ x in (0 : ℝ)..1, F x :=
    intervalIntegral.integral_add_adjacent_intervals
      (entropyBiasKernel_intervalIntegrable le_rfl hq.le hq1)
      (entropyBiasKernel_intervalIntegrable hq.le hq1 le_rfl)
  have hexpect := laguerreEntropyEstimator_poisson_expectation terms b t hL hq.le hfreq y
    (c := entropyKernelConstant)
  change (∫ k, laguerreEntropyEstimator terms L q entropyKernelConstant b t k ∂ProbabilityTheory.poissonMeasure r) =
    (∫ x in (0 : ℝ)..q, F x) - 1/q + (y : ℝ)*(Real.log (1/q)-entropyKernelConstant) +
      ∑ j ∈ terms, b j * besselKernel (t j) y at hexpect
  have hkernel := bessel_entropy_kernel_split y.coe_nonneg
  change (y : ℝ)*Real.log y+entropyKernelConstant*(y : ℝ) =
    (∫ x in (0 : ℝ)..1, F x)+entropyTarget y-1 at hkernel
  have hcut := entropyBias_cutoff_integral hq hq1 y
  change (∫ x in q..(1 : ℝ), F x) = _ at hcut
  rw [hexpect]
  rw [← hsplit, hcut] at hkernel
  nlinarith

private theorem entropyBias_cutoff_tail_abs_le {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (y : ℝ≥0) :
    |∫ x in q..(1 : ℝ), besselKernel x y*(x^2)⁻¹| ≤ 1/q-1 := by
  have h0 (x : ℝ) (hx : x ∈ Set.uIcc q 1) : x ≠ 0 := by
    rw [Set.uIcc_of_le hq1] at hx
    exact (hq.trans_le hx.1).ne'
  have h2 : ContinuousOn (fun x : ℝ => (x^2)⁻¹) (Set.uIcc q 1) := by
    have h : ContinuousOn (fun x : ℝ => x⁻¹^2) (Set.uIcc q 1) := (continuousOn_inv₀.mono h0).pow 2
    simpa only [inv_pow] using h
  have hB : ContinuousOn (fun x : ℝ => besselKernel x (y : ℝ)) (Set.uIcc q 1) :=
    (besselKernel_continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  refine (intervalIntegral.abs_integral_le_integral_abs hq1).trans ?_
  rw [← entropyBias_invSq_integral hq hq1]
  apply intervalIntegral.integral_mono_on hq1 ((hB.mul h2).intervalIntegrable.abs) h2.intervalIntegrable
  intro x _
  change |besselKernel x y * (x^2)⁻¹| ≤ (x^2)⁻¹
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (x^2)⁻¹)]
  exact mul_le_of_le_one_left (by positivity) (besselKernel_abs_le_one x y)

/-- The empirical normalized Poisson bias is bounded by the actual
moment norm at the empirical first moment and the printed cutoff error. -/
theorem laguerreEntropyEstimator_normalized_poisson_bias_bound {J : Type*} (terms : Finset J)
    {S : ℕ} (hS : 0 < S) (y : Fin S → ℝ≥0) {L q : ℝ} (b t : J → ℝ)
    (hL : 0 < L) (hq : 0 < q) (hq1 : q ≤ 1) (hfreq : ∀ j ∈ terms, 0 ≤ t j)
    (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ)
    (hg : ∀ u : ℝ≥0, g u = ∑ j ∈ terms, b j * besselKernel (t j) u) :
    |(∑ i : Fin S, ((y i : ℝ)*Real.log (y i) -
      ∫ k, laguerreEntropyEstimator terms L q entropyKernelConstant b t k
        ∂ProbabilityTheory.poissonMeasure ⟨(y i : ℝ)/L, div_nonneg (y i).coe_nonneg hL.le⟩))/(S : ℝ)| ≤
      momentNorm ((∑ i : Fin S, (y i : ℝ))/(S : ℝ)) (entropyTarget_c0-g) + (1/q-1) := by
  let F (i : Fin S) := (y i : ℝ)*Real.log (y i) -
    ∫ k, laguerreEntropyEstimator terms L q entropyKernelConstant b t k
      ∂ProbabilityTheory.poissonMeasure ⟨(y i : ℝ)/L, div_nonneg (y i).coe_nonneg hL.le⟩
  let G := entropyTarget_c0-g
  have hpos : 0 < (S : ℝ) := by exact_mod_cast hS
  have hF (i : Fin S) : |F i| ≤ |G (y i)| + (1/q-1) := by
    dsimp only [F]
    rw [laguerreEntropyEstimator_poisson_bias terms b t hL hq hq1 hfreq (y i), ← hg]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (entropyBias_cutoff_tail_abs_le hq hq1 (y i)))
  change |(∑ i, F i)/(S : ℝ)| ≤ _
  rw [abs_div, abs_of_pos hpos]
  calc
    _ ≤ (∑ i, |F i|)/(S : ℝ) :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hpos.le
    _ ≤ (∑ i : Fin S, (|G (y i)|+(1/q-1)))/(S : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hF i)) hpos.le
    _ = (∑ i : Fin S, |G (y i)|)/(S : ℝ) + (1/q-1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hpos.ne']
    _ ≤ _ := add_le_add (entropyEmpirical_abs_average_le_momentNorm hS y G) le_rfl

/-- The finite Poissonized normalized mean squared error of the actual
Laguerre estimator is bounded by the stated variance and squared bias. -/
theorem laguerreEntropyEstimator_normalized_poisson_mse_bound {J : Type*} (terms : Finset J)
    {S : ℕ} {m : ℝ≥0} {q : ℝ} (b t : J → ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hS : Real.exp (1/q) ≤ (S : ℝ))
    (hm : (m : ℝ) ≤ (S : ℝ)^2) (P : Fin S → ℝ≥0) (hP : ∑ i, P i = 1)
    (hfreq : ∀ j ∈ terms, 0 ≤ t j ∧ t j ≤ q)
    (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ)
    (hg : ∀ u : ℝ≥0, g u = ∑ j ∈ terms, b j * besselKernel (t j) u) :
    let L := Real.log (S : ℝ)
    let y (i : Fin S) := Real.toNNReal L * (m*P i)
    let C := 3 * (3168 + (1+∑ j ∈ terms, |b j|)^2 + (1+|entropyKernelConstant|)^2)
    (∫ n : Fin S → ℕ, ((∑ i, ((y i : ℝ)*Real.log (y i) -
      laguerreEntropyEstimator terms L q entropyKernelConstant b t (n i)))/(S : ℝ))^2
      ∂Measure.pi (fun i => ProbabilityTheory.poissonMeasure (m*P i))) ≤
      C * (L^2 * (S : ℝ)^(q-1) + (m : ℝ)*L^4/(S : ℝ)^2) +
      (momentNorm ((m : ℝ)*L/(S : ℝ)) (entropyTarget_c0-g) + (1/q-1))^2 := by
  intro L y C
  have hSr : 0 < (S : ℝ) := (Real.exp_pos _).trans_le hS
  have hSp : 0 < S := by exact_mod_cast hSr
  have hLq : 1/q ≤ L := (Real.le_log_iff_exp_le hSr).mpr hS
  have hL : 0 < L := (one_div_pos.mpr hq0).trans_le hLq
  have hcut : L⁻¹ ≤ q := by
    simpa only [div_eq_mul_inv, one_mul, inv_inv] using
      (inv_le_inv₀ hL (one_div_pos.mpr hq0)).2 hLq
  let F (i : Fin S) := (y i : ℝ)*Real.log (y i)
  let T := laguerreEntropyEstimator terms L q entropyKernelConstant b t
  have hT (i : Fin S) : MemLp T 2 (ProbabilityTheory.poissonMeasure (m*P i)) :=
    laguerreEntropyEstimator_memLp_poisson terms b t hL hcut hfreq _
  change (∫ n : Fin S → ℕ, ((∑ i, (F i - T (n i)))/(S : ℝ))^2
    ∂Measure.pi (fun i => ProbabilityTheory.poissonMeasure (m*P i))) ≤ _
  rw [poissonProduct_normalized_meanSquare_eq _ _ _ hT]
  refine add_le_add (laguerreEntropyEstimator_normalized_variance terms b t hq0 hq1 hS hm P hP hfreq) ?_
  have hcoeff (i : Fin S) : (y i : ℝ) = L * ((m*P i : ℝ≥0) : ℝ) := by
    change ((Real.toNNReal L * (m*P i) : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hL.le]
  have hbudget : (∑ i : Fin S, (y i : ℝ))/(S : ℝ) = (m : ℝ)*L/(S : ℝ) := by
    simp_rw [hcoeff, NNReal.coe_mul, ← mul_assoc, ← Finset.mul_sum, ← NNReal.coe_sum, hP,
      NNReal.coe_one, mul_one, mul_comm L (m : ℝ)]
  have hr (i : Fin S) : (⟨(y i : ℝ)/L, div_nonneg (y i).coe_nonneg hL.le⟩ : ℝ≥0) = m*P i := by
    apply Subtype.ext
    change (y i : ℝ)/L = ((m*P i : ℝ≥0) : ℝ)
    rw [hcoeff]
    field_simp [hL.ne']
  have hb := laguerreEntropyEstimator_normalized_poisson_bias_bound terms hSp y b t hL hq0 hq1.le
    (fun j hj => (hfreq j hj).1) g hg
  simp_rw [hr, hbudget] at hb
  have habs := pow_le_pow_left₀ (abs_nonneg _) hb 2
  simpa only [sq_abs] using habs

/-- The deterministic fixed-size Laguerre estimator obeys the finite
normalized risk bound uniformly on the simplex, with the exact overflow term
of the independent Poisson clock. -/
theorem laguerreEntropyEstimator_fixed_size_risk_bound {J : Type*} (terms : Finset J)
    {S n : ℕ} {m : ℝ≥0} {q : ℝ} (b t : J → ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hS : Real.exp (1/q) ≤ (S : ℝ))
    (hm0 : 0 < m) (hm : (m : ℝ) ≤ (S : ℝ)^2)
    (P : Fin S → ℝ≥0) (hP : ∑ i, P i = 1)
    (hfreq : ∀ j ∈ terms, 0 ≤ t j ∧ t j ≤ q)
    (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ)
    (hg : ∀ u : ℝ≥0, g u = ∑ j ∈ terms, b j * besselKernel (t j) u) :
    let L := Real.log (S : ℝ)
    let M := (m : ℝ)*L
    let C := 3 * (3168 + (1+∑ j ∈ terms, |b j|)^2 + (1+|entropyKernelConstant|)^2)
    let T (v : Fin S → ℕ) := ∑ i, laguerreEntropyEstimator terms L q entropyKernelConstant b t (v i)
    (M/(S : ℝ))^2 *
      (∫ w : Fin n → Fin S, (entropyPoissonFixedEstimator m T w-entropyFiniteShannon P)^2
        ∂entropyIidWordMeasure (entropyAlphabetMeasure P hP) n) ≤
    C * (L^2 * (S : ℝ)^(q-1) + (m : ℝ)*L^4/(S : ℝ)^2) +
      (momentNorm (M/(S : ℝ)) (entropyTarget_c0-g) + (1/q-1))^2 +
      (M/(S : ℝ))^2 * L^2 * (ProbabilityTheory.poissonMeasure m).real (Set.Ioi n) := by
  intro L M C T
  let μ (i : Fin S) := ProbabilityTheory.poissonMeasure (m*P i)
  let y (i : Fin S) := Real.toNNReal L * (m*P i)
  have hSr : 1 < (S : ℝ) := (Real.one_lt_exp_iff.mpr (one_div_pos.mpr hq0)).trans_le hS
  have hS1 : 1 < S := by exact_mod_cast hSr
  have hLq : 1/q ≤ L := (Real.le_log_iff_exp_le (zero_lt_one.trans hSr)).mpr hS
  have hL : 0 < L := (one_div_pos.mpr hq0).trans_le hLq
  have hcut : L⁻¹ ≤ q := by
    simpa only [div_eq_mul_inv, one_mul, inv_inv] using
      (inv_le_inv₀ hL (one_div_pos.mpr hq0)).2 hLq
  have hT : MemLp T 2 (Measure.pi μ) := by
    change MemLp (fun v : Fin S → ℕ =>
      ∑ i, laguerreEntropyEstimator terms L q entropyKernelConstant b t (v i)) 2 (Measure.pi μ)
    refine memLp_finsetSum Finset.univ fun i _ => ?_
    have hi := laguerreEntropyEstimator_memLp_poisson terms b t (c := entropyKernelConstant)
      hL hcut hfreq (m*P i)
    exact hi.comp_measurePreserving (measurePreserving_eval μ i)
  have htransfer := entropyPoissonFixedEstimator_normalized_risk_le (n := n) hS1 hm0 P hP T hT
  refine htransfer.trans (add_le_add ?_ le_rfl)
  have hpoisson := laguerreEntropyEstimator_normalized_poisson_mse_bound terms b t hq0 hq1 hS hm P hP hfreq g hg
  have hy (i : Fin S) : (y i : ℝ) = M*(P i : ℝ) := by
    unfold y M
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hL.le, NNReal.coe_mul]
    ring
  change (∫ v : Fin S → ℕ, ((∑ i, ((y i : ℝ)*Real.log (y i) -
    laguerreEntropyEstimator terms L q entropyKernelConstant b t (v i)))/(S : ℝ))^2
    ∂Measure.pi μ) ≤
      C * (L^2 * (S : ℝ)^(q-1) + (m : ℝ)*L^4/(S : ℝ)^2) +
        (momentNorm (M/(S : ℝ)) (entropyTarget_c0-g) + (1/q-1))^2 at hpoisson
  simp_rw [Finset.sum_sub_distrib, hy] at hpoisson
  exact hpoisson

section FixedSizeAchievability

open ProbabilityTheory Set

/-- Finite minimax upper bound from the single deterministic Laguerre estimator. -/
theorem entropyFixedSizeMinimaxRisk_laguerre_le {J : Type*} (terms : Finset J)
    {S n : ℕ} {m : ℝ≥0} {q : ℝ} (b t : J → ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hS : Real.exp (1/q) ≤ (S : ℝ))
    (hm0 : 0 < m) (hm : (m : ℝ) ≤ (S : ℝ)^2)
    (hfreq : ∀ j ∈ terms, 0 ≤ t j ∧ t j ≤ q)
    (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ)
    (hg : ∀ u : ℝ≥0, g u = ∑ j ∈ terms, b j * besselKernel (t j) u) :
    let L := Real.log (S : ℝ)
    let M := (m : ℝ)*L
    let C := 3 * (3168 + (1+∑ j ∈ terms, |b j|)^2 + (1+|entropyKernelConstant|)^2)
    (M/(S : ℝ))^2 * entropyFixedSizeMinimaxRisk n S ≤
    C * (L^2 * (S : ℝ)^(q-1) + (m : ℝ)*L^4/(S : ℝ)^2) +
      (momentNorm (M/(S : ℝ)) (entropyTarget_c0-g) + (1/q-1))^2 +
      (M/(S : ℝ))^2 * L^2 * (poissonMeasure m).real (Ioi n) := by
  intro L M C
  have hSr : 1 < (S : ℝ) := (Real.one_lt_exp_iff.mpr (one_div_pos.mpr hq0)).trans_le hS
  have hS0 : 0 < S := by exact_mod_cast (zero_lt_one.trans hSr)
  have hm0r : 0 < (m : ℝ) := hm0
  have hM : 0 < (M/(S : ℝ))^2 :=
    pow_pos (div_pos (mul_pos hm0r (Real.log_pos hSr)) (zero_lt_one.trans hSr)) _
  let T (v : Fin S → ℕ) := ∑ i, laguerreEntropyEstimator terms L q entropyKernelConstant b t (v i)
  rw [← le_div_iff₀' hM]
  refine entropyFixedSizeMinimaxRisk_le_of_estimator hS0 (entropyPoissonFixedEstimator m T) fun P => ?_
  rw [le_div_iff₀' hM]
  exact laguerreEntropyEstimator_fixed_size_risk_bound terms b t hq0 hq1 hS hm0 hm P.val
    P.property hfreq g hg

/-- The undershot clock rate tends to the fixed sample size in relative terms. -/
theorem entropyFixedSamplePoissonMean_div_tendsto {ι : Type*} {l : Filter ι}
    (n : ι → ℕ) (hn : Tendsto n l atTop) :
    Tendsto (fun i => (entropyFixedSamplePoissonMean (n i) : ℝ)/(n i : ℝ)) l (𝓝 1) := by
  have hc : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hd := (tendsto_rpow_neg_atTop (show 0 < (1/4 : ℝ) by norm_num)).comp hc
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hd
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hc.eventually_gt_atTop 0] with i hi
  change 1 - (n i : ℝ)^(-(1/4 : ℝ)) =
    (n i : ℝ)*(1 - (n i : ℝ)^(-(1/4 : ℝ)))/(n i : ℝ)
  field_simp [hi.ne']

private theorem entropyAchievability_frequency_tendsto {ι : Type*} {l : Filter ι}
    (S : ι → ℕ) (hS : Tendsto S l atTop) {q : ℝ} (hq : q < 1) :
    Tendsto (fun i => Real.log (S i)^2 * (S i : ℝ)^(q-1)) l (𝓝 0) := by
  have hc : Tendsto (fun i => (S i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hS
  have hl := Real.tendsto_log_atTop.comp hc
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1-q) (sub_pos.mpr hq)).comp hl
  apply h.congr'
  filter_upwards [hc.eventually_gt_atTop 0] with i hi
  change Real.log (S i)^ (2 : ℝ)*Real.exp (-(1-q)*Real.log (S i)) = _
  rw [Real.rpow_two, Real.rpow_def_of_pos hi, show -(1-q) = q-1 by ring, mul_comm (q-1)]

private theorem entropyAchievability_sampleSize_eventually_le {ι : Type*} {l : Filter ι}
    (n S : ι → ℕ) (hS : Tendsto S l atTop)
    (hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (S i)^4/(S i : ℝ)^2) l (𝓝 0)) :
    ∀ᶠ i in l, (n i : ℝ) ≤ (S i : ℝ)^2 := by
  have hc : Tendsto (fun i => (S i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hS
  filter_upwards [hc.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hc).eventually_ge_atTop 1,
    hsmall.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with i his hil hsmall'
  change (n i : ℝ)*Real.log (S i)^4/(S i : ℝ)^2 < 1 at hsmall'
  have h := (div_lt_iff₀ (sq_pos_of_pos his)).mp hsmall'
  rw [one_mul] at h
  have hw : 1 ≤ Real.log (S i)^4 := one_le_pow₀ hil
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hw).trans h.le

/-- Any eventually attainable moment-norm error gives the stated asymptotic
fixed-size upper bound. The finite risk is normalized by `n log(S) / S`. -/
theorem entropyFixedSizeMinimaxRisk_eventually_le_laguerre {ι J : Type*} {l : Filter ι}
    (n S : ι → ℕ) (hn : Tendsto n l atTop) (hS : Tendsto S l atTop)
    (hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (S i)^4/(S i : ℝ)^2) l (𝓝 0))
    (terms : Finset J) (b t : J → ℝ) {q B ε : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hB : 0 ≤ B) (hε : 0 < ε)
    (hfreq : ∀ j ∈ terms, 0 ≤ t j ∧ t j ≤ q)
    (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ)
    (hg : ∀ u : ℝ≥0, g u = ∑ j ∈ terms, b j * besselKernel (t j) u)
    (hbound : ∀ᶠ i in l, momentNorm
      ((entropyFixedSamplePoissonMean (n i) : ℝ)*Real.log (S i)/(S i : ℝ))
      (entropyTarget_c0-g) ≤ B) :
    ∀ᶠ i in l, ((n i : ℝ)*Real.log (S i)/(S i : ℝ))^2 *
      entropyFixedSizeMinimaxRisk (n i) (S i) ≤ (B + (1/q-1))^2 + ε := by
  let C := 3 * (3168 + (1+∑ j ∈ terms, |b j|)^2 + (1+|entropyKernelConstant|)^2)
  let f (i : ι) := (entropyFixedSamplePoissonMean (n i) : ℝ)/(n i : ℝ)
  let F (i : ι) := (n i : ℝ)*Real.log (S i)/(S i : ℝ)
  let V (i : ι) := C * (Real.log (S i)^2 * (S i : ℝ)^(q-1) + (n i : ℝ)*Real.log (S i)^4/(S i : ℝ)^2)
  let E (i : ι) := (F i)^2 * Real.log (S i)^2 *
    (poissonMeasure (entropyFixedSamplePoissonMean (n i))).real (Ioi (n i))
  let D := (B + (1/q-1))^2
  have hv : Tendsto V l (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      ((entropyAchievability_frequency_tendsto S hS hq1).add hsmall).const_mul C
  have he : Tendsto E l (𝓝 0) := entropyPoissonClock_normalized_overflow_tendsto n S hn hsmall
  have hf : Tendsto f l (𝓝 1) := entropyFixedSamplePoissonMean_div_tendsto n hn
  have hf2 : Tendsto (fun i => (f i)^2) l (𝓝 1) := by simpa using hf.pow 2
  have htop := (hv.add (tendsto_const_nhds (x := D))).add he
  rw [zero_add, add_zero] at htop
  have hupp : Tendsto (fun i => (V i + D + E i)/(f i)^2) l (𝓝 D) := by
    simpa only [div_one, Pi.div_def] using htop.div hf2 one_ne_zero
  have hSr : Tendsto (fun i => (S i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hS
  filter_upwards [hupp.eventually (gt_mem_nhds (show D < D+ε by linarith)),
    hn.eventually_gt_atTop 1, hSr.eventually_ge_atTop (Real.exp (1/q)),
    entropyAchievability_sampleSize_eventually_le n S hS hsmall, hbound] with i hu hin his hns hb
  let m := entropyFixedSamplePoissonMean (n i)
  let L := Real.log (S i : ℝ)
  have hm0 : 0 < m := entropyFixedSamplePoissonMean_pos hin
  have hmn : (m : ℝ) ≤ n i := entropyFixedSamplePoissonMean_le _
  have hnr : 0 < (n i : ℝ) := by exact_mod_cast (zero_lt_one.trans hin)
  have hf0 : 0 < f i := div_pos hm0 hnr
  have hf1 : f i ≤ 1 := (div_le_one hnr).mpr hmn
  have hscale : (m : ℝ)*L/(S i : ℝ) = f i * F i := by
    unfold f F L m
    field_simp [hnr.ne']
  have hp : 0 ≤ (m : ℝ)*L/(S i : ℝ) := by
    have hSi : 1 < (S i : ℝ) := (Real.one_lt_exp_iff.mpr (one_div_pos.mpr hq0)).trans_le his
    exact div_nonneg (mul_nonneg m.coe_nonneg (Real.log_nonneg hSi.le)) (zero_lt_one.trans hSi).le
  have hcut : 0 ≤ 1/q-1 := sub_nonneg.mpr ((le_div_iff₀ hq0).mpr (by linarith))
  have hBias := pow_le_pow_left₀ (add_nonneg (momentNorm_nonneg hp _) hcut)
    (add_le_add hb le_rfl) 2
  have hVar : C * (L^2 * (S i : ℝ)^(q-1) + (m : ℝ)*L^4/(S i : ℝ)^2) ≤ V i := by
    unfold V L
    gcongr
  have hTail : ((m : ℝ)*L/(S i : ℝ))^2 * L^2 * (poissonMeasure m).real (Ioi (n i)) ≤ E i := by
    rw [hscale, mul_pow]
    calc
      _ = (f i)^2 * E i := by unfold E L m; ring
      _ ≤ E i := mul_le_of_le_one_left (by unfold E; positivity) (pow_le_one₀ hf0.le hf1)
  have hpoint := entropyFixedSizeMinimaxRisk_laguerre_le terms (n := n i) b t hq0 hq1 his hm0
    (hmn.trans hns) hfreq g hg
  have hbound' := hpoint.trans (add_le_add (add_le_add hVar hBias) hTail)
  change (((m : ℝ)*L/(S i : ℝ))^2 * entropyFixedSizeMinimaxRisk (n i) (S i)) ≤
    V i + D + E i at hbound'
  rw [hscale, mul_pow, mul_assoc] at hbound'
  change (V i + D + E i)/(f i)^2 < D+ε at hu
  exact ((le_div_iff₀' (sq_pos_of_pos hf0)).mpr hbound').trans hu.le

private theorem subunitBesselSpan_approximation_cutoff (g : subunitBesselSpan)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (coeff : Set.Ioo (0 : ℝ) 1 →₀ ℝ) (q : ℝ),
      0 < q ∧ q < 1 ∧ 1/q-1 ≤ δ ∧
      (∀ j ∈ coeff.support, 0 ≤ (j : ℝ) ∧ (j : ℝ) ≤ q) ∧
      ∀ u : ℝ≥0, g.val u = ∑ j ∈ coeff.support, coeff j * besselKernel (j : ℝ) u := by
  classical
  have h := g.property
  unfold subunitBesselSpan at h
  obtain ⟨coeff, hcoeff⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  let r : ℝ := (1+δ)⁻¹
  let s : Finset ℝ := insert r (coeff.support.image Subtype.val)
  have hrs : r ∈ s := Finset.mem_insert_self _ _
  let q := s.sup' ⟨r,hrs⟩ id
  have hr0 : 0 < r := inv_pos.mpr (by linarith)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hrq : r ≤ q := Finset.le_sup' id hrs
  refine ⟨coeff,q,hr0.trans_le hrq,?_,?_,?_,?_⟩
  · apply (Finset.sup'_lt_iff (f := id) ⟨r,hrs⟩).2
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hr1
    · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hj
      exact t.property.2
  · have h := one_div_le_one_div_of_le hr0 hrq
    change 1/q ≤ 1/(1+δ)⁻¹ at h
    rw [div_inv_eq_mul, one_mul] at h
    linarith
  · intro t ht
    exact ⟨t.property.1.le, Finset.le_sup' id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht))⟩
  · intro u
    rw [← hcoeff, Finsupp.sum_apply'' coeff _ u rfl (fun _ _ => rfl)] <;> rfl

private theorem momentNorm_le_max_budget_ratio {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
    (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) :
    momentNorm x g ≤ max 1 (x/a) * momentNorm a g := by
  by_cases hxa : x ≤ a
  · exact (momentNorm_mono hx hxa g).trans
      (le_mul_of_one_le_left (momentNorm_nonneg ha.le g) (le_max_left ..))
  · have hax : a ≤ x := le_of_not_ge hxa
    have hx' : 0 < x := ha.trans_le hax
    have hg := momentNorm_budget_scale ha hax g
    have hi := div_pos hx' ha
    have he : (x/a)*(a/x) = 1 := by field_simp [ha.ne', hx'.ne']
    have h' := mul_le_mul_of_nonneg_left hg hi.le
    rw [← mul_assoc, he, one_mul] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (momentNorm_nonneg ha.le g))

private theorem entropyFixedSizeMinimaxRisk_eventually_le_approximation {ι : Type*} {l : Filter ι}
    (n S : ι → ℕ) (hn : Tendsto n l atTop) (hS : Tendsto S l atTop)
    (hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (S i)^4/(S i : ℝ)^2) l (𝓝 0))
    {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε)
    (g : subunitBesselSpan) (hB : ∀ᶠ i in l, momentNorm
      ((entropyFixedSamplePoissonMean (n i) : ℝ)*Real.log (S i)/(S i : ℝ))
      (entropyTarget_c0-g.val) ≤ A+ε/2) :
    ∀ᶠ i in l, (n i * Real.log (S i)/(S i : ℝ))^2 *
      entropyFixedSizeMinimaxRisk (n i) (S i) ≤ (A+ε)^2 := by
  obtain ⟨coeff,q,hq0,hq1,hcut,hfreq,hg⟩ := subunitBesselSpan_approximation_cutoff g
    (show 0 < ε/4 by positivity)
  have hB0 : 0 ≤ A+ε/2 := by positivity
  have hdiff : 0 ≤ 1/q-1 := sub_nonneg.mpr ((le_div_iff₀ hq0).mpr (by linarith))
  have h := entropyFixedSizeMinimaxRisk_eventually_le_laguerre n S hn hS hsmall
    coeff.support coeff (fun j : Set.Ioo (0 : ℝ) 1 => (j : ℝ)) hq0 hq1 hB0
    (show 0 < ε^2/4 by positivity) hfreq g.val hg hB
  filter_upwards [h] with i hi
  have hs := pow_le_pow_left₀ (add_nonneg hB0 hdiff) (add_le_add le_rfl hcut) 2
  exact hi.trans (by nlinarith [mul_nonneg hA hε.le])

/-- Upper half of the finite positive-budget limit in Theorem 1, in its
    equivalent eventual upper-bound form for the normalized root risk. -/
theorem entropyFixedSizeMinimaxRisk_finiteBudget_upper {ι : Type*} {l : Filter ι}
    (n S : ι → ℕ) (hn : Tendsto n l atTop) (hS : Tendsto S l atTop)
    (hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (S i)^4/(S i : ℝ)^2) l (𝓝 0))
    {a : ℝ} (ha : 0 < a)
    (hbudget : Tendsto (fun i => (n i : ℝ)*Real.log (S i)/S i) l (𝓝 a))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (n i : ℝ)*Real.log (S i)/(S i : ℝ) *
      Real.sqrt (entropyFixedSizeMinimaxRisk (n i) (S i)) ≤ entropyApproximationConstant a + ε := by
  let A := entropyApproximationConstant a
  have hA : 0 ≤ A := entropyApproximationConstant_nonneg ha.le
  have hlt : A < A+ε/4 := by linarith
  obtain ⟨_,⟨g,rfl⟩,hg⟩ := exists_lt_of_csInf_lt
    (s := range fun g : subunitBesselSpan => momentNorm a (entropyTarget_c0-g.val))
    (range_nonempty _) hlt
  let G := entropyTarget_c0-g.val
  let M (i : ι) := (entropyFixedSamplePoissonMean (n i) : ℝ)*Real.log (S i)/(S i : ℝ)
  have hm : Tendsto M l (𝓝 a) := by
    have h := (entropyFixedSamplePoissonMean_div_tendsto n hn).mul hbudget
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    have hn0 : (n i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
    change ((entropyFixedSamplePoissonMean (n i) : ℝ)/(n i : ℝ)) *
      ((n i : ℝ)*Real.log (S i)/(S i : ℝ)) = M i
    unfold M
    calc
      _ = (((entropyFixedSamplePoissonMean (n i) : ℝ)/(n i : ℝ))*(n i : ℝ))*
          Real.log (S i)/(S i : ℝ) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hn0]
  have hOne : Tendsto (fun i => M i/a) l (𝓝 1) := by simpa [ha.ne'] using hm.div_const a
  have hprod := (tendsto_const_nhds (x := (1 : ℝ))).max hOne |>.mul_const (momentNorm a G)
  rw [max_self, one_mul] at hprod
  have hB : ∀ᶠ i in l, momentNorm (M i) G ≤ A+ε/2 := by
    have hgap : momentNorm a G < A+ε/2 := by linarith
    have hS' : Tendsto (fun i => (S i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hS
    filter_upwards [hprod.eventually (gt_mem_nhds hgap), hS'.eventually_ge_atTop 1] with i hi hs
    have hm0 : 0 ≤ M i := div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (Real.log_nonneg hs))
      (Nat.cast_nonneg _)
    exact (momentNorm_le_max_budget_ratio ha hm0 G).trans hi.le
  have he := entropyFixedSizeMinimaxRisk_eventually_le_approximation n S hn hS hsmall hA hε g hB
  have hS' : Tendsto (fun i => (S i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hS
  filter_upwards [he, hS'.eventually_ge_atTop 1] with i hi hs
  have hS0 : 0 < S i := by exact_mod_cast (zero_lt_one.trans_le hs)
  apply le_of_pow_le_pow_left₀ two_ne_zero (show 0 ≤ A+ε by positivity)
  rw [mul_pow, Real.sq_sqrt (entropyFixedSizeMinimaxRisk_nonneg hS0)]
  exact hi

/-- Upper half of the infinite-budget limit in Theorem 1. The upper bound
    uses only the uniform approximation and thus does not need a budget-limit premise. -/
theorem entropyFixedSizeMinimaxRisk_infiniteBudget_upper {ι : Type*} {l : Filter ι}
    (n S : ι → ℕ) (hn : Tendsto n l atTop) (hS : Tendsto S l atTop)
    (hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (S i)^4/(S i : ℝ)^2) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (n i : ℝ)*Real.log (S i)/(S i : ℝ) *
      Real.sqrt (entropyFixedSizeMinimaxRisk (n i) (S i)) ≤ entropyUniformApproximationConstant + ε := by
  let A := entropyUniformApproximationConstant
  have hA : 0 ≤ A := le_csInf (range_nonempty _) (by rintro _ ⟨g,rfl⟩; exact norm_nonneg _)
  have hlt : A < A+ε/2 := by linarith
  obtain ⟨_,⟨g,rfl⟩,hg⟩ := exists_lt_of_csInf_lt
    (s := range fun g : subunitBesselSpan => ‖(entropyTarget_c0-g.val).toBCF‖)
    (range_nonempty _) hlt
  let M (i : ι) := (entropyFixedSamplePoissonMean (n i) : ℝ)*Real.log (S i)/(S i : ℝ)
  have hS' : Tendsto (fun i => (S i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hS
  have hB : ∀ᶠ i in l, momentNorm (M i) (entropyTarget_c0-g.val) ≤ A+ε/2 := by
    filter_upwards [hS'.eventually_ge_atTop 1] with i hs
    have hm0 : 0 ≤ M i := div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (Real.log_nonneg hs))
      (Nat.cast_nonneg _)
    exact (momentNorm_le_uniform hm0 _).trans hg.le
  have h := entropyFixedSizeMinimaxRisk_eventually_le_approximation n S hn hS hsmall hA hε g hB
  filter_upwards [h, hS'.eventually_ge_atTop 1] with i hi hs
  have hS0 : 0 < S i := by exact_mod_cast (zero_lt_one.trans_le hs)
  apply le_of_pow_le_pow_left₀ two_ne_zero (show 0 ≤ A+ε by positivity)
  rw [mul_pow, Real.sq_sqrt (entropyFixedSizeMinimaxRisk_nonneg hS0)]
  exact hi

private theorem entropyFixedSizeMinimaxRisk_subthreshold_large {ι : Type*} {l : Filter ι}
    (n S : ι → ℕ) (hn : Tendsto n l atTop) (hS : Tendsto S l atTop)
    (hbudget : Tendsto (fun i => (n i : ℝ)*Real.log (S i)/S i) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (n i : ℝ)*Real.log (S i)/(S i : ℝ) *
      Real.sqrt (entropyFixedSizeMinimaxRisk (n i) (S i)) ≤ ε := by
  let A (i : ι) := (n i : ℝ)*Real.log (S i)/(S i : ℝ)
  let M (i : ι) := (entropyFixedSamplePoissonMean (n i) : ℝ)*Real.log (S i)/(S i : ℝ)
  have hS' : Tendsto (fun i => (S i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hS
  have hlog := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 3 one_ne_zero).comp hS'
  have hlog' : Tendsto (fun i => Real.log (S i)^3/(S i : ℝ)) l (𝓝 0) := by
    simp only [one_mul, add_zero] at hlog
    exact hlog
  have hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (S i)^4/(S i : ℝ)^2) l (𝓝 0) := by
    have h := hbudget.mul hlog'
    rw [zero_mul] at h
    apply h.congr
    intro i
    change (A i)*(Real.log (S i)^3/(S i : ℝ)) = _
    unfold A
    simp only [div_eq_mul_inv]
    ring
  have hM : Tendsto M l (𝓝[Set.Ici 0] 0) := by
    rw [tendsto_nhdsWithin_iff]
    have hnonneg : ∀ᶠ i in l, 0 ≤ M i := by
      filter_upwards [hS'.eventually_ge_atTop 1] with i hs
      exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (Real.log_nonneg hs)) (Nat.cast_nonneg _)
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbudget hnonneg ?_, hnonneg⟩
    filter_upwards [hS'.eventually_ge_atTop 1] with i hs
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (entropyFixedSamplePoissonMean_le _) (Real.log_nonneg hs))
      (Nat.cast_nonneg _)
  let t : Set.Ioo (0 : ℝ) 1 := ⟨1/2, by norm_num⟩
  let k := besselKernel_c0 t.property.1
  let g : subunitBesselSpan := ⟨k, Submodule.subset_span ⟨t,rfl⟩⟩
  have hG : (entropyTarget_c0-k) 0 = 0 := by
    change entropyTarget 0 - besselKernel (1/2) 0 = 0
    rw [entropyTarget_zero, besselKernel_right_zero, sub_self]
  have hB : ∀ᶠ i in l, momentNorm (M i) (entropyTarget_c0-g.val) ≤ 0+ε/2 := by
    have h := (momentNorm_tendsto_zero_of_eval_zero _ hG).comp hM
    exact (h.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))).mono fun i hi => by
      change momentNorm (M i) (entropyTarget_c0-k) < ε/2 at hi
      rw [zero_add]
      exact hi.le
  have h := entropyFixedSizeMinimaxRisk_eventually_le_approximation n S hn hS hsmall
    (show (0 : ℝ) ≤ 0 by rfl) hε g hB
  filter_upwards [h, hS'.eventually_ge_atTop 1] with i hi hs
  have hS0 : 0 < S i := by exact_mod_cast (zero_lt_one.trans_le hs)
  apply le_of_pow_le_pow_left₀ two_ne_zero hε.le
  rw [mul_pow, Real.sq_sqrt (entropyFixedSizeMinimaxRisk_nonneg hS0)]
  simpa only [zero_add] using hi

/-- In the sub-threshold regime the actual normalized fixed-size minimax risk tends to zero. -/
theorem entropyFixedSizeMinimaxRisk_subthreshold {ι : Type*} {l : Filter ι}
    (n S : ι → ℕ) (hS : Tendsto S l atTop)
    (hbudget : Tendsto (fun i => (n i : ℝ)*Real.log (S i)/S i) l (𝓝 0)) :
    Tendsto (fun i => (n i : ℝ)*Real.log (S i)/(S i : ℝ) *
      Real.sqrt (entropyFixedSizeMinimaxRisk (n i) (S i))) l (𝓝 0) := by
  let large : Set ι := {i | Real.sqrt (S i : ℝ) < (n i : ℝ)}
  let l' := l ⊓ 𝓟 large
  have hS' : Tendsto (fun i => (S i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hS
  have hnl : Tendsto n l' atTop := by
    rw [tendsto_atTop]
    intro b
    have hroot := Real.tendsto_sqrt_atTop.comp hS'
    have he := hroot.eventually_ge_atTop (b : ℝ)
    apply eventually_inf_principal.mpr
    filter_upwards [he] with i hi hlarge
    exact_mod_cast (hi.trans ((show Real.sqrt (S i : ℝ) < (n i : ℝ) from hlarge).le))
  have hSl := hS.mono_left (inf_le_left : l' ≤ l)
  have hAl := hbudget.mono_left (inf_le_left : l' ≤ l)
  have hlogSq : Tendsto (fun i => Real.log (S i)^2 / Real.sqrt (S i : ℝ)) l (𝓝 0) := by
    have hl := Real.tendsto_log_atTop.comp hS'
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1/2) (by norm_num)).comp hl
    apply h.congr'
    filter_upwards [hS'.eventually_gt_atTop 0] with i hi
    change Real.log (S i)^(2 : ℝ)*Real.exp (-(1/2)*Real.log (S i)) = _
    rw [Real.rpow_two, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hi]
    simp only [div_eq_mul_inv]
    rw [← Real.exp_neg]
    congr 2
    ring
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlarge := eventually_inf_principal.mp
    (entropyFixedSizeMinimaxRisk_subthreshold_large n S hnl hSl hAl (show 0 < ε/2 by positivity))
  have hsmall := hlogSq.eventually (gt_mem_nhds hε)
  filter_upwards [hS'.eventually_ge_atTop 1, hlarge, hsmall] with i hs hi hlog
  let r := entropyFixedSizeMinimaxRisk (n i) (S i)
  let L := Real.log (S i : ℝ)
  have hs0 : 0 < (S i : ℝ) := zero_lt_one.trans_le hs
  have hsN : 0 < S i := by exact_mod_cast hs0
  have hL : 0 ≤ L := Real.log_nonneg hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity :
    0 ≤ (n i : ℝ)*Real.log (S i)/(S i : ℝ) * Real.sqrt r)]
  by_cases hc : i ∈ large
  · exact (hi hc).trans_lt (by linarith)
  · have hc' : (n i : ℝ) ≤ Real.sqrt (S i : ℝ) := le_of_not_gt hc
    have hroot : Real.sqrt r ≤ L :=
      (Real.sqrt_le_iff.mpr ⟨hL, entropyFixedSizeMinimaxRisk_le_log_sq hsN⟩)
    calc
      _ ≤ (n i : ℝ)*L/(S i : ℝ) * L :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
      _ ≤ Real.sqrt (S i : ℝ)*L/(S i : ℝ) * L := by gcongr
      _ = L^2/Real.sqrt (S i : ℝ) := by
        field_simp [(Real.sqrt_pos.mpr hs0).ne', hs0.ne']
        linear_combination L^2 * Real.sq_sqrt hs0.le
      _ < ε := hlog

/-- The second sub-threshold conclusion in Theorem 1, with the logarithm of the sample size. -/
theorem entropyFixedSizeMinimaxRisk_subthreshold_log_n {ι : Type*} {l : Filter ι}
    (n S : ι → ℕ) (hS : Tendsto S l atTop)
    (hbudget : Tendsto (fun i => (n i : ℝ)*Real.log (S i)/S i) l (𝓝 0)) :
    Tendsto (fun i => (n i : ℝ)*Real.log (n i)/(S i : ℝ) *
      Real.sqrt (entropyFixedSizeMinimaxRisk (n i) (S i))) l (𝓝 0) := by
  have h := entropyFixedSizeMinimaxRisk_subthreshold n S hS hbudget
  have hS' : Tendsto (fun i => (S i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hS
  have hlogN (i : ι) : 0 ≤ Real.log (n i : ℝ) := by
    rcases Nat.eq_zero_or_pos (n i) with hz | hp
    · simp [hz]
    · exact Real.log_nonneg (by exact_mod_cast hp)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun i => mul_nonneg
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hlogN i)) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  · filter_upwards [hS'.eventually_gt_atTop 0,
      (Real.tendsto_log_atTop.comp hS').eventually_ge_atTop 1,
      hbudget.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with i hs hL hb
    change (n i : ℝ)*Real.log (S i)/(S i : ℝ) < 1 at hb
    change 1 ≤ Real.log (S i : ℝ) at hL
    have hNS : (n i : ℝ) ≤ (S i : ℝ) :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hL).trans
        (by simpa using ((div_lt_iff₀ hs).mp hb).le)
    have hlog : Real.log (n i : ℝ) ≤ Real.log (S i) := by
      rcases Nat.eq_zero_or_pos (n i) with hz | hp
      · simpa only [hz, Nat.cast_zero, Real.log_zero] using (zero_le_one.trans hL)
      · exact Real.log_le_log (Nat.cast_pos.mpr hp) hNS
    gcongr

/-- The upper half of the normalized minimax asymptotic along arbitrary
bias-dominated trajectories with budgets bounded away from zero. -/
theorem entropyFixedSizeMinimaxRisk_biasDominated_upper {ι : Type*} {l : Filter ι}
    (n S : ι → ℕ) (hn : Tendsto n l atTop) (hS : Tendsto S l atTop)
    (hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (S i)^4/(S i : ℝ)^2) l (𝓝 0))
    {c : ℝ} (hc : 0 < c)
    (hbudget : ∀ᶠ i in l, c ≤ (n i : ℝ)*Real.log (S i)/S i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (n i : ℝ)*Real.log (S i)/(S i : ℝ) *
      Real.sqrt (entropyFixedSizeMinimaxRisk (n i) (S i)) ≤
      entropyApproximationConstant ((n i : ℝ)*Real.log (S i)/S i) + ε := by
  classical
  let A (i : ι) := (n i : ℝ)*Real.log (S i)/S i
  let R (i : ι) := A i * Real.sqrt (entropyFixedSizeMinimaxRisk (n i) (S i))
  let δ := ε/3
  have hδ : 0 < δ := by positivity
  have hδlt : entropyUniformApproximationConstant-δ < entropyUniformApproximationConstant := by linarith
  obtain ⟨b,hb⟩ := eventually_atTop.mp
    (entropyApproximationConstant_tendsto_uniform.eventually (lt_mem_nhds hδlt))
  let B := max c b
  have hB : entropyUniformApproximationConstant-δ < entropyApproximationConstant B :=
    hb B (le_max_right ..)
  have hU := entropyFixedSizeMinimaxRisk_infiniteBudget_upper n S hn hS hsmall hδ
  by_contra hcontra
  have hbad : ∃ᶠ i in l, i ∈ {i | entropyApproximationConstant (A i)+ε < R i} := by
    simpa only [Set.mem_setOf, not_le] using (not_eventually.mp hcontra)
  let bad : Set ι := {i | entropyApproximationConstant (A i)+ε < R i}
  letI : NeBot (l ⊓ 𝓟 bad) := frequently_mem_iff_neBot.mp hbad
  let U := Ultrafilter.of (l ⊓ 𝓟 bad)
  have hUl : (U : Filter ι) ≤ l := (Ultrafilter.of_le _).trans inf_le_left
  have hUb : (U : Filter ι) ≤ 𝓟 bad := (Ultrafilter.of_le _).trans inf_le_right
  have hbad' : ∀ᶠ i in (U : Filter ι), entropyApproximationConstant (A i)+ε < R i :=
    le_principal_iff.mp hUb
  have hCA : ∀ᶠ i in (U : Filter ι), A i ∈ Icc c B := by
    filter_upwards [hUl hbudget, hbad', hUl hU] with i hci hbi hUi
    refine ⟨hci, le_of_not_gt (fun hlt => ?_)⟩
    have hmo := entropyApproximationConstant_mono (hc.le.trans (le_max_left c b)) hlt.le
    change R i ≤ entropyUniformApproximationConstant + δ at hUi
    dsimp only [δ] at hUi hB
    linarith
  obtain ⟨a,ha,hta⟩ := (isCompact_Icc (a := c) (b := B)).ultrafilter_le_nhds' (U.map A) (by
    change ∀ᶠ i in (U : Filter ι), A i ∈ Icc c B
    exact hCA)
  have hA : Tendsto A (U : Filter ι) (𝓝 a) := by
    change Filter.map A (U : Filter ι) ≤ 𝓝 a
    simpa only [Ultrafilter.coe_map] using hta
  have ha0 : 0 < a := hc.trans_le ha.1
  have hAw : Tendsto A (U : Filter ι) (𝓝[Ioi 0] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hA,hCA.mono fun i hi => hc.trans_le hi.1⟩
  have hcont : Tendsto entropyApproximationConstant (𝓝[Ioi 0] a)
      (𝓝 (entropyApproximationConstant a)) := entropyApproximationConstant_continuousOn a ha0
  have hC := hcont.comp hAw
  have hClo := hC.eventually (lt_mem_nhds (show entropyApproximationConstant a-δ <
    entropyApproximationConstant a by linarith))
  have hR := entropyFixedSizeMinimaxRisk_finiteBudget_upper n S (hn.mono_left hUl)
    (hS.mono_left hUl) (hsmall.mono_left hUl) ha0 hA hδ
  have absurd' : ∀ᶠ _ in (U : Filter ι), False := by
    filter_upwards [hClo,hbad',hR] with i hci hbi hri
    change entropyApproximationConstant a-δ < entropyApproximationConstant (A i) at hci
    change R i ≤ entropyApproximationConstant a+δ at hri
    dsimp only [δ] at hci hri
    linarith
  exact (NeBot.ne (inferInstance : NeBot (U : Filter ι))) (eventually_false_iff_eq_bot.mp absurd')

/-- The printed log-sample normalization of the upper half of Theorem 1. -/
theorem entropyFixedSizeMinimaxRisk_biasDominated_log_n_upper {ι : Type*} {l : Filter ι}
    (n S : ι → ℕ) (hn : Tendsto n l atTop) (hS : Tendsto S l atTop)
    (hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (S i)^4/(S i : ℝ)^2) l (𝓝 0))
    {c : ℝ} (hc : 0 < c)
    (hbudget : ∀ᶠ i in l, c ≤ (n i : ℝ)*Real.log (S i)/S i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (n i : ℝ)*Real.log (n i)/(S i : ℝ) *
      Real.sqrt (entropyFixedSizeMinimaxRisk (n i) (S i)) ≤
      Real.log (n i)/Real.log (S i) *
        entropyApproximationConstant ((n i : ℝ)*Real.log (S i)/S i) + ε := by
  have hup := entropyFixedSizeMinimaxRisk_biasDominated_upper n S hn hS hsmall hc hbudget
    (show 0 < ε/2 by positivity)
  have hS' : Tendsto (fun i => (S i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hS
  filter_upwards [hup, hn.eventually_gt_atTop 0, hS'.eventually_gt_atTop 1,
    entropyAchievability_sampleSize_eventually_le n S hS hsmall] with i hU hni hsi hnS
  have hn0 : 0 < (n i : ℝ) := Nat.cast_pos.mpr hni
  have hS0 : 0 < (S i : ℝ) := zero_lt_one.trans hsi
  have hL : 0 < Real.log (S i : ℝ) := Real.log_pos hsi
  let ratio := Real.log (n i)/Real.log (S i)
  have hratio0 : 0 ≤ ratio := div_nonneg (Real.log_nonneg (by exact_mod_cast hni)) hL.le
  have hratio2 : ratio ≤ 2 := by
    rw [show ratio = Real.log (n i)/Real.log (S i) by rfl, div_le_iff₀ hL]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hn0 hnS
  have he : (n i : ℝ)*Real.log (n i)/(S i : ℝ) *
      Real.sqrt (entropyFixedSizeMinimaxRisk (n i) (S i)) = ratio *
      ((n i : ℝ)*Real.log (S i)/(S i : ℝ) * Real.sqrt (entropyFixedSizeMinimaxRisk (n i) (S i))) := by
    unfold ratio
    field_simp [hL.ne', hS0.ne']
  rw [he]
  refine (mul_le_mul_of_nonneg_left hU hratio0).trans ?_
  rw [mul_add]
  have hs := mul_le_mul_of_nonneg_right hratio2 (show 0 ≤ ε/2 by positivity)
  linarith

end FixedSizeAchievability

section FixedSizeConverse

open ProbabilityTheory Set

private theorem entropySmoothWitness_gap_range {a : ℝ≥0∞} {σ : SignedMeasure ℝ≥0}
    (hσ : IsSmoothSpectralWitnessAtBudget a σ) :
    ∃ b B : ℝ, 1 < b ∧ b ≤ B ∧ ∀ t ∉ Icc b B, poissonWitnessTransform σ t = 0 := by
  obtain ⟨b,B,hb,hbB,hs⟩ := hσ.2.2.2.2.1
  refine ⟨b,B,hb,hbB.le, fun t ht => ?_⟩
  by_contra hne
  exact ht (hs (subset_closure (Function.mem_support.mpr hne)))

private theorem entropySmoothWitness_gap_unit {a : ℝ≥0∞} {σ : SignedMeasure ℝ≥0}
    (hσ : IsSmoothSpectralWitnessAtBudget a σ) :
    ∀ t ∈ Icc (0 : ℝ) 1, witnessBesselTransform σ t = 0 := by
  obtain ⟨b,B,hb,_,hs⟩ := entropySmoothWitness_gap_range hσ
  intro t ht
  exact hs t (fun h => (not_le_of_gt (ht.2.trans_lt hb)) h.1)

private theorem entropySmoothWitness_priorTV_tendsto {ι : Type*} {l : Filter ι}
    (d : ι → ℕ) (hd : Tendsto d l atTop) (L w : ι → ℝ≥0)
    (hL : ∀ᶠ i in l, 0 < L i) (hLog : ∀ᶠ i in l, (L i : ℝ) = Real.log (d i+1 : ℕ))
    {a : ℝ≥0∞} {σ : SignedMeasure ℝ≥0} (hσ : IsSmoothSpectralWitnessAtBudget a σ)
    {η : ℝ≥0} (hη : 0 < η) (hηTV : σ.totalVariation.real univ+(η : ℝ) ≤ 1) :
    let P := entropyWitnessPriorPair σ η
    Tendsto (fun i => discreteMassTV (entropyPriorMixedCountMass (d := d i) (L i) (w i) P.1)
      (entropyPriorMixedCountMass (L i) (w i) P.2)) l (𝓝 0) := by
  intro P
  obtain ⟨b,B,hb,hbB,hgap⟩ := entropySmoothWitness_gap_range hσ
  have hzero : poissonWitnessTransform σ 0 = 0 :=
    entropySmoothWitness_gap_unit hσ 0 ⟨le_rfl,zero_le_one⟩
  obtain ⟨hp,hq⟩ := entropyWitnessPriorPair_probability σ η hzero hηTV
  letI : IsProbabilityMeasure P.1 := hp
  letI : IsProbabilityMeasure P.2 := hq
  have h := entropyWitnessPriors_product_tv_tendsto σ hb hbB hgap hσ.2.2.2.1 η hη hηTV
  have hS : Tendsto (fun i => d i+1) l atTop := tendsto_atTop_mono (fun i => Nat.le_succ (d i)) hd
  have h' := h.comp hS
  apply h'.congr'
  filter_upwards [hL,hLog] with i hLi hLogi
  have hp' := mixedPoissonMass_hasSum P.1 (show 0 < (L i : ℝ) from hLi)
  have hq' := mixedPoissonMass_hasSum P.2 (show 0 < (L i : ℝ) from hLi)
  have ha := ((tensorMass_summable hp'.summable (d i)).1.sub (tensorMass_summable hq'.summable (d i)).1).abs
  rw [entropyPriorMixedCountMass_tv_eq hLi _ _ _ ha]
  change discreteMassTV (tensorMass (n := d i+1-1) (mixedPoissonMass P.1 (Real.log (d i+1 : ℕ))))
    (tensorMass (mixedPoissonMass P.2 (Real.log (d i+1 : ℕ)))) = _
  rw [Nat.add_sub_cancel, hLogi]

/-- A single actual smooth spectral witness gives the stated asymptotic
minimax lower bound when the deterministic last weight has a positive margin. -/
theorem entropyFixedSizeMinimaxRisk_smoothWitness_lower {ι : Type*} {l : Filter ι}
    (n d : ι → ℕ) (hn : Tendsto n l atTop) (hd : Tendsto d l atTop)
    (hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (d i+1 : ℕ)^4/((d i+1 : ℕ) : ℝ)^2) l (𝓝 0))
    {a : ℝ≥0∞} {σ : SignedMeasure ℝ≥0} (hσ : IsSmoothSpectralWitnessAtBudget a σ)
    {η c : ℝ≥0} (hη : 0 < η) (hc : 0 < c)
    (hηTV : σ.totalVariation.real univ+(η : ℝ) ≤ 1)
    (hreserve : ∀ᶠ i in l, (∫ y : ℝ≥0, (y : ℝ) ∂σ.totalVariation)+(η : ℝ)/3+(c : ℝ) ≤
      (n i : ℝ)*Real.log (d i+1 : ℕ)/((d i+1 : ℕ) : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, |witnessIntegral σ entropyTarget_c0| - δ ≤
      (n i : ℝ)*Real.log (d i+1 : ℕ)/((d i+1 : ℕ) : ℝ) *
        Real.sqrt (entropyFixedSizeMinimaxRisk (n i) (d i+1)) := by
  let P := entropyWitnessPriorPair σ η
  have hzero : poissonWitnessTransform σ 0 = 0 :=
    entropySmoothWitness_gap_unit hσ 0 ⟨le_rfl,zero_le_one⟩
  obtain ⟨hp,hq⟩ := entropyWitnessPriorPair_probability σ η hzero hηTV
  letI : IsProbabilityMeasure P.1 := hp
  letI : IsProbabilityMeasure P.2 := hq
  have hσ2 : Integrable (fun y : ℝ≥0 => (y : ℝ)^2) σ.totalVariation := by
    simpa only [Real.rpow_two] using hσ.2.2.1 (2 : ℝ) (by norm_num)
  have hσ3 : Integrable (fun y : ℝ≥0 => (y : ℝ)^3) σ.totalVariation := by
    have h := hσ.2.2.1 (3 : ℝ) (by norm_num)
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num] at h
    simpa only [Real.rpow_natCast] using h
  have hσ1 : Integrable (fun y : ℝ≥0 => (y : ℝ)) σ.totalVariation := by
    simpa only [Real.rpow_one] using hσ.2.2.1 (1 : ℝ) le_rfl
  obtain ⟨⟨hμ,hμf⟩,⟨hν,hνf⟩⟩ := entropyWitnessPriorPair_memLp σ η hσ3
  obtain ⟨_,hm0,hfB⟩ := bessel_gap_entropy_pairing σ hσ2 (entropySmoothWitness_gap_unit hσ)
  let m := (∫ y : ℝ≥0, (y : ℝ) ∂σ.totalVariation)+(η : ℝ)/3
  have hm0' : 0 ≤ m := add_nonneg (integral_nonneg fun y => y.coe_nonneg) (by positivity)
  obtain ⟨hmeanP,hmeanQ⟩ := entropyWitnessPriorPair_mean σ η hσ1 (sub_eq_zero.mp hm0)
  let f (y : ℝ≥0) := (y : ℝ)*Real.log y
  have hfσ : Integrable f σ.totalVariation :=
    (entropyPrior_memLp_of_integrable_cube _ hσ3).2.integrable (by norm_num)
  have hfρ : Integrable f entropyHeavyTail :=
    (entropyPrior_memLp_of_integrable_cube _ entropyHeavyTail_integrable_cube).2.integrable (by norm_num)
  have hpair : |(∫ y, f y ∂P.1)-(∫ y, f y ∂P.2)|/2 = |witnessIntegral σ entropyTarget_c0| := by
    change |(∫ y, f y ∂(entropyWitnessPriorPair σ η).1)-
      (∫ y, f y ∂(entropyWitnessPriorPair σ η).2)|/2 = _
    rw [entropyWitnessPriorPair_integral_sub σ η f hfσ hfρ]
    change |2*witnessIntegral σ f|/2 = _
    rw [show witnessIntegral σ f = witnessIntegral σ entropyTarget_c0 from hfB,
      abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    ring
  let S (i : ι) := ((d i+1 : ℕ) : ℝ)
  let L (i : ι) := (Real.log (S i)).toNNReal
  let M (i : ι) := ((n i : ℝ)+(n i : ℝ)^(3/4 : ℝ))*(L i : ℝ)
  let w (i : ι) := (M i-(d i : ℝ)*m).toNNReal
  have hSp (i : ι) : 0 < S i := by unfold S; positivity
  have hS1 (i : ι) : 1 ≤ S i := by unfold S; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hS : Tendsto S l atTop := by
    have hd' : Tendsto (fun i => (d i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hd
    simpa only [S, Nat.cast_add, Nat.cast_one] using tendsto_atTop_add_const_right l 1 hd'
  have hLlog (i : ι) : (L i : ℝ) = Real.log (S i) := Real.coe_toNNReal _ (Real.log_nonneg (hS1 i))
  have hL1 : ∀ᶠ i in l, 1 ≤ (L i : ℝ) := by
    filter_upwards [(Real.tendsto_log_atTop.comp hS).eventually_ge_atTop 1] with i hi
    rw [hLlog]
    exact hi
  have hL0 : ∀ᶠ i in l, 0 < L i := hL1.mono fun i hi => (show 0 < (L i : ℝ) from zero_lt_one.trans_le hi)
  have hc' : 0 < (c : ℝ) := hc
  have hraw : ∀ᶠ i in l, (c : ℝ)*S i ≤ M i-(d i : ℝ)*m := by
    filter_upwards [hreserve] with i hi
    change m+(c : ℝ) ≤ (n i : ℝ)*Real.log (S i)/S i at hi
    have h := (le_div_iff₀ (hSp i)).mp hi
    have hdS : (d i : ℝ) ≤ S i := by unfold S; exact_mod_cast Nat.le_succ _
    have hdm := mul_le_mul_of_nonneg_right hdS hm0'
    unfold M
    rw [hLlog]
    nlinarith only [h,hdm,mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (n i) : 0 ≤ (n i : ℝ)) (3/4 : ℝ))
      (Real.log_nonneg (hS1 i))]
  have hWraw : ∀ᶠ i in l, (w i : ℝ) = M i-(d i : ℝ)*m := hraw.mono fun i hi =>
    Real.coe_toNNReal _ ((mul_pos hc' (hSp i)).le.trans hi)
  have hwlow : ∀ᶠ i in l, (c : ℝ)*S i ≤ (w i : ℝ) := by
    filter_upwards [hraw,hWraw] with i hi he
    rwa [he]
  have hwP : ∀ᶠ i in l, 0 < w i := hwlow.mono fun i hi =>
    (show 0 < (w i : ℝ) from (mul_pos hc' (hSp i)).trans_le hi)
  have hMlow : ∀ᶠ i in l, (c : ℝ)*S i ≤ M i := by
    filter_upwards [hraw] with i hi
    exact hi.trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hm0'))
  have hdn : ∀ᶠ i in l, (c : ℝ)*(d i : ℝ) ≤ (n i : ℝ)*(L i : ℝ) := by
    filter_upwards [hreserve] with i hi
    change m+(c : ℝ) ≤ (n i : ℝ)*Real.log (S i)/S i at hi
    have hm := (le_div_iff₀ (hSp i)).mp hi
    have hdS : (d i : ℝ) ≤ S i := by unfold S; exact_mod_cast Nat.le_succ _
    rw [hLlog]
    nlinarith only [hm, mul_le_mul_of_nonneg_left hdS hc'.le, mul_nonneg hm0' (hSp i).le]
  have hS_nat : Tendsto (fun i => d i+1) l atTop := tendsto_atTop_mono (fun i => Nat.le_succ (d i)) hd
  have hnS := entropyAchievability_sampleSize_eventually_le n (fun i => d i+1) hS_nat hsmall
  have hwlog : ∀ᶠ i in l, |Real.log (w i : ℝ)| ≤ 4*Real.log (S i) := by
    filter_upwards [hwlow, hWraw, hnS, hn.eventually_gt_atTop 0, hS.eventually_ge_atTop (1/(c : ℝ))] with
      i hwi hwe hni hnp hsi
    have h1 : 1 ≤ (w i : ℝ) :=
      ((div_le_iff₀ hc').mp hsi).trans (by simpa only [mul_comm] using hwi)
    have hwM : (w i : ℝ) ≤ M i := hwe.trans_le (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hm0'))
    have hg : (n i : ℝ)^(3/4 : ℝ) ≤ (n i : ℝ) :=
      Real.rpow_le_self_of_one_le (by exact_mod_cast hnp) (by norm_num)
    have hM' : M i ≤ 2*(S i)^2*Real.log (S i) := by
      unfold M
      rw [hLlog]
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (hS1 i))
      linarith
    have hlogS : 2*Real.log (S i) ≤ (S i)^2 := by
      have h := Real.log_le_sub_one_of_pos (hSp i)
      nlinarith [sq_nonneg (S i-1)]
    have hws : (w i : ℝ) ≤ (S i)^4 := by
      refine ((hwM.trans hM').trans ?_)
      calc
        _ = (S i)^2*(2*Real.log (S i)) := by ring
        _ ≤ (S i)^2*(S i)^2 := mul_le_mul_of_nonneg_left hlogS (sq_nonneg _)
        _ = _ := by ring
    rw [abs_of_nonneg (Real.log_nonneg h1)]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (zero_lt_one.trans_le h1) hws
  have hcp : ∀ᶠ i in l, (w i : ℝ)+(d i : ℝ)*(∫ y : ℝ≥0, (y : ℝ) ∂P.1) = M i := by
    filter_upwards [hWraw] with i hi
    change (w i : ℝ)+(d i : ℝ)*(∫ y : ℝ≥0, (y : ℝ) ∂(entropyWitnessPriorPair σ η).1) = _
    rw [hmeanP]
    change (w i : ℝ)+(d i : ℝ)*m = M i
    linarith only [hi]
  have hcq : ∀ᶠ i in l, (w i : ℝ)+(d i : ℝ)*(∫ y : ℝ≥0, (y : ℝ) ∂P.2) = M i := by
    filter_upwards [hWraw] with i hi
    change (w i : ℝ)+(d i : ℝ)*(∫ y : ℝ≥0, (y : ℝ) ∂(entropyWitnessPriorPair σ η).2) = _
    rw [hmeanQ]
    change (w i : ℝ)+(d i : ℝ)*m = _
    linarith only [hi]
  have htv := entropySmoothWitness_priorTV_tendsto d hd L w hL0 (Eventually.of_forall hLlog) hσ hη hηTV
  have h := entropyPriorLimitConverse_root_lower n d hn hd L w M P.1 P.2 hμ hν hμf hνf hc' hc'
    hL1 (Eventually.of_forall hLlog) hdn hMlow hwP hwlog (Eventually.of_forall fun _ => rfl) hcp hcq htv hδ
  change ∀ᶠ i in l, |(∫ y, f y ∂P.1)-(∫ y, f y ∂P.2)|/2-δ ≤ _ at h
  rwa [hpair] at h

/-- The matching lower limit at a positive finite moment budget. -/
theorem entropyFixedSizeMinimaxRisk_finiteBudget_lower {ι : Type*} {l : Filter ι}
    (n d : ι → ℕ) (hn : Tendsto n l atTop) (hd : Tendsto d l atTop)
    (hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (d i+1 : ℕ)^4/((d i+1 : ℕ) : ℝ)^2) l (𝓝 0))
    {a : ℝ} (ha : 0 < a) (hbudget : Tendsto (fun i => (n i : ℝ)*Real.log (d i+1 : ℕ)/(d i+1 : ℕ)) l (𝓝 a))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, entropyApproximationConstant a-ε ≤
      (n i : ℝ)*Real.log (d i+1 : ℕ)/(d i+1 : ℕ) * Real.sqrt (entropyFixedSizeMinimaxRisk (n i) (d i+1)) := by
  let vals := {v : ℝ | ∃ σ : SignedMeasure ℝ≥0, IsSmoothSpectralWitnessAtBudget (ENNReal.ofReal a) σ ∧
    v = witnessIntegral σ entropyTarget_c0}
  have hsup : entropyApproximationConstant a = sSup vals := entropyApproximationConstant_eq_smooth_signed_sup ha
  have hne : vals.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty] at hsup
    exact (entropyApproximationConstant_pos ha).ne' hsup
  obtain ⟨_,⟨σ,hσ,rfl⟩,hval⟩ := exists_lt_of_lt_csSup hne
    (show entropyApproximationConstant a-ε/2 < sSup vals by rw [← hsup]; linarith)
  let M := ∫ y : ℝ≥0, (y : ℝ) ∂σ.totalVariation
  have hM : M < a := by
    have h := hσ.2.1 ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal ha.le] at h
  let η : ℝ≥0 := (min ((1-σ.totalVariation.real univ)/2) (3*(a-M)/2)).toNNReal
  have hη0 : 0 < min ((1-σ.totalVariation.real univ)/2) (3*(a-M)/2) :=
    lt_min (by linarith [hσ.1]) (by linarith)
  have hη : 0 < η := Real.toNNReal_pos.mpr hη0
  have hηeq : (η : ℝ) = min ((1-σ.totalVariation.real univ)/2) (3*(a-M)/2) :=
    Real.coe_toNNReal _ hη0.le
  have hηTV : σ.totalVariation.real univ+(η : ℝ) ≤ 1 := by
    rw [hηeq]
    linarith [min_le_left ((1-σ.totalVariation.real univ)/2) (3*(a-M)/2),hσ.1]
  have hm : M+(η : ℝ)/3 < a := by
    rw [hηeq]
    linarith [min_le_right ((1-σ.totalVariation.real univ)/2) (3*(a-M)/2)]
  let c : ℝ≥0 := ((a-(M+(η : ℝ)/3))/2).toNNReal
  have hc' : 0 < (a-(M+(η : ℝ)/3))/2 := by linarith
  have hc : 0 < c := Real.toNNReal_pos.mpr hc'
  have hmargin : M+(η : ℝ)/3+(c : ℝ) < a := by
    rw [show (c : ℝ) = (a-(M+(η : ℝ)/3))/2 from Real.coe_toNNReal _ hc'.le]
    linarith
  have hres := (hbudget.eventually (lt_mem_nhds hmargin)).mono fun _ hi => hi.le
  have h := entropyFixedSizeMinimaxRisk_smoothWitness_lower n d hn hd hsmall hσ hη hc hηTV hres
    (show 0 < ε/2 by positivity)
  filter_upwards [h] with i hi
  have habs := le_abs_self (witnessIntegral σ entropyTarget_c0)
  linarith only [hi,hval,habs]

/-- The matching lower limit when the moment budget tends to infinity. -/
theorem entropyFixedSizeMinimaxRisk_infiniteBudget_lower {ι : Type*} {l : Filter ι}
    (n d : ι → ℕ) (hn : Tendsto n l atTop) (hd : Tendsto d l atTop)
    (hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (d i+1 : ℕ)^4/((d i+1 : ℕ) : ℝ)^2) l (𝓝 0))
    (hbudget : Tendsto (fun i => (n i : ℝ)*Real.log (d i+1 : ℕ)/(d i+1 : ℕ)) l atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, entropyUniformApproximationConstant-ε ≤
      (n i : ℝ)*Real.log (d i+1 : ℕ)/(d i+1 : ℕ) * Real.sqrt (entropyFixedSizeMinimaxRisk (n i) (d i+1)) := by
  let vals := {v : ℝ | ∃ σ : SignedMeasure ℝ≥0, IsSmoothSpectralWitnessAtBudget ⊤ σ ∧
    v = witnessIntegral σ entropyTarget_c0}
  have hsup : entropyUniformApproximationConstant = sSup vals := entropyUniformApproximationConstant_eq_smooth_signed_sup
  have hne : vals.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty] at hsup
    exact entropyUniformApproximationConstant_pos.ne' hsup
  obtain ⟨_,⟨σ,hσ,rfl⟩,hval⟩ := exists_lt_of_lt_csSup hne
    (show entropyUniformApproximationConstant-ε/2 < sSup vals by rw [← hsup]; linarith)
  let η : ℝ≥0 := ((1-σ.totalVariation.real univ)/2).toNNReal
  have hη0 : 0 < (1-σ.totalVariation.real univ)/2 := by linarith [hσ.1]
  have hη : 0 < η := Real.toNNReal_pos.mpr hη0
  have hηTV : σ.totalVariation.real univ+(η : ℝ) ≤ 1 := by
    rw [show (η : ℝ) = (1-σ.totalVariation.real univ)/2 from Real.coe_toNNReal _ hη0.le]
    linarith [hσ.1]
  have hres := hbudget.eventually_ge_atTop ((∫ y : ℝ≥0, (y : ℝ) ∂σ.totalVariation)+(η : ℝ)/3+1)
  have h := entropyFixedSizeMinimaxRisk_smoothWitness_lower n d hn hd hsmall hσ hη
    (show 0 < (1 : ℝ≥0) by norm_num) hηTV hres (show 0 < ε/2 by positivity)
  filter_upwards [h] with i hi
  have habs := le_abs_self (witnessIntegral σ entropyTarget_c0)
  linarith only [hi,hval,habs]

/-- Matching lower half along arbitrary bias-dominated budget trajectories. -/
theorem entropyFixedSizeMinimaxRisk_biasDominated_lower_succ {ι : Type*} {l : Filter ι}
    (n d : ι → ℕ) (hn : Tendsto n l atTop) (hd : Tendsto d l atTop)
    (hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (d i+1 : ℕ)^4/((d i+1 : ℕ) : ℝ)^2) l (𝓝 0))
    {c : ℝ} (hc : 0 < c)
    (hbudget : ∀ᶠ i in l, c ≤ (n i : ℝ)*Real.log (d i+1 : ℕ)/(d i+1 : ℕ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, entropyApproximationConstant ((n i : ℝ)*Real.log (d i+1 : ℕ)/(d i+1 : ℕ))-ε ≤
      (n i : ℝ)*Real.log (d i+1 : ℕ)/(d i+1 : ℕ) * Real.sqrt (entropyFixedSizeMinimaxRisk (n i) (d i+1)) := by
  classical
  let A (i : ι) := (n i : ℝ)*Real.log (d i+1 : ℕ)/(d i+1 : ℕ)
  let R (i : ι) := A i * Real.sqrt (entropyFixedSizeMinimaxRisk (n i) (d i+1))
  by_contra hcontra
  let bad : Set ι := {i | R i < entropyApproximationConstant (A i)-ε}
  have hbad : ∃ᶠ i in l, i ∈ bad := by simpa only [bad, Set.mem_ofPred, not_le] using (not_eventually.mp hcontra)
  letI : NeBot (l ⊓ 𝓟 bad) := frequently_mem_iff_neBot.mp hbad
  let U := Ultrafilter.of (l ⊓ 𝓟 bad)
  have hUl : (U : Filter ι) ≤ l := (Ultrafilter.of_le _).trans inf_le_left
  have hUb : (U : Filter ι) ≤ 𝓟 bad := (Ultrafilter.of_le _).trans inf_le_right
  have hbad' : ∀ᶠ i in (U : Filter ι), R i < entropyApproximationConstant (A i)-ε := le_principal_iff.mp hUb
  have hlow : ∀ᶠ i in (U : Filter ι), c ≤ A i := hUl hbudget
  suffices habsurd : ∀ᶠ _ in (U : Filter ι), False from
    (NeBot.ne (inferInstance : NeBot (U : Filter ι))) (eventually_false_iff_eq_bot.mp habsurd)
  by_cases hInf : Tendsto A (U : Filter ι) atTop
  · have hl := entropyFixedSizeMinimaxRisk_infiniteBudget_lower n d (hn.mono_left hUl)
      (hd.mono_left hUl) (hsmall.mono_left hUl) hInf (show 0 < ε/2 by positivity)
    filter_upwards [hbad',hl,hlow] with i hi hri hci
    have hC := entropyApproximationConstant_le_uniform (hc.le.trans hci)
    change entropyUniformApproximationConstant-ε/2 ≤ R i at hri
    linarith only [hi,hri,hC,hε]
  · rw [tendsto_atTop] at hInf
    obtain ⟨b,hb⟩ := not_forall.mp hInf
    have hhigh : ∀ᶠ i in (U : Filter ι), A i < b := by
      let s : Set ι := {i | b ≤ A i}
      have h : sᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr (show s ∉ U from hb)
      change ∀ᶠ i in (U : Filter ι), i ∈ sᶜ at h
      exact h.mono (fun i hi => lt_of_not_ge hi)
    have hbox : ∀ᶠ i in (U : Filter ι), A i ∈ Icc c b := by
      filter_upwards [hlow,hhigh] with i hi hj using ⟨hi,hj.le⟩
    obtain ⟨a,ha,hta⟩ := (isCompact_Icc (a := c) (b := b)).ultrafilter_le_nhds' (U.map A) (by
      change ∀ᶠ i in (U : Filter ι), A i ∈ Icc c b
      exact hbox)
    have hA : Tendsto A (U : Filter ι) (𝓝 a) := by
      change Filter.map A (U : Filter ι) ≤ 𝓝 a
      simpa only [Ultrafilter.coe_map] using hta
    have ha0 : 0 < a := hc.trans_le ha.1
    have hAw : Tendsto A (U : Filter ι) (𝓝[Ioi 0] a) :=
      tendsto_nhdsWithin_iff.mpr ⟨hA,hlow.mono fun _ hi => hc.trans_le hi⟩
    have hcont : Tendsto entropyApproximationConstant (𝓝[Ioi 0] a)
        (𝓝 (entropyApproximationConstant a)) := entropyApproximationConstant_continuousOn a ha0
    have hC := (hcont.comp hAw).eventually (gt_mem_nhds (show entropyApproximationConstant a <
      entropyApproximationConstant a+ε/3 by linarith))
    have hl := entropyFixedSizeMinimaxRisk_finiteBudget_lower n d (hn.mono_left hUl)
      (hd.mono_left hUl) (hsmall.mono_left hUl) ha0 hA (show 0 < ε/3 by positivity)
    filter_upwards [hbad',hl,hC] with i hbi hri hci
    change entropyApproximationConstant a-ε/3 ≤ R i at hri
    change entropyApproximationConstant (A i) < entropyApproximationConstant a+ε/3 at hci
    linarith only [hbi,hri,hci,hε]

/-- The exact normalized Shannon minimax asymptotic of Theorem 1 in its
printed logarithm-of-sample-size normalization. -/
theorem entropyFixedSizeMinimaxRisk_biasDominated_asymptotic {ι : Type*} {l : Filter ι}
    (n S : ι → ℕ) (hn : Tendsto n l atTop) (hS : Tendsto S l atTop)
    (hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (S i)^4/(S i : ℝ)^2) l (𝓝 0))
    {c : ℝ} (hc : 0 < c)
    (hbudget : ∀ᶠ i in l, c ≤ (n i : ℝ)*Real.log (S i)/S i) :
    Tendsto (fun i => (n i : ℝ)*Real.log (n i)/(S i : ℝ) *
      Real.sqrt (entropyFixedSizeMinimaxRisk (n i) (S i)) -
      Real.log (n i)/Real.log (S i) * entropyApproximationConstant ((n i : ℝ)*Real.log (S i)/S i)) l (𝓝 0) := by
  let d (i : ι) := S i-1
  have hd : Tendsto d l atTop := by
    rw [tendsto_atTop]
    intro N
    filter_upwards [hS.eventually_ge_atTop (N+1)] with i hi
    unfold d
    omega
  have hEq : ∀ᶠ i in l, d i+1 = S i := by
    filter_upwards [hS.eventually_gt_atTop 0] with i hi
    unfold d
    omega
  have hsmall' : Tendsto (fun i => (n i : ℝ)*Real.log (d i+1 : ℕ)^4/((d i+1 : ℕ) : ℝ)^2) l (𝓝 0) :=
    hsmall.congr' (hEq.mono fun i hi => by dsimp only; rw [hi])
  have hbudget' : ∀ᶠ i in l, c ≤ (n i : ℝ)*Real.log (d i+1 : ℕ)/(d i+1 : ℕ) := by
    filter_upwards [hbudget,hEq] with i hi he
    rwa [he]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hup := entropyFixedSizeMinimaxRisk_biasDominated_upper n S hn hS hsmall hc hbudget
    (show 0 < ε/4 by positivity)
  have hlo := entropyFixedSizeMinimaxRisk_biasDominated_lower_succ n d hn hd hsmall' hc hbudget'
    (show 0 < ε/4 by positivity)
  have hS' : Tendsto (fun i => (S i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hS
  filter_upwards [hup,hlo,hEq,hn.eventually_gt_atTop 0,hS'.eventually_gt_atTop 1,
    entropyAchievability_sampleSize_eventually_le n S hS hsmall] with i hui hli hie hni hsi hnS
  rw [hie] at hli
  have hn0 : 0 < (n i : ℝ) := Nat.cast_pos.mpr hni
  have hS0 : 0 < (S i : ℝ) := zero_lt_one.trans hsi
  have hL : 0 < Real.log (S i : ℝ) := Real.log_pos hsi
  let ratio := Real.log (n i)/Real.log (S i)
  have hratio0 : 0 ≤ ratio := div_nonneg (Real.log_nonneg (by exact_mod_cast hni)) hL.le
  have hratio2 : ratio ≤ 2 := by
    rw [show ratio = Real.log (n i)/Real.log (S i) by rfl, div_le_iff₀ hL]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hn0 hnS
  let A := (n i : ℝ)*Real.log (S i)/(S i : ℝ)
  let R := Real.sqrt (entropyFixedSizeMinimaxRisk (n i) (S i))
  let C := entropyApproximationConstant A
  change C-ε/4 ≤ A*R at hli
  change A*R ≤ C+ε/4 at hui
  have hErr : |A*R-C| ≤ ε/4 := abs_le.mpr ⟨by linarith only [hli], by linarith only [hui]⟩
  have he : (n i : ℝ)*Real.log (n i)/(S i : ℝ)*R-ratio*C = ratio*(A*R-C) := by
    unfold ratio A
    field_simp [hL.ne', hS0.ne'] <;> ring
  change dist ((n i : ℝ)*Real.log (n i)/(S i : ℝ)*R-ratio*C) 0 < ε
  rw [Real.dist_eq, sub_zero, he, abs_mul, abs_of_nonneg hratio0]
  exact ((mul_le_mul hratio2 hErr (abs_nonneg _) (by norm_num)).trans_lt (by linarith))

end FixedSizeConverse

section MinimaxScalingRegimes

open Set

/-- The approximation constant on the compactified budget range, with the paper's value at zero. -/
noncomputable def entropyCompactBudgetConstant (a : ℝ≥0∞) : ℝ :=
  if a = ⊤ then entropyUniformApproximationConstant
  else if a = 0 then 0 else entropyApproximationConstant a.toReal

theorem entropyCompactBudgetConstant_ofReal {a : ℝ} (ha : 0 < a) :
    entropyCompactBudgetConstant (ENNReal.ofReal a) = entropyApproximationConstant a := by
  simp only [entropyCompactBudgetConstant, ENNReal.ofReal_ne_top, ite_eq_right (show ENNReal.ofReal a ≠ 0
    from (ENNReal.ofReal_pos.mpr ha).ne'), ite_false, ENNReal.toReal_ofReal ha.le]

/-- Continuity on positive compactified budgets, including the infinite endpoint. -/
theorem entropyCompactBudgetConstant_continuousAt {a : ℝ≥0∞} (ha : 0 < a) :
    ContinuousAt entropyCompactBudgetConstant a := by
  by_cases htop : a = ⊤
  · subst a
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨B,hB⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp entropyApproximationConstant_tendsto_uniform ε hε)
    let b := ENNReal.ofReal (max B 1)
    have hb : b < ⊤ := ENNReal.ofReal_lt_top
    filter_upwards [lt_mem_nhds hb] with x hx
    by_cases hxtop : x = ⊤
    · simp [hxtop, entropyCompactBudgetConstant, hε]
    · have hx' : b < x := hx
      have hxo : b.toReal < x.toReal := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hxtop).mpr hx'
      have hb' : b.toReal = max B 1 := ENNReal.toReal_ofReal ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_right ..))
      have hx0 : 0 < x.toReal := zero_lt_one.trans_le ((le_max_right B (1 : ℝ)).trans (hb'.symm.trans_le hxo.le))
      have hxn : x ≠ 0 := by intro he; simp [he] at hx0
      have hBx : B ≤ x.toReal := (le_max_left B (1 : ℝ)).trans (hb'.symm.trans_le hxo.le)
      simpa only [entropyCompactBudgetConstant, hxtop, hxn, ite_false, ite_true] using hB _ hBx
  · have ha' : 0 < a.toReal := ENNReal.toReal_pos ha.ne' htop
    have hC : ContinuousAt entropyApproximationConstant a.toReal :=
      (entropyApproximationConstant_continuousOn a.toReal ha').continuousAt (Ioi_mem_nhds ha')
    have he : entropyApproximationConstant ∘ ENNReal.toReal =ᶠ[𝓝 a] entropyCompactBudgetConstant := by
      filter_upwards [lt_mem_nhds ha,gt_mem_nhds (lt_top_iff_ne_top.mpr htop)] with x hx hy
      have hx' : 0 < x := hx
      have hy' : x < ⊤ := hy
      simp only [entropyCompactBudgetConstant, hx'.ne', hy'.ne, ite_false, Function.comp_apply]
    exact (hC.comp (ENNReal.continuousAt_toReal htop)).congr he

/-- The phase coordinates appearing in Corollary 1. -/
noncomputable def entropyScalingPhase (n S : ℕ → ℕ) (i : ℕ) : ℝ≥0∞ × ℝ :=
  (ENNReal.ofReal ((n i : ℝ)*Real.log (S i)/S i), Real.log (n i)/Real.log (S i))

/-- The actual normalized fixed-sample Shannon minimax root risk. -/
noncomputable def entropyScalingRisk (n S : ℕ → ℕ) (i : ℕ) : ℝ :=
  (n i : ℝ)*Real.log (n i)/(S i : ℝ)*Real.sqrt (entropyFixedSizeMinimaxRisk (n i) (S i))

/-- The manuscript's compact set of all subsequential phase pairs. -/
def entropyScalingLimitPairs (n S : ℕ → ℕ) : Set (ℝ≥0∞ × ℝ) :=
  {x | MapClusterPt x atTop (entropyScalingPhase n S)}

/-- The exact risk value attached to a phase pair in Corollary 1. -/
noncomputable def entropyScalingLimitValue (p : ℝ≥0∞ × ℝ) : ℝ :=
  p.2 * entropyCompactBudgetConstant p.1

/-- Exact subsequential phase set and least and greatest possible limits in Corollary 1. -/
theorem entropyScalingLimitPairs_liminf_limsup (n S : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) (hS : Tendsto S atTop atTop)
    (hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (S i)^4/(S i : ℝ)^2) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c)
    (hbudget : ∀ᶠ i in atTop, c ≤ (n i : ℝ)*Real.log (S i)/S i) :
    IsCompact (entropyScalingLimitPairs n S) ∧ (entropyScalingLimitPairs n S).Nonempty ∧
    (entropyScalingLimitPairs n S ⊆ (univ : Set ℝ≥0∞) ×ˢ Icc (1 : ℝ) 2) ∧
    IsLeast (entropyScalingLimitValue '' entropyScalingLimitPairs n S) (liminf (entropyScalingRisk n S) atTop) ∧
    IsGreatest (entropyScalingLimitValue '' entropyScalingLimitPairs n S) (limsup (entropyScalingRisk n S) atTop) := by
  let K := (Ici (ENNReal.ofReal c)) ×ˢ Icc (0 : ℝ) 2
  let z := entropyScalingPhase n S
  let r := entropyScalingRisk n S
  let F := entropyScalingLimitValue
  have hKc : IsClosed K := isClosed_Ici.prod isClosed_Icc
  have hK : IsCompact K := isClosed_Ici.isCompact.prod isCompact_Icc
  have hS' : Tendsto (fun i => (S i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hS
  have hphase : ∀ᶠ i in atTop, Real.log (n i)/Real.log (S i) ∈ Icc (0 : ℝ) 2 := by
    filter_upwards [hn.eventually_gt_atTop 0,hS'.eventually_gt_atTop 1,
      entropyAchievability_sampleSize_eventually_le n S hS hsmall] with i hni hsi hnS
    have hn0 : 0 < (n i : ℝ) := Nat.cast_pos.mpr hni
    have hL := Real.log_pos hsi
    refine ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hni)) hL.le, ?_⟩
    rw [div_le_iff₀ hL]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hn0 hnS
  have hzK : ∀ᶠ i in atTop, z i ∈ K := by
    filter_upwards [hbudget,hphase] with i hi hp
    exact ⟨ENNReal.ofReal_le_ofReal hi,hp⟩
  have hFc : ContinuousOn F K := by
    intro p hp
    have hp0 : 0 < p.1 := (ENNReal.ofReal_pos.mpr hc).trans_le hp.1
    exact (continuous_snd.continuousAt.mul
      ((entropyCompactBudgetConstant_continuousAt hp0).comp continuous_fst.continuousAt)).continuousWithinAt
  have herr : Tendsto (fun i => r i-F (z i)) atTop (𝓝 0) := by
    have he := entropyFixedSizeMinimaxRisk_biasDominated_asymptotic n S hn hS hsmall hc hbudget
    apply he.congr'
    filter_upwards [hbudget] with i hi
    unfold r F z entropyScalingRisk entropyScalingLimitValue entropyScalingPhase
    rw [entropyCompactBudgetConstant_ofReal (hc.trans_le hi)]
  obtain ⟨hC,hNE⟩ := entropyTrajectory_clusterSet_compact hK hKc z hzK
  have himage := entropyTrajectory_clusterSet_image hK hKc z r hzK F hFc herr
  have hphase' : entropyScalingLimitPairs n S ⊆ (univ : Set ℝ≥0∞) ×ˢ Icc (1 : ℝ) 2 := by
    intro p hp
    have hpK := hKc.mem_of_mapClusterPt hp hzK
    refine ⟨mem_univ _,?_,hpK.2.2⟩
    by_contra hbelow
    have hp1 : p.2 < 1 := lt_of_not_ge hbelow
    have hε : 0 < (1-p.2)/2 := by linarith
    have hs := entropyLogRatio_eventually_ge_one_sub n S hn hS hc hε hbudget
    have hp' : MapClusterPt p.2 atTop (fun i => (z i).2) := hp.continuousAt_comp continuous_snd.continuousAt
    have hlow : p.2 ∈ Ici (1-(1-p.2)/2) := isClosed_Ici.mem_of_mapClusterPt hp' hs
    change 1-(1-p.2)/2 ≤ p.2 at hlow
    linarith
  have hFbound : ∀ᶠ i in atTop, F (z i) ≤ 2 := by
    filter_upwards [hbudget,hphase] with i hi hp
    change (Real.log (n i)/Real.log (S i)) *
      entropyCompactBudgetConstant (ENNReal.ofReal ((n i : ℝ)*Real.log (S i)/S i)) ≤ 2
    have hpos := hc.trans_le hi
    rw [entropyCompactBudgetConstant_ofReal hpos]
    exact (mul_le_of_le_one_right hp.1 (entropyApproximationConstant_le_one hpos.le)).trans hp.2
  have hRup : IsBoundedUnder (· ≤ ·) atTop r := by
    refine ⟨3, ?_⟩
    change ∀ᶠ i in atTop, r i ≤ 3
    filter_upwards [hFbound,herr.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with i hi he
    change r i-F (z i) < 1 at he
    linarith
  have hRlow : IsBoundedUnder (· ≥ ·) atTop r := by
    refine ⟨0,?_⟩
    change ∀ᶠ i in atTop, 0 ≤ r i
    filter_upwards [hn.eventually_gt_atTop 0] with i hni
    have hlog : 0 ≤ Real.log (n i : ℝ) := Real.log_nonneg (by exact_mod_cast hni)
    unfold r entropyScalingRisk
    positivity
  refine ⟨hC,hNE,hphase',?_⟩
  change IsLeast (F '' {x | MapClusterPt x atTop z}) (liminf r atTop) ∧
    IsGreatest (F '' {x | MapClusterPt x atTop z}) (limsup r atTop)
  rw [← himage]
  exact ⟨isLeast_mapClusterPt_liminf hRup.isCoboundedUnder_ge hRlow,
    isGreatest_mapClusterPt_limsup hRlow.isCoboundedUnder_le hRup⟩

/-- The threshold regime in Corollary 1 has phase one and limit `C(a)`. -/
theorem entropyScalingRisk_tendsto_finiteBudget (n S : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) (hS : Tendsto S atTop atTop)
    (hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (S i)^4/(S i : ℝ)^2) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) (hbudget : Tendsto (fun i => (n i : ℝ)*Real.log (S i)/S i) atTop (𝓝 a)) :
    Tendsto (fun i => Real.log (n i)/Real.log (S i)) atTop (𝓝 1) ∧
      Tendsto (entropyScalingRisk n S) atTop (𝓝 (entropyApproximationConstant a)) := by
  have hphase := entropyLogRatio_finiteBudget_tendsto_one n S hn hS ha hbudget
  have hC : ContinuousAt entropyApproximationConstant a :=
    (entropyApproximationConstant_continuousOn a ha).continuousAt (Ioi_mem_nhds ha)
  have hh := (hphase.mul (hC.tendsto.comp hbudget))
  rw [one_mul] at hh
  have hlow := (hbudget.eventually (lt_mem_nhds (show a/2 < a by linarith))).mono fun _ hi => hi.le
  have he := entropyFixedSizeMinimaxRisk_biasDominated_asymptotic n S hn hS hsmall
    (show 0 < a/2 by positivity) hlow
  refine ⟨hphase,?_⟩
  have h := he.add hh
  rw [zero_add] at h
  apply h.congr
  intro i
  unfold entropyScalingRisk
  simp only [Function.comp_apply, sub_add_cancel]

/-- With diverging budget and a convergent logarithmic phase, the normalized
risk has the exact polynomial super-threshold limit. -/
theorem entropyScalingRisk_tendsto_infiniteBudget (n S : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) (hS : Tendsto S atTop atTop)
    (hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (S i)^4/(S i : ℝ)^2) atTop (𝓝 0))
    (hbudget : Tendsto (fun i => (n i : ℝ)*Real.log (S i)/S i) atTop atTop)
    {α : ℝ} (hphase : Tendsto (fun i => Real.log (n i)/Real.log (S i)) atTop (𝓝 α)) :
    Tendsto (entropyScalingRisk n S) atTop (𝓝 (α*entropyUniformApproximationConstant)) := by
  have hh := hphase.mul (entropyApproximationConstant_tendsto_uniform.comp hbudget)
  have he := entropyFixedSizeMinimaxRisk_biasDominated_asymptotic n S hn hS hsmall
    (show 0 < (1 : ℝ) by norm_num) (hbudget.eventually_ge_atTop 1)
  have h := he.add hh
  rw [zero_add] at h
  apply h.congr
  intro i
  unfold entropyScalingRisk
  simp only [Function.comp_apply, sub_add_cancel]

private theorem entropyScalingRisk_infiniteBudget_uniform_asymptotic (n S : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) (hS : Tendsto S atTop atTop)
    (hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (S i)^4/(S i : ℝ)^2) atTop (𝓝 0))
    (hbudget : Tendsto (fun i => (n i : ℝ)*Real.log (S i)/S i) atTop atTop) :
    Tendsto (fun i => entropyScalingRisk n S i -
      Real.log (n i)/Real.log (S i)*entropyUniformApproximationConstant) atTop (𝓝 0) := by
  let r := entropyScalingRisk n S
  let A (i : ℕ) := (n i : ℝ)*Real.log (S i)/S i
  let b (i : ℕ) := Real.log (n i)/Real.log (S i)
  let C := entropyUniformApproximationConstant
  have he := entropyFixedSizeMinimaxRisk_biasDominated_asymptotic n S hn hS hsmall
    (show 0 < (1 : ℝ) by norm_num) (hbudget.eventually_ge_atTop 1)
  change Tendsto (fun i => r i-b i*entropyApproximationConstant (A i)) atTop (𝓝 0) at he
  have hc := (entropyApproximationConstant_tendsto_uniform.comp hbudget).sub (tendsto_const_nhds (x := C))
  change Tendsto (fun i => entropyApproximationConstant (A i)-C) atTop (𝓝 (C-C)) at hc
  rw [sub_self] at hc
  have hS' : Tendsto (fun i => (S i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hS
  have hphase : ∀ᶠ i in atTop, b i ∈ Icc (0 : ℝ) 2 := by
    filter_upwards [hn.eventually_gt_atTop 0,hS'.eventually_gt_atTop 1,
      entropyAchievability_sampleSize_eventually_le n S hS hsmall] with i hni hsi hnS
    have hn0 : 0 < (n i : ℝ) := Nat.cast_pos.mpr hni
    have hL := Real.log_pos hsi
    refine ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hni)) hL.le, ?_⟩
    unfold b
    rw [div_le_iff₀ hL]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hn0 hnS
  have hProd : Tendsto (fun i => b i*(entropyApproximationConstant (A i)-C)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have ht := Metric.tendsto_nhds.mp hc (ε/2) (by positivity)
    filter_upwards [ht,hphase] with i hi hp
    rw [Real.dist_eq, sub_zero] at hi ⊢
    rw [abs_mul, abs_of_nonneg hp.1]
    exact (mul_le_mul_of_nonneg_right hp.2 (abs_nonneg _)).trans_lt (by linarith)
  have h := he.add hProd
  rw [zero_add] at h
  apply h.congr
  intro i
  change r i-b i*entropyApproximationConstant (A i)+b i*(entropyApproximationConstant (A i)-C) = _
  change _ = r i-b i*C
  ring

/-- In the diverging-budget regime the normalized risk has a limit exactly when
its logarithmic phase has a limit, and their ratio is the infinite-budget constant. -/
theorem entropyScalingRisk_infiniteBudget_tendsto_iff (n S : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) (hS : Tendsto S atTop atTop)
    (hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (S i)^4/(S i : ℝ)^2) atTop (𝓝 0))
    (hbudget : Tendsto (fun i => (n i : ℝ)*Real.log (S i)/S i) atTop atTop) (α : ℝ) :
    Tendsto (entropyScalingRisk n S) atTop (𝓝 (α*entropyUniformApproximationConstant)) ↔
      Tendsto (fun i => Real.log (n i)/Real.log (S i)) atTop (𝓝 α) := by
  refine ⟨fun hr => ?_, entropyScalingRisk_tendsto_infiniteBudget n S hn hS hsmall hbudget⟩
  let C := entropyUniformApproximationConstant
  have he := entropyScalingRisk_infiniteBudget_uniform_asymptotic n S hn hS hsmall hbudget
  have hC : C ≠ 0 := entropyUniformApproximationConstant_pos.ne'
  have h := (hr.sub he).div_const C
  change Tendsto _ atTop (𝓝 ((α*C-0)/C)) at h
  rw [sub_zero, mul_div_cancel_right₀ _ hC] at h
  apply h.congr
  intro i
  change (entropyScalingRisk n S i-(entropyScalingRisk n S i-Real.log (n i)/Real.log (S i)*C))/C = _
  field_simp [hC] <;> ring

/-- Every existing normalized limit in the diverging-budget regime lies
between the two extremes in Corollary 1. -/
theorem entropyScalingRisk_infiniteBudget_limit_mem_Icc (n S : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) (hS : Tendsto S atTop atTop)
    (hsmall : Tendsto (fun i => (n i : ℝ)*Real.log (S i)^4/(S i : ℝ)^2) atTop (𝓝 0))
    (hbudget : Tendsto (fun i => (n i : ℝ)*Real.log (S i)/S i) atTop atTop)
    {r : ℝ} (hr : Tendsto (entropyScalingRisk n S) atTop (𝓝 r)) :
    r ∈ Icc entropyUniformApproximationConstant (2*entropyUniformApproximationConstant) := by
  let C := entropyUniformApproximationConstant
  have hC : 0 < C := entropyUniformApproximationConstant_pos
  have he : r/C*C = r := div_mul_cancel₀ _ hC.ne'
  have hb := (entropyScalingRisk_infiniteBudget_tendsto_iff n S hn hS hsmall hbudget (r/C)).mp (he.symm ▸ hr)
  have hhi : r/C ≤ 2 := by
    apply le_of_tendsto hb
    have hS' : Tendsto (fun i => (S i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hS
    filter_upwards [hn.eventually_gt_atTop 0,hS'.eventually_gt_atTop 1,
      entropyAchievability_sampleSize_eventually_le n S hS hsmall] with i hni hsi hnS
    have hn0 : 0 < (n i : ℝ) := Nat.cast_pos.mpr hni
    change Real.log (n i)/Real.log (S i) ≤ 2
    rw [div_le_iff₀ (Real.log_pos hsi)]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hn0 hnS
  have hlo : 1 ≤ r/C := by
    by_contra h
    have hε : 0 < (1-r/C)/2 := by linarith
    have hh := entropyLogRatio_eventually_ge_one_sub n S hn hS (show (0 : ℝ) < 1 by norm_num)
      hε (hbudget.eventually_ge_atTop 1)
    have hh' := le_of_tendsto_of_tendsto tendsto_const_nhds hb hh
    linarith
  exact ⟨by simpa only [one_mul] using (le_div_iff₀ hC).mp hlo, (div_le_iff₀ hC).mp hhi⟩

/-- The three sample sizes printed in Corollary 1 have their exact normalized limits. -/
theorem entropyScalingRisk_examples :
    Tendsto (entropyScalingRisk id id) atTop (𝓝 entropyUniformApproximationConstant) ∧
    Tendsto (entropyScalingRisk entropyScalingPolynomialSamples id) atTop
      (𝓝 ((3/2)*entropyUniformApproximationConstant)) ∧
    Tendsto (entropyScalingRisk entropyScalingNearlyQuadraticSamples id) atTop
      (𝓝 (2*entropyUniformApproximationConstant)) := by
  obtain ⟨hLsmall,hLbudget,hLphase⟩ := entropyScalingLinear_limits
  obtain ⟨hP,hPsmall,hPbudget,hPphase⟩ := entropyScalingPolynomial_limits
  obtain ⟨hQ,hQsmall,hQbudget,hQphase⟩ := entropyScalingNearlyQuadratic_limits
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_mul] using (entropyScalingRisk_tendsto_infiniteBudget id id
      tendsto_id tendsto_id hLsmall hLbudget hLphase)
  · exact entropyScalingRisk_tendsto_infiniteBudget _ id hP tendsto_id hPsmall hPbudget hPphase
  · exact entropyScalingRisk_tendsto_infiniteBudget _ id hQ tendsto_id hQsmall hQbudget hQphase

/-- Alternation of the two extreme trajectories in the exact nonconvergence example. -/
noncomputable def entropyScalingAlternatingSamples (S : ℕ) : ℕ :=
  if Even S then S else entropyScalingNearlyQuadraticSamples S

/-- The alternating trajectory satisfies all stated asymptotic regime hypotheses
and has no normalized fixed-size entropy minimax risk limit. -/
theorem entropyScalingRisk_alternating_not_tendsto :
    Tendsto entropyScalingAlternatingSamples atTop atTop ∧
    Tendsto (fun S : ℕ => (entropyScalingAlternatingSamples S : ℝ)*Real.log S^4/(S : ℝ)^2) atTop (𝓝 0) ∧
    Tendsto (fun S : ℕ => (entropyScalingAlternatingSamples S : ℝ)*Real.log S/S) atTop atTop ∧
    ¬ ∃ r : ℝ, Tendsto (entropyScalingRisk entropyScalingAlternatingSamples id) atTop (𝓝 r) := by
  obtain ⟨hLsmall,hLbudget,_⟩ := entropyScalingLinear_limits
  obtain ⟨hQ,hQsmall,hQbudget,_⟩ := entropyScalingNearlyQuadratic_limits
  have Hn : Tendsto entropyScalingAlternatingSamples atTop atTop := by
    exact (tendsto_id.if' (p := Even) hQ).congr fun i => by
      simp [entropyScalingAlternatingSamples]
  have Hsmall : Tendsto (fun S : ℕ => (entropyScalingAlternatingSamples S : ℝ)*Real.log S^4/(S : ℝ)^2)
      atTop (𝓝 0) :=
    (hLsmall.if' (p := Even) hQsmall).congr fun i => by
      by_cases h : Even i <;> simp [entropyScalingAlternatingSamples,h]
  have Hbudget : Tendsto (fun S : ℕ => (entropyScalingAlternatingSamples S : ℝ)*Real.log S/S) atTop atTop :=
    (hLbudget.if' (p := Even) hQbudget).congr fun i => by
      by_cases h : Even i <;> simp [entropyScalingAlternatingSamples,h]
  refine ⟨Hn,Hsmall,Hbudget,?_⟩
  rintro ⟨r,hr⟩
  let evenSub (i : ℕ) := 2*i
  let oddSub (i : ℕ) := 2*i+1
  have hEven : StrictMono evenSub := by intro i j hij; unfold evenSub; omega
  have hOdd : StrictMono oddSub := by intro i j hij; unfold oddSub; omega
  have hrEven : Tendsto (entropyScalingRisk entropyScalingAlternatingSamples id ∘ evenSub) atTop
      (𝓝 entropyUniformApproximationConstant) :=
    (entropyScalingRisk_examples.1.comp hEven.tendsto_atTop).congr fun i => by
      simp [entropyScalingRisk, entropyScalingAlternatingSamples, evenSub, even_two_mul]
  have hrOdd : Tendsto (entropyScalingRisk entropyScalingAlternatingSamples id ∘ oddSub) atTop
      (𝓝 (2*entropyUniformApproximationConstant)) :=
    (entropyScalingRisk_examples.2.2.comp hOdd.tendsto_atTop).congr fun i => by
      simp [entropyScalingRisk, entropyScalingAlternatingSamples, oddSub, Nat.not_even_two_mul_add_one]
  have h₁ := tendsto_nhds_unique hrEven (hr.comp hEven.tendsto_atTop)
  have h₂ := tendsto_nhds_unique hrOdd (hr.comp hOdd.tendsto_atTop)
  linarith only [h₁,h₂,entropyUniformApproximationConstant_pos]

end MinimaxScalingRegimes

open scoped ContDiff in
/-- Appendix B. Strict smooth witnesses approach the actual finite-budget
constant, without a pre-existing margin or enlarged gap. -/
theorem exists_smoothCosineWitness_near_constant {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    ∃ τ : SignedMeasure ℝ, ∃ L U : ℝ,
      1 < L ∧ L < U ∧ τ.map (fun r => -r) = τ ∧ τ.totalVariation Set.univ < 1 ∧
      Integrable (fun r : ℝ => r^2) τ.totalVariation ∧ (∫ r : ℝ, r^2 ∂τ.totalVariation) < 4*a ∧
      ContDiff ℝ ∞ (realSignedCosineTransform τ) ∧
      (∀ s, |s| ≤ L → realSignedCosineTransform τ s = 0) ∧
      (∀ s, U < |s| → realSignedCosineTransform τ s = 0) ∧
      entropyApproximationConstant a - η < realCosineTail τ 1 := by
  have he := entropyApproximationConstant_eq_cosine_gap_budget_sup ha.le
  have hne : (realCosineGapBudgetValues a).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty] at he
    exact (entropyApproximationConstant_pos ha).ne' he
  have hv : entropyApproximationConstant a - η/2 < sSup (realCosineGapBudgetValues a) := by
    rw [← he]
    linarith
  obtain ⟨_,⟨ν,heven,hn,hi,hm,hgap,rfl⟩,hval⟩ := exists_lt_of_lt_csSup hne hv
  obtain ⟨τ,L,U,hL,hU,ht,hv',hi',hm',hf,hl,hu,hnear⟩ :=
    exists_smoothCosineWitness_near ν heven (fun s hs => hgap s (abs_le.mp hs))
      hn hi ha hm (half_pos hη)
  exact ⟨τ,L,U,hL,hU,ht,hv',hi',hm',hf,hl,hu,by linarith [(abs_lt.mp hnear).1]⟩

run_cmd do
  for result in #[``tendsto_of_bernstein_sandwich, ``besselKernel_taylor,
      ``besselKernel_abs_le_one, ``entropyTarget_zero, ``entropyTarget_abs_le_one,
      ``angularCosIntegral_continuous, ``angularCosIntegral_tendsto_zero, ``besselKernel_continuous,
      ``besselKernel_tendsto_zero, ``entropyTarget_continuous, ``entropyTarget_tendsto_zero, ``besselKernel_lipschitz_entropyCoordinate,
      ``besselKernel_lipschitz_frequency, ``entropyTargetTruncated_abs_error, ``besselKernel_rational_certificate,
      ``entropyTargetTruncated_lipschitz, ``entropyTarget_rational_certificate, ``besselKernel_c0_rational_approximation,
      ``subunitBesselSpan_subset_rational_closure, ``exists_entropyApproximation_rational_affine,
      ``exists_planarFourierWitness_near, ``computableSpectrumInverse_six_derivatives,
      ``computableSpectrumInverse_abs_le_sixth, ``computableSpectrumInverse_tail,
      ``exists_smoothCosineWitness_near_strict,
      ``besselKernel_c0, ``entropyTarget_c0, ``entropyKernelIntegrand,
      ``entropyKernelConstant, ``entropyKernelIntegrand_integrable, ``bessel_entropy_kernel_identity,
      ``bessel_entropy_kernel_split, ``bernstein_hat_weight, ``bernstein_weight_tail,
      ``bernsteinCosineEntropy_expansion, ``bernsteinCosineEntropy_uniform_absolute,
      ``bernsteinFejerWindow_cos_scaled, ``bernsteinFejer_window_moment,
      ``bernsteinFejer_window_low_mode, ``bernsteinFejer_window_high_mode, ``bernsteinFejer_density_pairing,
      ``bernsteinPolynomialError, ``bernsteinBestPolynomialError, ``bernstein_polynomial_window_zero,
      ``bernsteinWeightedEntropy_abs_le_error, ``bernsteinWeightedEntropy_eq_tail,
      ``bernsteinCosineTail_le, ``entropyUniformApproximationConstant_le_bernstein,
      ``bernsteinUnitFejer_fourier, ``bernsteinFejer_modulated_periodization,
      ``bernsteinFejer_periodization_mass, ``bernsteinFejer_cos_periodization,
      ``exists_riesz_pair_compact_mass, ``exists_bernsteinPolynomial_dual_pair,
      ``bernstein_dual_cosine_moment_zero, ``bernsteinPeriodizedMeasure_mass,
      ``bernsteinPeriodizedMeasure_integral, ``bernsteinPeriodizedMeasure_cosine,
      ``bernsteinPeriodizedSigned_variation, ``bernsteinPeriodizedSigned_cosine,
      ``bernsteinPeriodizedSigned_gap, ``bernsteinPeriodizedSigned_tail,
      ``bernstein_entropy_cosine_moment_tail, ``bernstein_le_entropyUniformApproximationConstant,
      ``entropyBernstein_sandwich, ``entropyBernstein_tendsto,
      ``bernsteinFejerWindow_eq, ``bernsteinFejerWindow_mem_Icc, ``bernsteinFejerWindow_cos_mul,
      ``bernsteinUpperDensity_dominates, ``bernsteinGridHat_gap_mass,
      ``bernsteinUpperDensity_gap_mass, ``bernsteinUpperDensity_excess,
      ``momentNorm_eq_affine_majorant, ``exists_rational_strict_momentNorm_majorant,
      ``witnessIntegral, ``witnessBesselTransform, ``bessel_gap_entropy_pairing,
      ``witnessBesselTransform_continuous, ``witness_gap_iff, ``witness_entropyTarget_spectral,
      ``cosineAngularAverage_spectral_gap_iff, ``cosineAngularAverage_spectral_tail,
      ``signedCosineProfile_angular, ``witnessBesselTransform_cosineAngular,
      ``witnessBesselTransform_cosine_gap_iff, ``witness_entropyTarget_cosine_tail,
      ``signedRadiusMeasure_map_squared, ``signedRadiusMeasure_even,
      ``signedRadiusMeasure_totalVariation, ``signedRadiusMeasure_map_inverse,
      ``realSignedCosineTransform_radius, ``realCosineTail_dilate, ``realCosineGapValues_scale,
      ``realCosineGapValues_sSup_scale, ``realCosineGapValues_one_eq_signed,
      ``entropyUniformApproximationConstant_cosine_gap_scaled, ``realCosineGapBudgetValues,
      ``signedRadiusMeasure_totalVariation_map_squared, ``signedRadiusMeasure_integrable_sq_iff,
      ``signedRadiusMeasure_sq_moment, ``entropyApproximationConstant_eq_cosine_gap_budget_sup,
      ``exists_smoothCosineWitness_near_constant,
      ``integral_abs_le_momentNorm, ``momentNorm_nonneg, ``momentNorm_le_uniform,
      ``momentNorm_le_of_affine, ``momentNorm_mono, ``momentNorm_budget_scale,
      ``momentNorm_tendsto_zero_of_eval_zero,
      ``subunitBesselSpan, ``entropyApproximationConstant, ``entropyUniformApproximationConstant,
      ``momentSeminorm, ``exists_supportingFunctional,
      ``exists_entropyApproximation_supportingFunctional,
      ``exists_entropyUniformApproximation_supportingFunctional,
      ``entropyApproximationConstant_nonneg, ``entropyApproximationConstant_le_one,
      ``entropyApproximationConstant_mono, ``entropyApproximationConstant_budget_scale,
      ``entropyApproximationConstant_le_uniform, ``entropyApproximationConstant_continuousOn,
      ``entropyApproximationConstant_tendsto_zero, ``momentNorm_le_of_integrals,
      ``witnessIntegral_le_momentNorm, ``exists_signed_witness_of_momentLaw,
      ``momentNorm_eq_signed_sup, ``witnessEntropyTarget_le_approximationConstant,
      ``witnessVariation_mass_le_one_of_tests, ``witnessMomentBudget_of_momentNorm_tests,
      ``exists_signedRiesz_zeroAtInfty, ``entropyApproximationConstant_eq_signed_sup,
      ``entropyUniformApproximationConstant_eq_signed_sup,
      ``radialWitnessProjection_map_volume, ``spectralWitness_sSup_eq_smooth,
      ``exists_smoothSpectralWitness_near, ``entropyApproximationConstant_eq_smooth_signed_sup,
      ``entropyUniformApproximationConstant_eq_smooth_signed_sup,
      ``exists_positiveSpectralWitness_at_one, ``entropyApproximationConstant_pos,
      ``entropyUniformApproximationConstant_pos, ``entropyApproximationConstant_tendsto_uniform,
      ``ordinaryLaguerre_integrable_poisson, ``ordinaryLaguerre_poisson_eq_series,
      ``laguerrePoisson_unbiased, ``szegoLaguerreBound, ``ordinaryLaguerre_abs_le_exp,
      ``laguerreEntropyEstimator_split, ``laguerreAffineEstimator_poisson,
      ``laguerreEntropyEstimator_normalized_variance, ``witness_poissonMixture_discrepancy,
      ``laguerreEntropyEstimator_poisson_expectation, ``laguerreEntropyEstimator_poisson_bias,
      ``entropyEmpirical_abs_average_le_momentNorm, ``laguerreEntropyEstimator_normalized_poisson_bias_bound,
      ``poissonProduct_normalized_meanSquare_eq, ``laguerreEntropyEstimator_normalized_poisson_mse_bound,
      ``entropyWordPrefix_measurePreserving, ``entropyAveragedPrefix_sq_risk_le,
      ``entropyPoissonClock_histogram_eq_product, ``entropyFiniteShannon_mem,
      ``entropyPoissonFixedEstimator_normalized_risk_le, ``laguerreEntropyEstimator_fixed_size_risk_bound,
      ``mixedPoissonMass_discrepancy_tail_log, ``mixedPoissonMass_negPrior_denominator,
      ``mixedPoissonMass_chiSquare_asymptotic, ``entropyWitnessPriors_product_tv_tendsto,
      ``entropyFixedSizeMinimaxRisk_nonneg, ``entropyFixedSizeMinimaxRisk_le_log_sq,
      ``entropyPoissonClock_chernoff, ``entropyPoissonClock_paper_tail,
      ``entropyPoissonClock_normalized_overflow_tendsto,
      ``entropyFixedSizeMinimaxRisk_laguerre_le,
      ``entropyFixedSizeMinimaxRisk_eventually_le_laguerre,
      ``entropyFixedSizeMinimaxRisk_finiteBudget_upper,
      ``entropyFixedSizeMinimaxRisk_infiniteBudget_upper,
      ``entropyFixedSizeMinimaxRisk_subthreshold,
      ``entropyFixedSizeMinimaxRisk_subthreshold_log_n,
      ``entropyFixedSizeMinimaxRisk_biasDominated_upper,
      ``entropyFixedSizeMinimaxRisk_biasDominated_log_n_upper,
      ``entropyFixedSizeMinimaxRisk_smoothWitness_lower,
      ``entropyFixedSizeMinimaxRisk_finiteBudget_lower,
      ``entropyFixedSizeMinimaxRisk_infiniteBudget_lower,
      ``entropyFixedSizeMinimaxRisk_biasDominated_lower_succ,
      ``entropyFixedSizeMinimaxRisk_biasDominated_asymptotic,
      ``entropyCompactBudgetConstant_continuousAt,
      ``entropyScalingLimitPairs_liminf_limsup, ``entropyScalingRisk_tendsto_finiteBudget,
      ``entropyScalingRisk_tendsto_infiniteBudget,
      ``entropyScalingRisk_infiniteBudget_tendsto_iff, ``entropyScalingRisk_infiniteBudget_limit_mem_Icc,
      ``entropyScalingRisk_examples, ``entropyScalingRisk_alternating_not_tendsto,
      ``spectrumWindow, ``spectrumWindow_smooth, ``spectrumWindow_eval,
      ``spectrumWindow_quotient, ``spectrumWindow_bound,
      ``realCosineTail_shrink, ``exists_strictCosineWitness_near, ``exists_smoothCosineWitness_near,
      ``exists_rat_polynomial_Icc,
      ``exists_rat_polynomial_iteratedDeriv_Icc,
      ``exists_computableSpectrum_Csix,
      ``spectrum_endpoints,
      ``inverseEnvelope_integrable,
      ``bandInverse, ``bandInverse_continuous, ``bandInverse_decay,
      ``exists_computableSpectrum_weighted] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
