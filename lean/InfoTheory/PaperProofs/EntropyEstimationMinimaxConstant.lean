import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.FieldSimp
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.AngularDecay

/-! Scalar and kernel estimates for the sharp entropy estimation constant. -/

open Filter MeasureTheory
open scoped Topology NNReal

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

run_cmd do
  for result in #[``tendsto_of_bernstein_sandwich, ``besselKernel_taylor,
      ``besselKernel_abs_le_one, ``entropyTarget_zero, ``entropyTarget_abs_le_one,
      ``angularCosIntegral_continuous, ``angularCosIntegral_tendsto_zero, ``besselKernel_continuous,
      ``besselKernel_tendsto_zero, ``entropyTarget_continuous, ``entropyTarget_tendsto_zero,
      ``besselKernel_c0, ``entropyTarget_c0] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
