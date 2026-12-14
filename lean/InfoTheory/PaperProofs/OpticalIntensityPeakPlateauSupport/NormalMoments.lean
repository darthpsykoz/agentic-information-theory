import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Standard-normal lower truncated moments in the optical channel's unit-noise coordinates. -/

namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

noncomputable def normalPdf (z : ℝ) : ℝ := gaussianPDFReal 0 1 z

noncomputable def normalCdf (z : ℝ) : ℝ := ∫ t in Iic z, normalPdf t

theorem normalPdf_formula (z : ℝ) :
    normalPdf z = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
  simp only [normalPdf, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

theorem normalPdf_pos (z : ℝ) : 0 < normalPdf z :=
  gaussianPDFReal_pos 0 1 z one_ne_zero

theorem hasDerivAt_normalPdf (z : ℝ) : HasDerivAt normalPdf (-z * normalPdf z) z := by
  have he : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2) (-z) z := by
    convert ((hasDerivAt_id z).pow 2).const_mul (-(1 / 2 : ℝ)) using 1 <;> simp <;> ring
  convert (he.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹) using 1
  · ext t
    rw [normalPdf_formula]
  · rw [normalPdf_formula]
    ring

theorem continuous_normalPdf : Continuous normalPdf :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_normalPdf z).continuousAt

theorem integrable_normalPdf : Integrable normalPdf := integrable_gaussianPDFReal 0 1

theorem integral_normalPdf : ∫ z, normalPdf z = 1 :=
  integral_gaussianPDFReal_eq_one 0 one_ne_zero

theorem hasDerivAt_normalCdf (z : ℝ) : HasDerivAt normalCdf (normalPdf z) z := by
  have he : normalCdf = fun b => normalCdf 0 + ∫ t in (0 : ℝ)..b, normalPdf t := by
    ext b
    unfold normalCdf
    rw [← intervalIntegral.integral_Iic_sub_Iic integrable_normalPdf.integrableOn
      integrable_normalPdf.integrableOn]
    ring
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right
    integrable_normalPdf.intervalIntegrable
    continuous_normalPdf.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_normalPdf.continuousAt).const_add _

theorem normalCdf_pos (z : ℝ) : 0 < normalCdf z := by
  unfold normalCdf
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun t => (normalPdf_pos t).le)
    integrable_normalPdf.integrableOn]
  have hs : Function.support normalPdf = Set.univ := by
    ext t
    simp [(normalPdf_pos t).ne']
  rw [hs, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have h := measure_mono (μ := volume) (show Ioc (z - 1) z ⊆ Iic z from fun _ ht => ht.2)
  rw [Real.volume_Ioc] at h
  exact (ENNReal.ofReal_pos.mpr (by linarith)).trans_le h

theorem integrable_normalPdf_mul (n : ℕ) : Integrable (fun z => z ^ n * normalPdf z) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)
    (s := n) (by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n))).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  simpa only [normalPdf_formula, Real.rpow_natCast, mul_left_comm, mul_assoc] using h

theorem normalPdf_polynomial_tendsto_atBot (n : ℕ) :
    Tendsto (fun z => z ^ n * normalPdf z) atBot (𝓝 0) := by
  have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1/2) (by norm_num) (n : ℝ)).mono_left
    (show (atBot : Filter ℝ) ≤ cocompact ℝ by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have he : Tendsto (fun z => |z ^ n * normalPdf z|) atBot (𝓝 0) := by
    simpa only [normalPdf_formula, abs_mul, abs_pow, Real.rpow_natCast, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_left_comm, mul_assoc, mul_zero] using
      h.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  simpa only [Real.norm_eq_abs] using he

theorem normalCdf_tendsto_atBot : Tendsto normalCdf atBot (𝓝 0) :=
  tendsto_integral_Iic_zero tendsto_id

/-- The first lower truncated standard-normal moment. -/
theorem normal_firstMoment_Iic (a : ℝ) : ∫ z in Iic a, z * normalPdf z = -normalPdf a := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto'
    (f := fun z => -normalPdf z) (f' := fun z => z * normalPdf z) (a := a) (m := 0)
    (fun z _ => by
      change HasDerivAt (-normalPdf) _ z
      simpa using (hasDerivAt_normalPdf z).neg)
    (by simpa using (integrable_normalPdf_mul 1).integrableOn (s := Iic a))
    (by simpa using (normalPdf_polynomial_tendsto_atBot 0).neg)
  simpa using h

/-- The second lower truncated standard-normal moment. -/
theorem normal_secondMoment_Iic (a : ℝ) :
    ∫ z in Iic a, z ^ 2 * normalPdf z = normalCdf a - a * normalPdf a := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto'
    (f := fun z => normalCdf z - z * normalPdf z) (f' := fun z => z ^ 2 * normalPdf z)
    (a := a) (m := 0)
    (fun z _ => by
      convert (hasDerivAt_normalCdf z).sub ((hasDerivAt_id z).mul (hasDerivAt_normalPdf z)) using 1
      try rfl
      simp [id]
      ring)
    (integrable_normalPdf_mul 2).integrableOn
    (by simpa using normalCdf_tendsto_atBot.sub (normalPdf_polynomial_tendsto_atBot 1))
  simpa using h

theorem normalPdf_polynomial_tendsto_atTop (n : ℕ) :
    Tendsto (fun z => z ^ n * normalPdf z) atTop (𝓝 0) := by
  have he : ∀ z : ℝ, normalPdf (-z) = normalPdf z := by
    intro z
    simp only [normalPdf_formula, neg_sq]
  have h := (normalPdf_polynomial_tendsto_atBot n).comp tendsto_neg_atTop_atBot
  have h' := h.const_mul ((-1 : ℝ) ^ n)
  convert h' using 1
  · ext z
    simp only [Function.comp_apply, he, show (-z)^n = (-1 : ℝ)^n * z^n by rw [← mul_pow, neg_one_mul]]
    symm
    rw [← mul_assoc, ← mul_assoc, ← mul_pow]
    norm_num
  · simp

theorem normalCdf_tendsto_atTop : Tendsto normalCdf atTop (𝓝 1) := by
  have h := (aecover_Iic (μ := volume) (tendsto_id : Tendsto (fun z : ℝ => z) atTop atTop)).integral_tendsto_of_countably_generated
    integrable_normalPdf
  rwa [integral_normalPdf] at h

theorem normal_firstMoment : ∫ z, z * normalPdf z = 0 := by
  have h := (aecover_Iic (μ := volume) (tendsto_id : Tendsto (fun z : ℝ => z) atTop atTop)).integral_tendsto_of_countably_generated
    (by simpa using integrable_normalPdf_mul 1 : Integrable (fun z => z * normalPdf z))
  simp_rw [normal_firstMoment_Iic] at h
  exact tendsto_nhds_unique h (by simpa using (normalPdf_polynomial_tendsto_atTop 0).neg)

theorem normal_secondMoment : ∫ z, z ^ 2 * normalPdf z = 1 := by
  have h := (aecover_Iic (μ := volume) (tendsto_id : Tendsto (fun z : ℝ => z) atTop atTop)).integral_tendsto_of_countably_generated
    (integrable_normalPdf_mul 2)
  simp_rw [normal_secondMoment_Iic] at h
  exact tendsto_nhds_unique h (by simpa using normalCdf_tendsto_atTop.sub (normalPdf_polynomial_tendsto_atTop 1))

private theorem polynomial_split (a b c z : ℝ) :
    (a + b * z + c * z ^ 2) * normalPdf z =
      a * normalPdf z + b * (z * normalPdf z) + c * (z ^ 2 * normalPdf z) := by ring

theorem integrable_normal_quadratic (a b c : ℝ) :
    Integrable (fun z => (a + b * z + c * z^2) * normalPdf z) := by
  have h₁ : Integrable (fun z => z * normalPdf z) := by simpa using integrable_normalPdf_mul 1
  apply (((integrable_normalPdf.const_mul a).add (h₁.const_mul b)).add
    ((integrable_normalPdf_mul 2).const_mul c)).congr
  exact ae_of_all _ fun z => (polynomial_split a b c z).symm

theorem integral_normal_quadratic (a b c : ℝ) :
    ∫ z, (a + b * z + c * z^2) * normalPdf z = a + c := by
  have h₁ : Integrable (fun z => z * normalPdf z) := by simpa using integrable_normalPdf_mul 1
  simp_rw [polynomial_split]
  have hsum : Integrable (fun z => a * normalPdf z + b * (z * normalPdf z)) :=
        ((integrable_normalPdf.const_mul a).add (h₁.const_mul b)).congr (ae_of_all _ fun _ => rfl)
  rw [integral_add hsum ((integrable_normalPdf_mul 2).const_mul c),
    integral_add (integrable_normalPdf.const_mul a) (h₁.const_mul b)]
  simp [integral_const_mul, integral_normalPdf, normal_firstMoment, normal_secondMoment]

theorem integral_normal_quadratic_Iic (a b c t : ℝ) :
    ∫ z in Iic t, (a + b * z + c * z^2) * normalPdf z =
      a * normalCdf t - b * normalPdf t + c * (normalCdf t - t * normalPdf t) := by
  have h₁ : IntegrableOn (fun z => z * normalPdf z) (Iic t) := by
    simpa using (integrable_normalPdf_mul 1).integrableOn (s := Iic t)
  have h₀ : IntegrableOn normalPdf (Iic t) := integrable_normalPdf.integrableOn
  have h₂ : IntegrableOn (fun z => z^2 * normalPdf z) (Iic t) := (integrable_normalPdf_mul 2).integrableOn
  simp_rw [polynomial_split]
  have hsum : IntegrableOn (fun z => a * normalPdf z + b * (z * normalPdf z)) (Iic t) :=
        ((h₀.const_mul a).add (h₁.const_mul b)).congr (ae_of_all _ fun _ => rfl)
  rw [integral_add hsum (h₂.const_mul c),
    integral_add (h₀.const_mul a) (h₁.const_mul b)]
  simp only [integral_const_mul, normal_firstMoment_Iic, normal_secondMoment_Iic]
  change a * normalCdf t + b * -normalPdf t + _ = _
  ring

/-- Every standard-normal law truncated from above has strictly positive variance. -/
theorem normal_truncated_variance_pos (t : ℝ) :
    0 < 1 - (normalPdf t / normalCdf t) * (t + normalPdf t / normalCdf t) := by
  let r := normalPdf t / normalCdf t
  let k := fun z : ℝ => (z + r)^2 * normalPdf z
  have hq : k = fun z => (r ^ 2 + (2 * r) * z + 1 * z ^ 2) * normalPdf z := by
    ext z
    dsimp [k]
    ring
  have hint : IntegrableOn k (Iic t) := by
    rw [hq]
    exact (integrable_normal_quadratic _ _ _).integrableOn
  have hpos : 0 < ∫ z in Iic t, k z := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (normalPdf_pos z).le) hint]
    let b := min t (-r)
    have hle : Ioo (b - 1) b ⊆ Iic t ∩ Function.support k := by
      intro z hz
      have hzt : z < t := hz.2.trans_le (min_le_left _ _)
      have hzr : z < -r := hz.2.trans_le (min_le_right _ _)
      refine ⟨hzt.le, ?_⟩
      exact (mul_pos (sq_pos_of_ne_zero (by linarith : z + r ≠ 0)) (normalPdf_pos z)).ne'
    have hm := measure_mono (μ := volume.restrict (Iic t)) (fun z hz => (hle hz).2)
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr (fun z hz => (hle hz).1),
      Real.volume_Ioo] at hm
    exact (ENNReal.ofReal_pos.mpr (by linarith)).trans_le hm
  rw [hq, integral_normal_quadratic_Iic] at hpos
  have he : normalPdf t = r * normalCdf t := by dsimp [r]; field_simp [(normalCdf_pos t).ne']
  rw [he] at hpos
  have h : 0 < normalCdf t * (1 - r * (t + r)) := by
    convert hpos using 1
    ring
  exact pos_of_mul_pos_right h (normalCdf_pos t).le

theorem normalCdf_abs_mul_tendsto_atBot (n : ℕ) :
    Tendsto (fun t => |t| ^ n * normalCdf t) atBot (𝓝 0) := by
  have hnorm : Integrable (fun z => |z| ^ n * normalPdf z) := by
    have h := (integrable_normalPdf_mul n).norm
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (normalPdf_pos _)] using h
  have hlim : Tendsto (fun t : ℝ => ∫ z in Iic t, |z| ^ n * normalPdf z) atBot (𝓝 0) :=
    tendsto_integral_Iic_zero tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun t => mul_nonneg (by positivity) (normalCdf_pos t).le) ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  rw [normalCdf, ← integral_const_mul]
  refine setIntegral_mono_on (integrable_normalPdf.const_mul _).integrableOn hnorm.integrableOn
    measurableSet_Iic fun z hz => ?_
  have hz' : z ≤ t := hz
  rw [abs_of_nonpos (hz'.trans ht), abs_of_nonpos ht]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) n)
    (normalPdf_pos z).le

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
