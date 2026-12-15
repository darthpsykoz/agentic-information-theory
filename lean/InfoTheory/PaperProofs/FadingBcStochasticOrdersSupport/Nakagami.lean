import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! First-order stochastic comparison of the Nakagami squared-gain laws. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

noncomputable def gammaNormalizer (a r : ℝ) : ℝ := r ^ a / Real.Gamma a

theorem gammaNormalizer_pos {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    0 < gammaNormalizer a r :=
  div_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos ha)

noncomputable def gammaRatio (a₁ a₂ r₁ r₂ s : ℝ) : ℝ :=
  (gammaNormalizer a₁ r₁ / gammaNormalizer a₂ r₂) *
    (s ^ (a₁ - a₂) * Real.exp ((r₂ - r₁) * s))

theorem gammaPDFReal_ratio {a₁ a₂ r₁ r₂ s : ℝ}
    (ha₂ : 0 < a₂) (hr₂ : 0 < r₂) (hs : 0 < s) :
    gammaPDFReal a₁ r₁ s = gammaRatio a₁ a₂ r₁ r₂ s * gammaPDFReal a₂ r₂ s := by
  have hpow : s ^ (a₁ - a₂) * s ^ (a₂ - 1) = s ^ (a₁ - 1) := by
    rw [← Real.rpow_add hs]
    congr 1
    ring
  have hexp : Real.exp ((r₂ - r₁) * s) * Real.exp (-(r₂ * s)) =
      Real.exp (-(r₁ * s)) := by rw [← Real.exp_add]; congr 1; ring
  have hscale :
      (gammaNormalizer a₁ r₁ / gammaNormalizer a₂ r₂) * gammaNormalizer a₂ r₂ =
        gammaNormalizer a₁ r₁ :=
    div_mul_cancel₀ _ (gammaNormalizer_pos ha₂ hr₂).ne'
  unfold gammaRatio
  change gammaPDFReal a₁ r₁ s = _ * gammaPDFReal a₂ r₂ s
  rw [show gammaPDFReal a₁ r₁ s =
      gammaNormalizer a₁ r₁ * s ^ (a₁ - 1) * Real.exp (-(r₁ * s)) by
        simp [gammaPDFReal, gammaNormalizer, hs.le],
      show gammaPDFReal a₂ r₂ s =
      gammaNormalizer a₂ r₂ * s ^ (a₂ - 1) * Real.exp (-(r₂ * s)) by
        simp [gammaPDFReal, gammaNormalizer, hs.le]]
  rw [show (gammaNormalizer a₁ r₁ / gammaNormalizer a₂ r₂) *
        (s ^ (a₁ - a₂) * Real.exp ((r₂ - r₁) * s)) *
          (gammaNormalizer a₂ r₂ * s ^ (a₂ - 1) * Real.exp (-(r₂ * s))) =
        ((gammaNormalizer a₁ r₁ / gammaNormalizer a₂ r₂) * gammaNormalizer a₂ r₂) *
          (s ^ (a₁ - a₂) * s ^ (a₂ - 1)) *
          (Real.exp ((r₂ - r₁) * s) * Real.exp (-(r₂ * s))) by ring,
    hscale, hpow, hexp]

private theorem gammaRatio_mono {a₁ a₂ r₁ r₂ : ℝ}
    (ha₂ : 0 < a₂) (ha : a₂ ≤ a₁) (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    MonotoneOn (gammaRatio a₁ a₂ r₁ r₂) (Set.Ioi 0) := by
  intro s hs t _ hst
  unfold gammaRatio
  apply mul_le_mul_of_nonneg_left
  · apply mul_le_mul
    · exact Real.rpow_le_rpow hs.le hst (sub_nonneg.mpr ha)
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst (sub_nonneg.mpr hr))
    · exact Real.exp_nonneg _
    · exact Real.rpow_nonneg (hs.le.trans hst) _
  · exact div_nonneg (gammaNormalizer_pos (ha₂.trans_le ha) hr₁).le
      (gammaNormalizer_pos ha₂ (hr₁.trans_le hr)).le

theorem gammaMeasure_below_zero {a r : ℝ} : gammaMeasure a r (Set.Iic 0) = 0 := by
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iic,
    ← setLIntegral_congr Iio_ae_eq_Iic]
  exact lintegral_gammaPDF_of_nonpos le_rfl

private theorem gamma_pdf_le_on {a₁ a₂ r₁ r₂ : ℝ} {A : Set ℝ}
    (hA : MeasurableSet A) (hle : ∀ᵐ s ∂volume.restrict A,
      gammaPDFReal a₁ r₁ s ≤ gammaPDFReal a₂ r₂ s) :
    gammaMeasure a₁ r₁ A ≤ gammaMeasure a₂ r₂ A := by
  rw [gammaMeasure, gammaMeasure, withDensity_apply _ hA, withDensity_apply _ hA]
  exact lintegral_mono_ae (hle.mono fun _ h => ENNReal.ofReal_le_ofReal h)

theorem gamma_survival_of_rate_le {a₁ a₂ r₁ r₂ : ℝ}
    (ha₂ : 0 < a₂) (ha : a₂ ≤ a₁) (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (t : ℝ) (ht : 0 ≤ t) :
    gammaMeasure a₂ r₂ (Set.Ioi t) ≤ gammaMeasure a₁ r₁ (Set.Ioi t) := by
  have hr₂ := hr₁.trans_le hr
  have : IsProbabilityMeasure (gammaMeasure a₁ r₁) := isProbabilityMeasure_gammaMeasure (ha₂.trans_le ha) hr₁
  have : IsProbabilityMeasure (gammaMeasure a₂ r₂) := isProbabilityMeasure_gammaMeasure ha₂ hr₂
  have hcomp (a r : ℝ) [IsProbabilityMeasure (gammaMeasure a r)] :
      gammaMeasure a r (Set.Ioi t) = 1 - gammaMeasure a r (Set.Iic t) := by
    rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic]
  rcases ht.eq_or_lt with ht₀ | ht₀
  · subst t
    rw [hcomp, hcomp, gammaMeasure_below_zero, gammaMeasure_below_zero]
  · by_cases h : 1 ≤ gammaRatio a₁ a₂ r₁ r₂ t
    · refine gamma_pdf_le_on measurableSet_Ioi ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs' := ht₀.trans hs
      rw [gammaPDFReal_ratio (a₁ := a₁) (r₁ := r₁) ha₂ hr₂ hs']
      have hratio := h.trans (gammaRatio_mono ha₂ ha hr₁ hr ht₀ hs' hs.le)
      exact le_mul_of_one_le_left (gammaPDFReal_nonneg ha₂ hr₂ _) hratio
    · have hB : gammaMeasure a₁ r₁ (Set.Iic t) ≤ gammaMeasure a₂ r₂ (Set.Iic t) := by
        refine gamma_pdf_le_on measurableSet_Iic ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic,
          ae_restrict_of_ae (show ∀ᵐ s : ℝ ∂volume, s ≠ 0 by simp [ae_iff])] with s hs hzero
        rcases lt_or_gt_of_ne hzero with hn | hp
        · simp [gammaPDFReal, not_le.mpr hn]
        · rw [gammaPDFReal_ratio ha₂ hr₂ hp]
          have hratio := (gammaRatio_mono ha₂ ha hr₁ hr hp ht₀ hs).trans (le_of_not_ge h)
          exact mul_le_of_le_one_left (gammaPDFReal_nonneg ha₂ hr₂ _) hratio
      rw [hcomp, hcomp]
      exact tsub_le_tsub_left hB 1

private theorem gamma_survival_witness_of_rate_lt {a₁ a₂ r₁ r₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hr₂ : 0 < r₂) (hr : r₂ < r₁) :
    ∃ t ≥ 0, gammaMeasure a₁ r₁ (Set.Ioi t) < gammaMeasure a₂ r₂ (Set.Ioi t) := by
  have hr₁ := hr₂.trans hr
  have : IsProbabilityMeasure (gammaMeasure a₁ r₁) := isProbabilityMeasure_gammaMeasure ha₁ hr₁
  have : IsProbabilityMeasure (gammaMeasure a₂ r₂) := isProbabilityMeasure_gammaMeasure ha₂ hr₂
  have hlimit : Tendsto (gammaRatio a₁ a₂ r₁ r₂) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a₁ - a₂) (r₁ - r₂)
      (sub_pos.mpr hr)).const_mul (gammaNormalizer a₁ r₁ / gammaNormalizer a₂ r₂)
    change Tendsto (fun s : ℝ => (gammaNormalizer a₁ r₁ / gammaNormalizer a₂ r₂) *
      (s ^ (a₁ - a₂) * Real.exp ((r₂ - r₁) * s))) atTop (𝓝 0)
    simpa only [neg_sub, mul_zero] using h
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hlimit.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num))
  let t := max b 0
  have ht : 0 ≤ t := le_max_right _ _
  have hm (a r : ℝ) : Measurable (gammaPDF a r) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal a r)
  have hμ : gammaMeasure a₁ r₁ (Set.Ioi t) ≤
      ENNReal.ofReal (1 / 2) * gammaMeasure a₂ r₂ (Set.Ioi t) := by
    rw [gammaMeasure, gammaMeasure, withDensity_apply _ measurableSet_Ioi,
      withDensity_apply _ measurableSet_Ioi, ← lintegral_const_mul _ (hm _ _)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs₀ := ht.trans_lt hs
    have hbₛ : b ≤ s := (le_max_left _ _).trans hs.le
    change ENNReal.ofReal (gammaPDFReal a₁ r₁ s) ≤
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (gammaPDFReal a₂ r₂ s)
    rw [gammaPDFReal_ratio ha₂ hr₂ hs₀, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hb s hbₛ).le
      (gammaPDFReal_nonneg ha₂ hr₂ s))
  have hpos : 0 < gammaMeasure a₂ r₂ (Set.Ioi t) := by
    rw [gammaMeasure, withDensity_apply _ measurableSet_Ioi, setLIntegral_pos_iff (hm _ _)]
    refine (Measure.measure_Ioi_pos volume t).trans_le (measure_mono ?_)
    intro s hs
    exact ⟨(ENNReal.ofReal_pos.mpr (gammaPDFReal_pos ha₂ hr₂ (ht.trans_lt hs))).ne', hs⟩
  have htop : gammaMeasure a₂ r₂ (Set.Ioi t) ≠ ∞ := measure_ne_top _ _
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by norm_num
  have hstrict := ENNReal.mul_lt_mul_right hpos.ne' htop hhalf
  exact ⟨t, ht, hμ.trans_lt (by simpa only [mul_one, one_mul, mul_comm (gammaMeasure a₂ r₂ (Set.Ioi t))] using hstrict)⟩

/-- The exact first-order stochastic-dominance threshold in the Nakagami
part of Theorem 4. The receiver channels and their operational preorders
are separate from this distribution-level statement. -/
theorem nakagami_survival_iff {a₁ a₂ mean₁ mean₂ : ℝ}
    (ha₂ : 0 < a₂) (ha : a₂ < a₁) (hmean₁ : 0 < mean₁) (hmean₂ : 0 < mean₂) :
    (∀ t ≥ 0, gammaMeasure a₂ (a₂ / mean₂) (Set.Ioi t) ≤
      gammaMeasure a₁ (a₁ / mean₁) (Set.Ioi t)) ↔
      (a₁ / a₂) * mean₂ ≤ mean₁ := by
  have ha₁ := ha₂.trans ha
  have he : a₁ / mean₁ ≤ a₂ / mean₂ ↔ (a₁ / a₂) * mean₂ ≤ mean₁ := by
    rw [div_le_div_iff₀ hmean₁ hmean₂, div_mul_eq_mul_div, div_le_iff₀ ha₂,
      mul_comm mean₁]
  rw [← he]
  constructor
  · intro h
    by_contra! hlt
    rcases gamma_survival_witness_of_rate_lt ha₁ ha₂ (div_pos ha₂ hmean₂) hlt with ⟨t, ht, hw⟩
    exact (not_lt_of_ge (h t ht)) hw
  · exact gamma_survival_of_rate_le ha₂ ha.le (div_pos ha₁ hmean₁)

/-- The first moment of the shape-rate gamma law. For the Nakagami rate
`r = a / mean`, the result is the specified mean squared gain. -/
theorem gammaGainMean {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun s : ℝ => s) (gammaMeasure a r) ∧
      (∫ s, s ∂gammaMeasure a r) = a / r := by
  have hm (k : ℝ) : Measurable (gammaPDF k r) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal k r)
  have hnonneg : ∀ᵐ s ∂gammaMeasure a r, 0 ≤ s := by
    rw [ae_iff]
    exact measure_mono_null (fun s hs => (lt_of_not_ge hs).le) gammaMeasure_below_zero
  have hmoment : (∫⁻ s, ENNReal.ofReal s ∂gammaMeasure a r) = ENNReal.ofReal (a / r) := by
    rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ (hm a) (by fun_prop)]
    have hpoint : (fun s : ℝ => gammaPDF a r s * ENNReal.ofReal s) =ᵐ[volume]
        (fun s => ENNReal.ofReal (a / r) * gammaPDF (a + 1) r s) := by
      filter_upwards [(show ∀ᵐ s : ℝ ∂volume, s ≠ 0 by simp [ae_iff])] with s hs
      rcases lt_or_gt_of_ne hs with hs₀ | hs₀
      · simp [gammaPDF_of_neg hs₀]
      · rw [gammaPDF_of_nonneg hs₀.le, gammaPDF_of_nonneg hs₀.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.rpow_add_one hr.ne', Real.Gamma_add_one ha.ne',
          show a + 1 - 1 = a by ring]
        have hp : s ^ (a - 1) * s = s ^ a := by
          rw [← Real.rpow_add_one hs₀.ne', show a - 1 + 1 = a by ring]
        have hp' : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
        calc
          _ = r ^ a / Real.Gamma a * (s ^ (a - 1) * s) * Real.exp (-(r * s)) := by ring
          _ = _ := by rw [hp]; field_simp
    change (∫⁻ s, gammaPDF a r s * ENNReal.ofReal s ∂volume) = ENNReal.ofReal (a / r)
    rw [lintegral_congr_ae hpoint, lintegral_const_mul _ (hm (a + 1)),
      lintegral_gammaPDF_eq_one (by positivity) hr, mul_one]
  constructor
  · refine ⟨measurable_id.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).mpr ?_⟩
    rw [hmoment]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnonneg measurable_id.aestronglyMeasurable,
      hmoment, ENNReal.toReal_ofReal (by positivity)]

run_cmd do
  for result in #[``gamma_survival_of_rate_le, ``gammaNormalizer_pos, ``gammaPDFReal_ratio, ``gammaMeasure_below_zero, ``nakagami_survival_iff, ``gammaGainMean] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
