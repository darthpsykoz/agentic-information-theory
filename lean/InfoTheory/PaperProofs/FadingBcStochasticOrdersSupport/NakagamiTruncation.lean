import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.Nakagami
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.DensityCrossing
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.Truncations
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The Nakagami truncated-mean tests of Theorem 4, including strict
failure of the reverse order at every pair of positive rates. -/
noncomputable section
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

variable {a₁ a₂ r₁ r₂ : ℝ}

theorem gamma_density_measurable (a r : ℝ) : Measurable (gammaPDF a r) :=
  ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal a r)

theorem gamma_density_finite (a r : ℝ) : ∀ᵐ x : ℝ ∂volume, gammaPDF a r x < ∞ :=
  Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

theorem gamma_density_real {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    (gammaPDF a r x).toReal = gammaPDFReal a r x :=
  ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _)

theorem gamma_ratio_convex (ha₂ : 0 < a₂) (ha : a₂ < a₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Convex ℝ {x ∈ Ioi (0:ℝ) | 1 < gammaRatio a₁ a₂ r₁ r₂ x} := by
  let A := gammaNormalizer a₁ r₁ / gammaNormalizer a₂ r₂
  have hA : 0 < A := div_pos (gammaNormalizer_pos (ha₂.trans ha) hr₁)
    (gammaNormalizer_pos ha₂ hr₂)
  let f := fun x => Real.log A + ((a₁-a₂) * Real.log x + (r₂-r₁)*x)
  have hc : ConcaveOn ℝ (Ioi (0:ℝ)) f := by
    refine ⟨convex_Ioi _,?_⟩
    intro x hx y hy u v hu hv huv
    have hl := strictConcaveOn_log_Ioi.concaveOn.2 hx hy hu hv huv
    simp only [f,smul_eq_mul] at hl ⊢
    linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ha.le),
      congrArg (fun z => z * Real.log A) huv]
  have he : {x ∈ Ioi (0:ℝ) | 1 < gammaRatio a₁ a₂ r₁ r₂ x} =
      {x ∈ Ioi (0:ℝ) | 0 < f x} := by
    ext x
    refine and_congr_right fun hx => ?_
    have hpos : 0 < x := hx
    have hp := Real.rpow_pos_of_pos hpos (a₁-a₂)
    have he : 0 < gammaRatio a₁ a₂ r₁ r₂ x :=
      mul_pos hA (mul_pos hp (Real.exp_pos _))
    rw [← Real.log_pos_iff he.le]
    change 0 < Real.log (A * (x^(a₁-a₂) * Real.exp ((r₂-r₁)*x))) ↔ _
    rw [Real.log_mul hA.ne' (by positivity),Real.log_mul hp.ne' (by positivity),
      Real.log_rpow hpos,Real.log_exp]
  rw [he]
  exact hc.convex_gt 0

theorem gamma_truncation_of_mean_le (ha₂ : 0 < a₂) (ha : a₂ < a₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hm : a₂/r₂ ≤ a₁/r₁) (t : ℝ) :
    (∫ x, min x t ∂gammaMeasure a₂ r₂) ≤ ∫ x, min x t ∂gammaMeasure a₁ r₁ := by
  have ha₁ := ha₂.trans ha
  have : IsProbabilityMeasure (volume.withDensity (gammaPDF a₁ r₁)) :=
    isProbabilityMeasure_gammaMeasure ha₁ hr₁
  have : IsProbabilityMeasure (volume.withDensity (gammaPDF a₂ r₂)) :=
    isProbabilityMeasure_gammaMeasure ha₂ hr₂
  obtain ⟨hi,he⟩ := gammaGainMean ha₁ hr₁
  obtain ⟨hj,hf⟩ := gammaGainMean ha₂ hr₂
  apply density_crossing_order (gamma_density_measurable a₁ r₁) (gamma_density_measurable a₂ r₂)
    (gamma_density_finite _ _) (gamma_density_finite _ _) hi hj
    (hf.le.trans (hm.trans he.ge)) (gamma_ratio_convex ha₂ ha hr₁ hr₂)
    ⟨0,fun _ hx => hx.1.le⟩
  filter_upwards [volume.ae_ne (0:ℝ)] with x hx
  rcases lt_or_gt_of_ne hx with hx|hx
  · simp [gammaPDF_of_neg hx,hx.not_gt]
  · rw [gamma_density_real ha₁ hr₁,gamma_density_real ha₂ hr₂,gammaPDFReal_ratio (a₁ := a₁) (r₁ := r₁) ha₂ hr₂ hx]
    simp only [mem_Ioi,hx,true_and]
    exact (lt_mul_iff_one_lt_left (gammaPDFReal_pos ha₂ hr₂ hx)).symm


theorem gamma_reverse_witness (ha₂ : 0 < a₂) (ha : a₂ < a₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ t > 0, (∫ x, min x t ∂gammaMeasure a₂ r₂) < ∫ x, min x t ∂gammaMeasure a₁ r₁ := by
  have ha₁ := ha₂.trans ha
  have : IsProbabilityMeasure (volume.withDensity (gammaPDF a₁ r₁)) :=
    isProbabilityMeasure_gammaMeasure ha₁ hr₁
  have : IsProbabilityMeasure (volume.withDensity (gammaPDF a₂ r₂)) :=
    isProbabilityMeasure_gammaMeasure ha₂ hr₂
  have hcont : ContinuousAt (gammaRatio a₁ a₂ r₁ r₂) 0 :=
    continuousAt_const.mul ((Real.continuousAt_rpow_const _ _
      (.inr (sub_nonneg.mpr ha.le))).mul ((continuousAt_const.mul continuousAt_id).rexp))
  have hz : gammaRatio a₁ a₂ r₁ r₂ 0 < 1 := by
    simp [gammaRatio,Real.zero_rpow (sub_pos.mpr ha).ne']
  have hsmall : ∀ᶠ x in 𝓝 (0:ℝ), gammaRatio a₁ a₂ r₁ r₂ x < 1 := hcont (gt_mem_nhds hz)
  obtain ⟨l,t,ht,hs⟩ := hsmall.exists_Ioo_subset
  refine ⟨t,ht.2,density_deficit_at_zero (gamma_density_measurable _ _) (gamma_density_measurable _ _)
    (gamma_density_finite _ _) (gamma_density_finite _ _) (gammaGainMean ha₁ hr₁).1
    (gammaGainMean ha₂ hr₂).1 (fun _ hx => by rw [gammaPDF_of_neg hx,gammaPDF_of_neg hx]) ht.2 ?_⟩
  intro x hx
  rw [gamma_density_real ha₁ hr₁,gamma_density_real ha₂ hr₂,
    gammaPDFReal_ratio (a₁ := a₁) (r₁ := r₁) ha₂ hr₂ hx.1]
  exact (mul_lt_iff_lt_one_left (gammaPDFReal_pos ha₂ hr₂ hx.1)).mpr
    (hs ⟨ht.1.trans hx.1,hx.2⟩)

theorem gamma_nonnegative (a r : ℝ) : ∀ᵐ x ∂gammaMeasure a r, 0 ≤ x := by
  rw [ae_iff]
  exact measure_mono_null (fun x hx => (lt_of_not_ge hx).le) gammaMeasure_below_zero

theorem nakagami_mean {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    Integrable id (gammaMeasure a (a/m)) ∧ (∫ x, x ∂gammaMeasure a (a/m)) = m := by
  obtain ⟨hi,he⟩ := gammaGainMean ha (div_pos ha hm)
  exact ⟨hi,he.trans (by field_simp)⟩

theorem nakagami_truncation_iff {m₁ m₂ : ℝ} (ha₂ : 0 < a₂) (ha : a₂ < a₁)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (∀ t > 0, (∫ x, min x t ∂gammaMeasure a₂ (a₂/m₂)) ≤
      ∫ x, min x t ∂gammaMeasure a₁ (a₁/m₁)) ↔ m₂ ≤ m₁ := by
  have ha₁ := ha₂.trans ha
  have : IsProbabilityMeasure (gammaMeasure a₁ (a₁/m₁)) :=
    isProbabilityMeasure_gammaMeasure ha₁ (div_pos ha₁ hm₁)
  have : IsProbabilityMeasure (gammaMeasure a₂ (a₂/m₂)) :=
    isProbabilityMeasure_gammaMeasure ha₂ (div_pos ha₂ hm₂)
  obtain ⟨hi,he⟩ := nakagami_mean ha₁ hm₁
  obtain ⟨hj,hf⟩ := nakagami_mean ha₂ hm₂
  constructor
  · intro h
    exact hf.ge.trans ((mean_order_of_truncation_order _ _ (gamma_nonnegative _ _)
      (gamma_nonnegative _ _) hi hj h).trans he.le)
  · intro h t _
    exact gamma_truncation_of_mean_le ha₂ ha (div_pos ha₁ hm₁) (div_pos ha₂ hm₂)
      (by field_simp; exact h) t


run_cmd do
  for result in #[``gamma_density_measurable, ``gamma_density_finite, ``gamma_density_real, ``gamma_ratio_convex, ``gamma_truncation_of_mean_le, ``gamma_reverse_witness, ``gamma_nonnegative, ``nakagami_mean, ``nakagami_truncation_iff] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
