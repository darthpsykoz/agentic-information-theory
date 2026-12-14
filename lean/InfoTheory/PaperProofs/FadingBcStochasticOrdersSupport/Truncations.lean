import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The stochastic-order identities for the truncated squared gains. -/

open Filter MeasureTheory
open scoped Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The layer-cake identity in the manuscript's increasing concave order
test. It uses strict survival probabilities even at atoms. -/
theorem integral_min_eq_integral_survival (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hS : ∀ᵐ s ∂μ, 0 ≤ s) {a : ℝ} (ha : 0 ≤ a) :
    (∫ s, min s a ∂μ) = ∫ t in (0 : ℝ)..a, μ.real (Set.Ioi t) := by
  have hnn : ∀ᵐ s ∂μ, 0 ≤ min s a := hS.mono fun _ hs => le_min hs ha
  have hint : Integrable (fun s : ℝ => min s a) μ := by
    apply Integrable.of_bound (by fun_prop) a
    filter_upwards [hnn] with s hs
    rw [Real.norm_of_nonneg hs]
    exact min_le_right _ _
  rw [hint.integral_eq_integral_meas_lt hnn, intervalIntegral.integral_of_le ha]
  have heq : (fun t : ℝ => μ.real {s : ℝ | t < min s a}) =ᵐ[volume.restrict (Set.Ioi 0)]
      (Set.Iio a).indicator (fun t => μ.real (Set.Ioi t)) := by
    apply Eventually.of_forall
    intro t
    change μ.real {s : ℝ | t < min s a} =
      (Set.Iio a).indicator (fun t => μ.real (Set.Ioi t)) t
    by_cases ht : t < a
    · have hset : {s : ℝ | t < min s a} = Set.Ioi t := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_Ioi, lt_min_iff, ht, and_true]
      rw [hset, Set.indicator_of_mem ht]
    · have hset : {s : ℝ | t < min s a} = ∅ := by
        ext s
        simp only [Set.mem_ofPred_eq, lt_min_iff, ht, and_false, Set.notMem_empty]
      rw [hset, Set.indicator_of_notMem ht]
      simp
  rw [integral_congr_ae heq, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  rw [show Set.Iio a ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 a by ext x; simp [and_comm]]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc

/-- Positive thresholds tending to infinity recover the mean of a
nonnegative integrable squared gain. -/
theorem integral_min_tendsto_mean (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hS : ∀ᵐ s ∂μ, 0 ≤ s) (hm : Integrable id μ) :
    Tendsto (fun a : ℝ => ∫ s, min s a ∂μ) atTop (𝓝 (∫ s, s ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence id
    (.of_forall fun a => (show Continuous (fun s : ℝ => min s a) from continuous_id.min continuous_const).aestronglyMeasurable)
    ((eventually_ge_atTop 0).mono fun a ha => ?_) hm ?_
  · filter_upwards [hS] with s hs
    rw [Real.norm_of_nonneg (le_min hs ha)]
    exact min_le_left _ _
  · apply Eventually.of_forall
    intro s
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop s).mono fun a ha => (min_eq_left ha).symm)

/-- The mean comparison obtained from the truncation tests in Theorems 2 and 4. -/
theorem mean_order_of_truncation_order (μ₁ μ₂ : Measure ℝ)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hS₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (hS₂ : ∀ᵐ s ∂μ₂, 0 ≤ s)
    (hm₁ : Integrable id μ₁) (hm₂ : Integrable id μ₂)
    (horder : ∀ a > 0, (∫ s, min s a ∂μ₂) ≤ ∫ s, min s a ∂μ₁) :
    (∫ s, s ∂μ₂) ≤ ∫ s, s ∂μ₁ :=
  le_of_tendsto_of_tendsto (integral_min_tendsto_mean μ₂ hS₂ hm₂)
    (integral_min_tendsto_mean μ₁ hS₁ hm₁) ((eventually_gt_atTop 0).mono horder)

end InfoTheory.PaperProofs.FadingBcStochasticOrders
