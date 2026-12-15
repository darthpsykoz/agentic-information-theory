import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The stochastic-order identities for the truncated squared gains. -/

open Filter MeasureTheory
open scoped ENNReal Topology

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

/-- The truncation tests in Theorem 3 transfer finite first moment from
the dominating nonnegative gain to the other one. -/
theorem integrable_and_mean_of_truncation_order (μ₁ μ₂ : Measure ℝ)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hS₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (hS₂ : ∀ᵐ s ∂μ₂, 0 ≤ s)
    (hm₁ : Integrable id μ₁)
    (horder : ∀ a > 0, (∫ s, min s a ∂μ₂) ≤ ∫ s, min s a ∂μ₁) :
    Integrable id μ₂ ∧ (∫ s, s ∂μ₂) ≤ ∫ s, s ∂μ₁ := by
  let f (n : ℕ) (s : ℝ) := ENNReal.ofReal (min s ((n : ℝ)+1))
  have hf (n : ℕ) : Measurable (f n) := by dsimp [f]; fun_prop
  have hmono : Monotone f := by
    intro n m hnm s
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _
      (add_le_add_left (Nat.cast_le.mpr hnm) _))
  have hpoint (s : ℝ) : (⨆ n, f n s) = ENNReal.ofReal s := by
    apply le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    have hs : s ≤ (⌈s⌉₊ : ℝ)+1 := (Nat.le_ceil s).trans (le_add_of_nonneg_right zero_le_one)
    exact le_iSup_of_le ⌈s⌉₊ (by simp [min_eq_left hs])
  have htrunc (μ : Measure ℝ) [IsFiniteMeasure μ] (hS : ∀ᵐ s ∂μ, 0 ≤ s) (a : ℝ)
      (ha : 0 ≤ a) : Integrable (fun s => min s a) μ := by
    apply Integrable.of_bound (by fun_prop) a
    filter_upwards [hS] with s hs
    rw [Real.norm_of_nonneg (le_min hs ha)]
    exact min_le_right _ _
  have hbound (n : ℕ) : (∫⁻ s, f n s ∂μ₂) ≤ ENNReal.ofReal (∫ s, s ∂μ₁) := by
    let a := (n : ℝ)+1
    have ha : 0 < a := by dsimp [a]; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (htrunc μ₂ hS₂ a ha.le)
      (hS₂.mono fun _ hs => le_min hs ha.le)]
    apply ENNReal.ofReal_le_ofReal
    exact (horder a ha).trans (integral_mono_ae (htrunc μ₁ hS₁ a ha.le) hm₁
      (Eventually.of_forall fun _ => min_le_left _ _))
  have hm₂ : Integrable id μ₂ := by
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    calc
      (∫⁻ s, ENNReal.ofReal ‖id s‖ ∂μ₂) = ∫⁻ s, ENNReal.ofReal s ∂μ₂ :=
        lintegral_congr_ae (hS₂.mono fun s hs => by simp [Real.norm_of_nonneg hs])
      _ = ⨆ n, ∫⁻ s, f n s ∂μ₂ := by
        rw [← lintegral_iSup hf hmono]
        exact lintegral_congr (fun s => (hpoint s).symm)
      _ ≤ ENNReal.ofReal (∫ s, s ∂μ₁) := iSup_le hbound
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact ⟨hm₂, mean_order_of_truncation_order μ₁ μ₂ hS₁ hS₂ hm₁ hm₂ horder⟩

end InfoTheory.PaperProofs.FadingBcStochasticOrders
