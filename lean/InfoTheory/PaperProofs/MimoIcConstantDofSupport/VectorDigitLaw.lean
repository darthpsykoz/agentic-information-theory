import InfoTheory.PaperProofs.MimoIcConstantDofSupport.InterferenceDimension
import Mathlib.Probability.Independence.InfinitePi

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory Filter
open scoped Topology Classical

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {n : ℕ}

/-- The law of the vector-valued iid digit series. -/
def vectorDigitLaw (p : Measure α) (ρ : ℝ) (digit : α → Fin n → ℝ) : Measure (Fin n → ℝ) :=
  (Measure.infinitePi (fun _ : ℕ => p)).map (digitSeries ρ digit)

/-- The digit series is measurable when the common contraction is in (0,1). -/
theorem vectorDigitSeries_measurable (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (digit : α → Fin n → ℝ) : Measurable (digitSeries ρ digit) := by
  apply measurable_pi_iff.mpr
  intro i
  refine measurable_of_tendsto_metrizable
    (f := fun k w => ∑ q ∈ Finset.range k, ρ^q * digit (w q) i) ?_ ?_
  · intro k
    exact Finset.measurable_sum _ (fun q _ => measurable_const.mul
      ((measurable_of_finite (fun a => digit a i)).comp (measurable_pi_apply q)))
  · apply tendsto_pi_nhds.mpr
    intro w
    exact (digit_series_summable hρ digit w i).1.hasSum.tendsto_sum_nat

/-- The iid digit series has a probability law. -/
theorem vectorDigitLaw_probability (p : Measure α) [IsProbabilityMeasure p]
    (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (digit : α → Fin n → ℝ) :
    IsProbabilityMeasure (vectorDigitLaw p ρ digit) :=
  (Measure.isProbabilityMeasure_map_iff (vectorDigitSeries_measurable ρ hρ digit).aemeasurable).mpr inferInstance

/-- The law of a contractive finite-alphabet digit series has compact support. -/
theorem vectorDigitLaw_compact (p : Measure α) [IsProbabilityMeasure p]
    (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (digit : α → Fin n → ℝ) :
    IsCompact (vectorDigitLaw p ρ digit).support := by
  let R := (1-ρ)⁻¹ * ‖digit‖
  apply (isCompact_closedBall (0 : Fin n → ℝ) R).of_isClosed_subset Measure.isClosed_support
  apply Measure.support_subset_of_isClosed Metric.isClosed_closedBall
  change ∀ᵐ x ∂(Measure.infinitePi (fun _ : ℕ => p)).map (digitSeries ρ digit), x ∈ Metric.closedBall 0 R
  apply (ae_map_iff (vectorDigitSeries_measurable ρ hρ digit).aemeasurable
    Metric.isClosed_closedBall.measurableSet).mpr
  apply Filter.Eventually.of_forall
  intro w
  rw [dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ R by dsimp [R]; exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hρ.2.le)) (norm_nonneg _))).mpr
  intro i
  exact (digit_series_summable hρ digit w i).2

/-- A finite-dimensional real-linear image preserves the common-ratio digit-series form. -/
theorem vectorDigitSeries_linear {m : ℕ} (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (digit : α → Fin n → ℝ) (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (w : ℕ → α) :
    L (digitSeries ρ digit w) = digitSeries ρ (fun a => L (digit a)) w := by
  have hs : HasSum (fun q : ℕ => ρ^q • digit (w q)) (digitSeries ρ digit w) := by
    apply Pi.hasSum.mpr
    intro i
    exact (digit_series_summable hρ digit w i).1.hasSum
  have ht := hs.mapL L.toContinuousLinearMap
  have hu : HasSum (fun q : ℕ => ρ^q • L (digit (w q)))
      (digitSeries ρ (fun a => L (digit a)) w) := by
    apply Pi.hasSum.mpr
    intro i
    exact (digit_series_summable hρ (fun a => L (digit a)) w i).1.hasSum
  have ht' : HasSum (fun q : ℕ => ρ^q • L (digit (w q))) (L (digitSeries ρ digit w)) := by
    simpa only [map_smul, LinearMap.coe_toContinuousLinearMap'] using ht
  exact ht'.unique hu

theorem vectorDigitLaw_map_linear {m : ℕ} (p : Measure α) [IsProbabilityMeasure p]
    (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (digit : α → Fin n → ℝ)
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    (vectorDigitLaw p ρ digit).map L = vectorDigitLaw p ρ (fun a => L (digit a)) := by
  unfold vectorDigitLaw
  rw [Measure.map_map L.continuous_of_finiteDimensional.measurable
    (vectorDigitSeries_measurable ρ hρ digit)]
  apply Measure.map_congr
  exact Filter.Eventually.of_forall (fun w => vectorDigitSeries_linear ρ hρ digit L w)

/-- CITED: Feng and Hu, *Dimension Theory of Iterated Function Systems*,
Communications on Pure and Applied Mathematics 62 (2009), Theorem 2.8,
Eq. (2.6), and Definition 2.9; author version arXiv:1002.2036v1.
This is the finite-alphabet vector homothety specialization; it asserts
exact dimensionality only, without prescribing its value. -/
def FengHuVector (α : Type) [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] : Prop :=
  ∀ (p : Measure α) [IsProbabilityMeasure p] (ρ : ℝ), ρ ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ (n : ℕ) (digit : α → Fin n → ℝ), ∃ β : ℝ,
      IsExactDimensional (vectorDigitLaw p ρ digit) β

open Lean in
run_cmd do
  for decl in #[``vectorDigitSeries_measurable, ``vectorDigitLaw_probability,
      ``vectorDigitLaw_compact, ``vectorDigitSeries_linear, ``vectorDigitLaw_map_linear] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
