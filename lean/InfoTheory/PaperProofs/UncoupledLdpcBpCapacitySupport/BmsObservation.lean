import InfoTheory.Solutions.RelayChannelSupport.ChongMotaniInequalities
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Binary-input observations on measurable output spaces and their posterior quantities. -/

open MeasureTheory ENNReal Set Filter

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity

/-- A binary-input channel specified by the actual two conditional output laws.
The first and second laws correspond to input signs $+1$ and $-1$. -/
structure BinaryObservation (Y : Type*) [MeasurableSpace Y] where
  plus : Measure Y
  minus : Measure Y
  plus_probability : IsProbabilityMeasure plus
  minus_probability : IsProbabilityMeasure minus

attribute [instance] BinaryObservation.plus_probability BinaryObservation.minus_probability

namespace BinaryObservation

variable {Y : Type*} [MeasurableSpace Y]

/-- Output symmetry by a measurable involution, as in the definition of a BMS channel. -/
def IsOutputSymmetric (a : BinaryObservation Y) : Prop :=
  ∃ f : Y ≃ᵐ Y, Function.Involutive f ∧ a.minus.map f = a.plus

/-- The output law under a fair input bit. -/
noncomputable def outputLaw (a : BinaryObservation Y) : Measure Y :=
  (2 : ℝ≥0∞)⁻¹ • (a.plus + a.minus)

instance (a : BinaryObservation Y) : IsProbabilityMeasure a.outputLaw where
  measure_univ := by
    rw [outputLaw, smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul,
      one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

theorem twice_outputLaw (a : BinaryObservation Y) :
    (2 : ℝ≥0∞) • a.outputLaw = a.plus + a.minus := by
  rw [outputLaw, smul_smul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_smul]

theorem plus_absolutelyContinuous (a : BinaryObservation Y) : a.plus ≪ a.outputLaw := by
  refine (Measure.AbsolutelyContinuous.mk fun s _ hz => ?_)
  have h : (a.plus + a.minus) s = 0 := by
    rw [← a.twice_outputLaw, smul_apply, hz, smul_zero]
  rw [add_apply] at h
  exact le_antisymm ((le_add_right le_rfl).trans_eq h) zero_le

theorem minus_absolutelyContinuous (a : BinaryObservation Y) : a.minus ≪ a.outputLaw := by
  refine (Measure.AbsolutelyContinuous.mk fun s _ hz => ?_)
  have h : (a.plus + a.minus) s = 0 := by
    rw [← a.twice_outputLaw, smul_apply, hz, smul_zero]
  rw [add_apply] at h
  exact le_antisymm ((le_add_left le_rfl).trans_eq h) zero_le

/-- Conditional-output densities relative to the fair-input output law. -/
noncomputable def plusDensity (a : BinaryObservation Y) : Y → ℝ≥0∞ :=
  a.plus.rnDeriv a.outputLaw

noncomputable def minusDensity (a : BinaryObservation Y) : Y → ℝ≥0∞ :=
  a.minus.rnDeriv a.outputLaw

@[fun_prop] theorem measurable_plusDensity (a : BinaryObservation Y) : Measurable a.plusDensity :=
  Measure.measurable_rnDeriv _ _

@[fun_prop] theorem measurable_minusDensity (a : BinaryObservation Y) : Measurable a.minusDensity :=
  Measure.measurable_rnDeriv _ _

theorem withDensity_plusDensity (a : BinaryObservation Y) :
    a.outputLaw.withDensity a.plusDensity = a.plus :=
  Measure.withDensity_rnDeriv_eq _ _ a.plus_absolutelyContinuous

theorem withDensity_minusDensity (a : BinaryObservation Y) :
    a.outputLaw.withDensity a.minusDensity = a.minus :=
  Measure.withDensity_rnDeriv_eq _ _ a.minus_absolutelyContinuous

theorem plusDensity_ne_top (a : BinaryObservation Y) :
    ∀ᵐ y ∂a.outputLaw, a.plusDensity y ≠ ∞ :=
  Measure.rnDeriv_ne_top _ _

theorem minusDensity_ne_top (a : BinaryObservation Y) :
    ∀ᵐ y ∂a.outputLaw, a.minusDensity y ≠ ∞ :=
  Measure.rnDeriv_ne_top _ _

/-- The two likelihoods add to two almost surely under the fair input. -/
theorem density_add (a : BinaryObservation Y) :
    ∀ᵐ y ∂a.outputLaw, a.plusDensity y + a.minusDensity y = 2 := by
  have h : a.outputLaw.withDensity (fun y => a.plusDensity y + a.minusDensity y) =
      a.outputLaw.withDensity (fun _ => 2) := by
    change a.outputLaw.withDensity (a.plusDensity + a.minusDensity) = _
    rw [withDensity_add_left a.measurable_plusDensity, a.withDensity_plusDensity,
      a.withDensity_minusDensity, withDensity_const, a.twice_outputLaw]
  exact (withDensity_eq_iff_of_sigmaFinite
    (a.measurable_plusDensity.add a.measurable_minusDensity).aemeasurable
    measurable_const.aemeasurable).mp h

/-- The signed posterior mean of the fair input sign. -/
noncomputable def posteriorMean (a : BinaryObservation Y) (y : Y) : ℝ :=
  ((a.plusDensity y).toReal - (a.minusDensity y).toReal) / 2

/-- The magnitude of the signed posterior mean. -/
noncomputable def reliability (a : BinaryObservation Y) (y : Y) : ℝ :=
  |a.posteriorMean y|

theorem measurable_posteriorMean (a : BinaryObservation Y) : Measurable a.posteriorMean :=
  (a.measurable_plusDensity.ennreal_toReal.sub a.measurable_minusDensity.ennreal_toReal).div_const _

theorem measurable_reliability (a : BinaryObservation Y) : Measurable a.reliability := by
  change Measurable (fun y : Y => |a.posteriorMean y|)
  simpa only [Real.norm_eq_abs] using a.measurable_posteriorMean.norm

theorem density_toReal (a : BinaryObservation Y) : ∀ᵐ y ∂a.outputLaw,
    (a.plusDensity y).toReal = 1 + a.posteriorMean y ∧
      (a.minusDensity y).toReal = 1 - a.posteriorMean y := by
  filter_upwards [a.density_add, a.plusDensity_ne_top, a.minusDensity_ne_top] with y hz hp hm
  have h := congrArg ENNReal.toReal hz
  rw [ENNReal.toReal_add hp hm, ENNReal.toReal_ofNat] at h
  unfold posteriorMean
  constructor <;> linarith only [h]

theorem posteriorMean_unit (a : BinaryObservation Y) :
    ∀ᵐ y ∂a.outputLaw, a.posteriorMean y ∈ Icc (-1 : ℝ) 1 := by
  filter_upwards [a.density_toReal] with y ⟨h₁, h₂⟩
  exact ⟨by linarith only [h₁, ENNReal.toReal_nonneg (a := a.plusDensity y)],
    by linarith only [h₂, ENNReal.toReal_nonneg (a := a.minusDensity y)]⟩

theorem reliability_unit (a : BinaryObservation Y) :
    ∀ᵐ y ∂a.outputLaw, a.reliability y ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [a.posteriorMean_unit] with y hy
  exact ⟨abs_nonneg _, abs_le.mpr hy⟩

/-- The signed posterior mean integrates on each output event to the
corresponding signed mass under the joint fair-input experiment. -/
theorem setIntegral_posteriorMean (a : BinaryObservation Y) {s : Set Y} (_hs : MeasurableSet s) :
    (∫ y in s, a.posteriorMean y ∂a.outputLaw) = (a.plus s).toReal / 2 - (a.minus s).toReal / 2 := by
  unfold posteriorMean plusDensity minusDensity
  rw [integral_div, integral_sub, Measure.setIntegral_toReal_rnDeriv a.plus_absolutelyContinuous s,
    Measure.setIntegral_toReal_rnDeriv a.minus_absolutelyContinuous s]
  · simp only [Measure.real]
    ring
  · exact Measure.integrable_toReal_rnDeriv.integrableOn
  · exact Measure.integrable_toReal_rnDeriv.integrableOn

/-- Conditional entropy in bits on the fair-input output law. -/
noncomputable def entropy (a : BinaryObservation Y) : ℝ :=
  ∫ y, InfoTheory.binaryEntropy ((1 - a.reliability y) / 2) ∂a.outputLaw

/-- The Bhattacharyya parameter as a posterior-reliability integral. -/
noncomputable def bhattacharyya (a : BinaryObservation Y) : ℝ :=
  ∫ y, Real.sqrt (1 - a.reliability y ^ 2) ∂a.outputLaw

/-- The $k$th even posterior moment, including the zeroth moment. -/
noncomputable def moment (a : BinaryObservation Y) (k : ℕ) : ℝ :=
  ∫ y, a.reliability y ^ (2 * k) ∂a.outputLaw

theorem integrable_reliability_pow (a : BinaryObservation Y) (k : ℕ) :
    Integrable (fun y => a.reliability y ^ k) a.outputLaw := by
  refine Integrable.of_bound (a.measurable_reliability.pow_const k).aestronglyMeasurable 1 ?_
  filter_upwards [a.reliability_unit] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hy.1 _)]
  exact pow_le_one₀ hy.1 hy.2

/-- The bit-entropy function is measurable. -/
theorem measurable_binaryEntropy : Measurable InfoTheory.binaryEntropy := by
  have hn : Measurable InfoTheory.negPLogP := by
    unfold InfoTheory.negPLogP InfoTheory.log2
    exact Measurable.ite measurableSet_Iic measurable_const (by fun_prop)
  exact hn.add (hn.comp (measurable_const.sub measurable_id))

theorem integrable_entropyKernel (a : BinaryObservation Y) :
    Integrable (fun y => InfoTheory.binaryEntropy ((1 - a.reliability y) / 2)) a.outputLaw := by
  refine Integrable.of_bound (measurable_binaryEntropy.comp
    ((measurable_const.sub a.measurable_reliability).div_const 2)).aestronglyMeasurable 1 ?_
  filter_upwards [a.reliability_unit] with y hy
  have hp₀ : 0 ≤ (1 - a.reliability y) / 2 := by linarith only [hy.2]
  have hp₁ : (1 - a.reliability y) / 2 ≤ 1 := by linarith only [hy.1]
  rw [Real.norm_eq_abs, abs_of_nonneg (InfoTheory.Known.binaryEntropy_nonneg hp₀ hp₁)]
  exact InfoTheory.Known.binaryEntropy_le_one hp₀ hp₁

theorem integrable_bhattacharyyaKernel (a : BinaryObservation Y) :
    Integrable (fun y => Real.sqrt (1 - a.reliability y ^ 2)) a.outputLaw := by
  refine Integrable.of_bound (Real.continuous_sqrt.measurable.comp
    (measurable_const.sub (a.measurable_reliability.pow_const 2))).aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans_eq Real.sqrt_one

theorem moment_nonneg (a : BinaryObservation Y) (k : ℕ) : 0 ≤ a.moment k := by
  exact integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _

theorem moment_le_one (a : BinaryObservation Y) (k : ℕ) : a.moment k ≤ 1 := by
  calc
    _ ≤ ∫ _ : Y, (1 : ℝ) ∂a.outputLaw := by
      apply integral_mono_ae (a.integrable_reliability_pow _) (integrable_const _)
      filter_upwards [a.reliability_unit] with y hy
      exact pow_le_one₀ hy.1 hy.2
    _ = _ := by simp

theorem entropy_nonneg (a : BinaryObservation Y) : 0 ≤ a.entropy := by
  apply integral_nonneg_of_ae
  filter_upwards [a.reliability_unit] with y hy
  exact InfoTheory.Known.binaryEntropy_nonneg (by linarith only [hy.2]) (by linarith only [hy.1])

/-- The first inequality of the manuscript's Bhattacharyya chain. -/
theorem entropy_le_bhattacharyya (a : BinaryObservation Y) : a.entropy ≤ a.bhattacharyya := by
  apply integral_mono_ae a.integrable_entropyKernel a.integrable_bhattacharyyaKernel
  filter_upwards [a.reliability_unit] with y hy
  let d := a.reliability y
  let p := (1 - d) / 2
  have hp₀ : 0 ≤ p := by dsimp [p, d]; linarith only [hy.2]
  have hp₁ : p ≤ 1 := by dsimp [p, d]; linarith only [hy.1]
  have h := InfoTheory.Solutions.RelayChannelSupport.ChongMotani.binaryEntropy_le_two_sqrt hp₀ hp₁
  calc
    InfoTheory.binaryEntropy p ≤ 2 * Real.sqrt (p * (1 - p)) := h
    _ = Real.sqrt (1 - d^2) := by
      rw [show 1 - d^2 = 4 * (p * (1 - p)) by dsimp [p]; ring, Real.sqrt_mul (show 0 ≤ (4 : ℝ) by norm_num)]
      rw [show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- The second inequality of the manuscript's Bhattacharyya chain,
by Jensen's inequality under the actual fair-input law. -/
theorem bhattacharyya_le_sqrt_one_sub_moment (a : BinaryObservation Y) :
    a.bhattacharyya ≤ Real.sqrt (1 - a.moment 1) := by
  have hs : ConcaveOn ℝ (Ici 0) Real.sqrt := by
    rw [show Real.sqrt = (fun x => x ^ (1 / 2 : ℝ)) from funext Real.sqrt_eq_rpow]
    exact Real.concaveOn_rpow (by norm_num) (by norm_num)
  have hpos : ∀ᵐ y ∂a.outputLaw, (1 - a.reliability y ^ 2) ∈ Ici (0 : ℝ) := by
    filter_upwards [a.reliability_unit] with y hy
    exact sub_nonneg.mpr (pow_le_one₀ hy.1 hy.2)
  have hp := a.integrable_reliability_pow 2
  have h := hs.le_map_integral Real.continuous_sqrt.continuousOn isClosed_Ici hpos
    ((integrable_const (1 : ℝ)).sub hp) a.integrable_bhattacharyyaKernel
  rw [integral_sub (integrable_const _) hp, integral_const, probReal_univ, one_smul] at h
  exact h

/-- Jensen's inequality for the $k$th moment of the squared posterior magnitude. -/
theorem moment_one_pow_le (a : BinaryObservation Y) (k : ℕ) :
    a.moment 1 ^ k ≤ a.moment k := by
  have hpos : ∀ᵐ y ∂a.outputLaw, a.reliability y^2 ∈ Ici (0 : ℝ) :=
    Eventually.of_forall fun y => show 0 ≤ a.reliability y ^ 2 from sq_nonneg _
  have hp := a.integrable_reliability_pow 2
  have hg : Integrable (fun y => (a.reliability y ^ 2) ^ k) a.outputLaw := by
    simpa only [← pow_mul] using a.integrable_reliability_pow (2 * k)
  simpa [moment, ← pow_mul] using (convexOn_pow k).map_integral_le
    (continuous_pow k).continuousOn isClosed_Ici hpos hp hg

theorem moment_le_moment_one (a : BinaryObservation Y) {k : ℕ} (hk : 1 ≤ k) :
    a.moment k ≤ a.moment 1 := by
  apply integral_mono_ae (a.integrable_reliability_pow _) (a.integrable_reliability_pow _)
  filter_upwards [a.reliability_unit] with y hy
  exact pow_le_pow_of_le_one hy.1 hy.2 (show 2 * 1 ≤ 2 * k by omega)

end BinaryObservation

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity
