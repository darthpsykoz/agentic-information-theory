import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.BmsThreshold
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Named families that realize all conditional entropy levels in the BMS
BP threshold corollary. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

private theorem erasureLaw_probability (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (x : Fin 3) :
    IsProbabilityMeasure
      (ENNReal.ofReal (1-p) • Measure.dirac x + ENNReal.ofReal p • Measure.dirac 2) :=
  ⟨by
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem,
      mem_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1, sub_add_cancel, ENNReal.ofReal_one]⟩

/-- The binary erasure channel, with signs encoded by 0 and 1 and erasure by 2. -/
noncomputable def binaryErasure (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : BinaryObservation (Fin 3) where
  plus := ENNReal.ofReal (1-p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 2
  minus := ENNReal.ofReal (1-p) • Measure.dirac 1 + ENNReal.ofReal p • Measure.dirac 2
  plus_probability := erasureLaw_probability p hp 0
  minus_probability := erasureLaw_probability p hp 1

theorem binaryErasure_outputSymmetric (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    (binaryErasure p hp).IsOutputSymmetric := by
  let e : Fin 3 ≃ᵐ Fin 3 :=
    ⟨Equiv.swap 0 1, measurable_of_countable _, measurable_of_countable _⟩
  have hf : Function.Involutive e := by
    intro x
    change Equiv.swap 0 1 (Equiv.swap 0 1 x) = x
    fin_cases x <;> decide
  refine ⟨e, hf, ?_⟩
  change (ENNReal.ofReal (1-p) • Measure.dirac (1 : Fin 3) + ENNReal.ofReal p • Measure.dirac 2).map e =
    ENNReal.ofReal (1-p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 2
  rw [Measure.map_add _ _ e.measurable, Measure.map_smul _ e.measurable.aemeasurable,
    Measure.map_smul _ e.measurable.aemeasurable, Measure.map_dirac' e.measurable,
    Measure.map_dirac' e.measurable]
  have h1 : e 1 = 0 := by decide
  have h2 : e 2 = 2 := by decide
  rw [h1, h2]

private noncomputable def erasureOutput (p : ℝ) : Measure (Fin 3) :=
  ((2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1-p)) • Measure.dirac 0 +
    ((2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1-p)) • Measure.dirac 1 +
    ENNReal.ofReal p • Measure.dirac 2

private theorem outputLaw_binaryErasure (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    (binaryErasure p hp).outputLaw = erasureOutput p := by
  let q := ENNReal.ofReal (1-p)
  let s := ENNReal.ofReal p
  let D (i : Fin 3) := Measure.dirac i
  let c : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  change c • ((q • D 0 + s • D 2) + (q • D 1 + s • D 2)) =
    (c*q) • D 0 + (c*q) • D 1 + s • D 2
  have h : c*(s+s) = s := by
    rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (a := 2) (by norm_num) (by norm_num), one_mul]
  calc
    _ = c • ((q • D 0 + q • D 1) + (s+s) • D 2) := by rw [add_smul]; congr 1; abel
    _ = _ := by rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, h]

private def erasurePlusDensity (y : Fin 3) : ℝ≥0∞ :=
  if y = 0 then 2 else if y = 1 then 0 else 1

private theorem bec_withDensity_dirac (x : Fin 3) (f : Fin 3 → ℝ≥0∞) :
    (Measure.dirac x).withDensity f = f x • Measure.dirac x := by
  classical
  ext s hs
  rw [withDensity_apply _ hs, restrict_dirac]
  by_cases hx : x ∈ s
  · rw [ite_eq_left hx, lintegral_dirac, Measure.smul_apply,
      smul_eq_mul, Measure.dirac_apply_of_mem hx, mul_one]
  · rw [ite_eq_right hx, lintegral_zero_measure, Measure.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ hs, indicator_of_notMem hx, mul_zero]

private theorem erasureOutput_withDensity (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    (erasureOutput p).withDensity erasurePlusDensity = (binaryErasure p hp).plus := by
  unfold erasureOutput
  simp only [withDensity_add_measure, withDensity_smul_measure, bec_withDensity_dirac,
    smul_smul, erasurePlusDensity, if_pos rfl]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [h10, h20, h21, ite_false, ite_true, mul_zero, mul_one, zero_smul, add_zero]
  rw [mul_assoc _ _ 2, mul_comm (ENNReal.ofReal (1-p)) 2, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  rfl

/-- The conditional entropy of the actual BEC equals the erasure probability,
including the endpoints. -/
theorem entropy_binaryErasure (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    (binaryErasure p hp).entropy = p := by
  let a := binaryErasure p hp
  have hh : a.outputLaw = erasureOutput p := outputLaw_binaryErasure p hp
  have hμ : IsProbabilityMeasure (erasureOutput p) := by rw [← hh]; infer_instance
  have h := Measure.rnDeriv_withDensity (erasureOutput p) (measurable_of_countable erasurePlusDensity)
  rw [erasureOutput_withDensity p hp] at h
  have hf (y : Fin 3) :
      InfoTheory.binaryEntropy ((erasurePlusDensity y).toReal/2) =
        ({2} : Set (Fin 3)).indicator (fun _ => (1 : ℝ)) y := by
    have hzero : InfoTheory.binaryEntropy 0 = 0 := by
      norm_num [InfoTheory.binaryEntropy, InfoTheory.negPLogP, InfoTheory.log2]
    have hone : InfoTheory.binaryEntropy 1 = 0 := by
      norm_num [InfoTheory.binaryEntropy, InfoTheory.negPLogP, InfoTheory.log2]
    fin_cases y <;> norm_num [erasurePlusDensity, InfoTheory.Known.binaryEntropy_half, hzero, hone]
  change a.entropy = _
  rw [entropy_eq_binary_posterior, plusDensity, hh]
  change (∫ y, InfoTheory.binaryEntropy ((a.plus.rnDeriv (erasureOutput p) y).toReal/2)
      ∂erasureOutput p) = p
  rw [integral_congr_ae (h.mono fun y hy => by rw [hy, hf])]
  change (∫ y, ({2} : Set (Fin 3)).indicator (1 : Fin 3 → ℝ) y ∂erasureOutput p) = p
  rw [integral_indicator_one (measurableSet_singleton (2 : Fin 3))]
  simp [measureReal_def, erasureOutput, Measure.dirac_apply' _ (measurableSet_singleton _),
    ENNReal.toReal_ofReal hp.1]

theorem binaryErasure_spans (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1),
      (binaryErasure p hp).IsOutputSymmetric ∧ (binaryErasure p hp).entropy = s :=
  ⟨s, ⟨hs.1.le, hs.2.le⟩, binaryErasure_outputSymmetric s _, entropy_binaryErasure s _⟩

/-- The binary-input AWGN channel with amplitudes `±t` and unit noise variance. -/
noncomputable def binaryGaussian (t : ℝ) : BinaryObservation ℝ where
  plus := gaussianReal t 1
  minus := gaussianReal (-t) 1
  plus_probability := inferInstance
  minus_probability := inferInstance

theorem binaryGaussian_outputSymmetric (t : ℝ) : (binaryGaussian t).IsOutputSymmetric := by
  have hi : Function.Involutive (fun y : ℝ => -y) := neg_neg
  let e : ℝ ≃ᵐ ℝ := ⟨hi.toPerm _, measurable_neg, measurable_neg⟩
  refine ⟨e, hi, ?_⟩
  change (gaussianReal (-t) 1).map (fun y => -y) = gaussianReal t 1
  rw [gaussianReal_map_neg, neg_neg]

private noncomputable def gaussianPosterior (t y : ℝ) : ℝ :=
  (1 + Real.exp (-(2*t*y)))⁻¹

private theorem gaussianPosterior_unit (t y : ℝ) : gaussianPosterior t y ∈ Icc (0 : ℝ) 1 := by
  unfold gaussianPosterior
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-(2*t*y))])⟩

private theorem gaussianPosterior_continuous (t : ℝ) : Continuous (gaussianPosterior t) := by
  unfold gaussianPosterior
  exact (by fun_prop : Continuous fun y : ℝ => 1 + Real.exp (-(2*t*y))).inv₀ (fun _ => by positivity)

private theorem gaussianPosterior_continuous_param (z : ℝ) :
    Continuous (fun t => gaussianPosterior t (t+z)) := by
  unfold gaussianPosterior
  exact (by fun_prop : Continuous fun t : ℝ => 1 + Real.exp (-(2*t*(t+z)))).inv₀
    (fun _ => by positivity)

private theorem gaussianPosterior_neg (t y : ℝ) :
    gaussianPosterior t (-y) = 1 - gaussianPosterior t y := by
  let E := Real.exp (-(2*t*y))
  have hE : 0 < E := Real.exp_pos _
  have hE' : Real.exp (-(2*t*(-y))) = E⁻¹ := by
    rw [show -(2*t*(-y)) = -(-(2*t*y)) by ring, Real.exp_neg]
  rw [gaussianPosterior, gaussianPosterior, hE']
  change (1+E⁻¹)⁻¹ = 1-(1+E)⁻¹
  field_simp
  ring

private theorem gaussianPDFReal_negMean (t y : ℝ) :
    gaussianPDFReal (-t) 1 y = gaussianPDFReal t 1 y * Real.exp (-(2*t*y)) := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  ring

private noncomputable def gaussianFairDensity (t : ℝ) : ℝ → ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ • (gaussianPDF t 1 + gaussianPDF (-t) 1)

private theorem gaussianFairDensity_measurable (t : ℝ) : Measurable (gaussianFairDensity t) := by
  unfold gaussianFairDensity
  exact measurable_const.mul ((measurable_gaussianPDF _ _).add (measurable_gaussianPDF _ _))

private theorem gaussianOutputLaw (t : ℝ) :
    (binaryGaussian t).outputLaw = volume.withDensity (gaussianFairDensity t) := by
  rw [outputLaw]
  change (2 : ℝ≥0∞)⁻¹ • (gaussianReal t 1 + gaussianReal (-t) 1) = _
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    gaussianFairDensity, withDensity_smul _ ((measurable_gaussianPDF _ _).add (measurable_gaussianPDF _ _)),
    withDensity_add_left (measurable_gaussianPDF _ _) _]

private theorem gaussianFairDensity_mul_posterior (t : ℝ) :
    gaussianFairDensity t * (fun y => ENNReal.ofReal (2*gaussianPosterior t y)) = gaussianPDF t 1 := by
  funext y
  let A := gaussianPDFReal t 1 y
  let B := gaussianPDFReal (-t) 1 y
  have hA : 0 < A := gaussianPDFReal_pos _ _ _ one_ne_zero
  have hB : 0 < B := gaussianPDFReal_pos _ _ _ one_ne_zero
  have hpost := (gaussianPosterior_unit t y).1
  have hz : ENNReal.ofReal (2⁻¹ : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  change (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal A + ENNReal.ofReal B) *
    ENNReal.ofReal (2*gaussianPosterior t y) = ENNReal.ofReal A
  rw [← hz, ← ENNReal.ofReal_add hA.le hB.le, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (add_nonneg hA.le hB.le))]
  congr 1
  rw [show B = A * Real.exp (-(2*t*y)) from gaussianPDFReal_negMean t y]
  unfold gaussianPosterior
  field_simp

/-- The positive-input posterior of a fair bit observed through the actual
binary-input AWGN channel. -/
theorem binaryGaussian_posterior (t : ℝ) :
    ∀ᵐ y ∂(binaryGaussian t).outputLaw,
      ((binaryGaussian t).plusDensity y).toReal / 2 = gaussianPosterior t y := by
  let a := binaryGaussian t
  let Q := a.outputLaw
  let f (y : ℝ) := ENNReal.ofReal (2*gaussianPosterior t y)
  have hf : Measurable f := (continuous_const.mul (gaussianPosterior_continuous t)).measurable.ennreal_ofReal
  have hQ : Q.withDensity f = a.plus := by
    rw [show Q = volume.withDensity (gaussianFairDensity t) from gaussianOutputLaw t,
      ← withDensity_mul _ (gaussianFairDensity_measurable t) hf,
      gaussianFairDensity_mul_posterior]
    exact (gaussianReal_of_var_ne_zero t one_ne_zero).symm
  have h := Measure.rnDeriv_withDensity Q hf
  rw [hQ] at h
  filter_upwards [h] with y hy
  rw [show a.plusDensity y = a.plus.rnDeriv Q y from rfl, hy]
  change (ENNReal.ofReal (2*gaussianPosterior t y)).toReal/2 = _
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (gaussianPosterior_unit t y).1)]
  ring

private noncomputable def awgnEntropyKernel (t y : ℝ) : ℝ :=
  InfoTheory.binaryEntropy (gaussianPosterior t y)

private theorem awgnEntropyKernel_neg (t y : ℝ) :
    awgnEntropyKernel t (-y) = awgnEntropyKernel t y := by
  rw [awgnEntropyKernel, gaussianPosterior_neg, ← InfoTheory.Known.binaryEntropy_symm]
  rfl

private theorem awgnEntropyKernel_continuous (t : ℝ) : Continuous (awgnEntropyKernel t) := by
  have heq : awgnEntropyKernel t =
      fun y => Real.binEntropy (gaussianPosterior t y) / Real.log 2 := by
    funext y
    exact InfoTheory.Known.binaryEntropy_eq_binEntropy (gaussianPosterior_unit t y).1
      (gaussianPosterior_unit t y).2
  rw [heq]
  exact (Real.binEntropy_continuous.comp (gaussianPosterior_continuous t)).div_const _

private theorem awgnEntropyKernel_continuous_param (z : ℝ) :
    Continuous (fun t => awgnEntropyKernel t (t+z)) := by
  have heq : (fun t => awgnEntropyKernel t (t+z)) =
      fun t => Real.binEntropy (gaussianPosterior t (t+z)) / Real.log 2 := by
    funext t
    exact InfoTheory.Known.binaryEntropy_eq_binEntropy (gaussianPosterior_unit t (t+z)).1
      (gaussianPosterior_unit t (t+z)).2
  rw [heq]
  exact (Real.binEntropy_continuous.comp (gaussianPosterior_continuous_param z)).div_const _

private theorem awgnEntropyKernel_bound (t y : ℝ) : ‖awgnEntropyKernel t y‖ ≤ 1 := by
  have h := gaussianPosterior_unit t y
  rw [Real.norm_eq_abs, awgnEntropyKernel, abs_of_nonneg (InfoTheory.Known.binaryEntropy_nonneg h.1 h.2)]
  exact InfoTheory.Known.binaryEntropy_le_one h.1 h.2

/-- Fixed-noise integral representation of the actual binary-input AWGN
conditional entropy. -/
theorem entropy_binaryGaussian_eq_integral (t : ℝ) :
    (binaryGaussian t).entropy = ∫ z, awgnEntropyKernel t (t+z) ∂gaussianReal 0 1 := by
  let g := awgnEntropyKernel t
  have hg : Measurable g := (awgnEntropyKernel_continuous t).measurable
  have hI (u : ℝ) : Integrable g (gaussianReal u 1) :=
    Integrable.of_bound hg.aestronglyMeasurable 1
      (Eventually.of_forall (awgnEntropyKernel_bound t))
  have hsymm : (∫ y, g y ∂gaussianReal (-t) 1) = ∫ y, g y ∂gaussianReal t 1 := by
    rw [← gaussianReal_map_neg (μ := t), integral_map measurable_neg.aemeasurable hg.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall (awgnEntropyKernel_neg t))
  have hshift : (∫ y, g y ∂gaussianReal t 1) = ∫ z, g (t+z) ∂gaussianReal 0 1 := by
    have hmap : (gaussianReal 0 1).map (fun z => t+z) = gaussianReal t 1 := by
      simpa using gaussianReal_map_const_add (μ := 0) (v := 1) t
    rw [← hmap, integral_map (by fun_prop) hg.aestronglyMeasurable]
  rw [entropy_eq_binary_posterior, integral_congr_ae
      ((binaryGaussian_posterior t).mono (fun _ hy => congrArg InfoTheory.binaryEntropy hy))]
  change (∫ y, g y ∂((2 : ℝ≥0∞)⁻¹ • (gaussianReal t 1+gaussianReal (-t) 1))) = _
  rw [integral_smul_measure, integral_add_measure (hI t) (hI (-t)), hsymm, hshift]
  norm_num [ENNReal.toReal_inv]
  change 1 / 2 * (_ + _) = ∫ z, g (t+z) ∂gaussianReal 0 1
  ring

private theorem binaryGaussian_entropy_continuous : Continuous (fun t => (binaryGaussian t).entropy) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  simp only [ContinuousAt, entropy_binaryGaussian_eq_integral]
  refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ => 1)
    (Eventually.of_forall ?_) (Eventually.of_forall ?_) (integrable_const _) (Eventually.of_forall ?_)
  · intro t
    exact ((awgnEntropyKernel_continuous t).comp (by fun_prop)).measurable.aestronglyMeasurable
  · intro t
    exact Eventually.of_forall fun z => awgnEntropyKernel_bound t (t+z)
  · intro z
    exact (awgnEntropyKernel_continuous_param z).continuousAt

private theorem binaryGaussian_entropy_zero_amplitude : (binaryGaussian 0).entropy = 1 := by
  rw [entropy_binaryGaussian_eq_integral]
  have he (y : ℝ) : awgnEntropyKernel 0 y = 1 := by
    have hq : gaussianPosterior 0 y = 1/2 := by norm_num [gaussianPosterior]
    rw [awgnEntropyKernel, hq, InfoTheory.Known.binaryEntropy_half]
  simp [he]

private theorem gaussianPosterior_limit (z : ℝ) :
    Tendsto (fun t => gaussianPosterior t (t+z)) atTop (𝓝 1) := by
  have hineq : (fun t : ℝ => t) ≤ᶠ[atTop] fun t => 2*t*(t+z) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1-z)] with t ht hz
    have h := mul_nonneg (show 0 ≤ t+z-1 by linarith) (show 0 ≤ t by linarith)
    nlinarith only [h, ht]
  have hprod : Tendsto (fun t => 2*t*(t+z)) atTop atTop :=
    tendsto_atTop_mono' _ hineq tendsto_id
  have hdec : Tendsto (fun t => Real.exp (-(2*t*(t+z)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hprod)
  have hden : Tendsto (fun t => 1 + Real.exp (-(2*t*(t+z)))) atTop (𝓝 ((1 : ℝ)+0)) :=
    tendsto_const_nhds.add hdec
  simpa [gaussianPosterior] using hden.inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)

private theorem binaryGaussian_entropy_infty : Tendsto (fun t => (binaryGaussian t).entropy) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := gaussianReal 0 1) (l := atTop) (f := fun _ => (0 : ℝ))
    (F := fun t z => awgnEntropyKernel t (t+z)) (fun _ => 1)
    (Eventually.of_forall fun t =>
      ((awgnEntropyKernel_continuous t).comp (by fun_prop)).measurable.aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun z => awgnEntropyKernel_bound t (t+z))
    (integrable_const _) (Eventually.of_forall fun z => by
      have hEq (t : ℝ) : awgnEntropyKernel t (t+z) =
          Real.binEntropy (gaussianPosterior t (t+z)) / Real.log 2 :=
        InfoTheory.Known.binaryEntropy_eq_binEntropy (gaussianPosterior_unit t (t+z)).1
          (gaussianPosterior_unit t (t+z)).2
      simp_rw [hEq]
      have hh := Real.binEntropy_continuous.continuousAt.tendsto.comp (gaussianPosterior_limit z)
      simpa using hh.div_const (Real.log 2))
  simpa only [entropy_binaryGaussian_eq_integral, integral_zero] using h

/-- The actual binary-input AWGN family realizes every strict conditional
entropy level. The witness has positive signal amplitude. -/
theorem binaryGaussian_spans (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ t : ℝ, 0 < t ∧ (binaryGaussian t).IsOutputSymmetric ∧ (binaryGaussian t).entropy = s := by
  obtain ⟨T, hT, hTs⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (binaryGaussian_entropy_infty.eventually (gt_mem_nhds hs.1))).exists
  have hseg := intermediate_value_Icc' hT.le binaryGaussian_entropy_continuous.continuousOn
  have hmem : s ∈ Icc (binaryGaussian T).entropy (binaryGaussian 0).entropy := by
    rw [binaryGaussian_entropy_zero_amplitude]
    exact ⟨hTs.le, hs.2.le⟩
  obtain ⟨t, ht, hts⟩ := hseg hmem
  have ht₀ : t ≠ 0 := by
    intro h
    have he : 1 = s := by simpa [h, binaryGaussian_entropy_zero_amplitude] using hts
    exact hs.2.ne' he
  exact ⟨t, lt_of_le_of_ne ht.1 ht₀.symm, binaryGaussian_outputSymmetric t, hts⟩

/-- The BEC family for the operational threshold supremum. -/
noncomputable def binaryErasureFamily (p : Set.Icc (0 : ℝ) 1) : PackedObservation :=
  ⟨Fin 3, inferInstance, binaryErasure p.val p.property⟩

/-- The positive-amplitude BIAWGN family for the operational threshold supremum. -/
noncomputable def binaryGaussianFamily (t : Set.Ioi (0 : ℝ)) : PackedObservation :=
  ⟨ℝ, inferInstance, binaryGaussian t.val⟩

open Lean in
run_cmd do
  for result in #[``binaryErasure, ``binaryErasure_outputSymmetric, ``entropy_binaryErasure,
      ``binaryErasure_spans, ``binaryGaussian, ``binaryGaussian_outputSymmetric,
      ``binaryGaussian_posterior, ``entropy_binaryGaussian_eq_integral, ``binaryGaussian_spans,
      ``binaryErasureFamily, ``binaryGaussianFamily] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation
