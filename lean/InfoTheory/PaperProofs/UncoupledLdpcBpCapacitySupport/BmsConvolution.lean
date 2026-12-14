import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.BmsEntropySeries
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Prod

/-! The actual variable-node and check-node operations on a pair of binary observations. -/

open MeasureTheory ENNReal Filter Set

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

/-- Two independent observations conditional on the same input sign. -/
noncomputable def variableNode (a : BinaryObservation Y) (b : BinaryObservation Z) :
    BinaryObservation (Y × Z) where
  plus := a.plus.prod b.plus
  minus := a.minus.prod b.minus
  plus_probability := inferInstance
  minus_probability := inferInstance

/-- Two independent observations of independent signs, with their parity as input. -/
noncomputable def check (a : BinaryObservation Y) (b : BinaryObservation Z) :
    BinaryObservation (Y × Z) where
  plus := (2 : ℝ≥0∞)⁻¹ • (a.plus.prod b.plus + a.minus.prod b.minus)
  minus := (2 : ℝ≥0∞)⁻¹ • (a.plus.prod b.minus + a.minus.prod b.plus)
  plus_probability := ⟨by
    rw [smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul,
      one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  minus_probability := ⟨by
    rw [smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul,
      one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

theorem outputLaw_check (a : BinaryObservation Y) (b : BinaryObservation Z) :
    (a.check b).outputLaw = a.outputLaw.prod b.outputLaw := by
  simp only [outputLaw, check, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.add_prod, Measure.prod_add, smul_add, smul_smul]
  ac_rfl

/-- The Bhattacharyya integral is the geometric-mean overlap relative to
the fair-input output law. -/
theorem bhattacharyya_eq_density_integral (a : BinaryObservation Y) :
    a.bhattacharyya =
      ∫ y, Real.sqrt ((a.plusDensity y).toReal * (a.minusDensity y).toReal) ∂a.outputLaw := by
  apply integral_congr_ae
  filter_upwards [a.density_toReal] with y hy
  rw [hy.1, hy.2]
  congr 1
  unfold reliability
  rw [sq_abs]
  ring

/-- The overlap is unchanged if both likelihoods are expressed with
respect to the same dominating measure. -/
theorem bhattacharyya_eq_common_density_integral (a : BinaryObservation Y)
    (μ : Measure Y) [SigmaFinite μ] (hμ : a.outputLaw ≪ μ) :
    a.bhattacharyya =
      ∫ y, Real.sqrt ((a.plus.rnDeriv μ y).toReal * (a.minus.rnDeriv μ y).toReal) ∂μ := by
  rw [a.bhattacharyya_eq_density_integral, ← integral_toReal_rnDeriv_mul hμ]
  apply integral_congr_ae
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := μ) a.plus_absolutelyContinuous,
    Measure.rnDeriv_mul_rnDeriv (κ := μ) a.minus_absolutelyContinuous] with y hp hm
  change a.plusDensity y * a.outputLaw.rnDeriv μ y = a.plus.rnDeriv μ y at hp
  change a.minusDensity y * a.outputLaw.rnDeriv μ y = a.minus.rnDeriv μ y at hm
  rw [← hp, ← hm, ENNReal.toReal_mul, ENNReal.toReal_mul]
  rw [show ((a.plusDensity y).toReal * (a.outputLaw.rnDeriv μ y).toReal) *
    ((a.minusDensity y).toReal * (a.outputLaw.rnDeriv μ y).toReal) =
    ((a.outputLaw.rnDeriv μ y).toReal)^2 * ((a.plusDensity y).toReal * (a.minusDensity y).toReal)
    by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ENNReal.toReal_nonneg]

private theorem prod_density {μ : Measure Y} {ν : Measure Z}
    [SFinite μ] [SFinite ν] {f : Y → ℝ≥0∞} {g : Z → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.withDensity f).prod (ν.withDensity g) =
      (μ.prod ν).withDensity (fun z => f z.1 * g z.2) :=
  prod_withDensity hf hg

/-- The same-sign plus law has the product likelihood on the two fair-input laws. -/
theorem variable_plus_withDensity (a : BinaryObservation Y) (b : BinaryObservation Z) :
    (a.variableNode b).plus = (a.outputLaw.prod b.outputLaw).withDensity (fun z =>
      a.plusDensity z.1 * b.plusDensity z.2) := by
  change a.plus.prod b.plus = _
  rw [← a.withDensity_plusDensity, ← b.withDensity_plusDensity]
  exact prod_density a.measurable_plusDensity b.measurable_plusDensity

/-- The same-sign minus law has the product likelihood on the two fair-input laws. -/
theorem variable_minus_withDensity (a : BinaryObservation Y) (b : BinaryObservation Z) :
    (a.variableNode b).minus = (a.outputLaw.prod b.outputLaw).withDensity (fun z =>
      a.minusDensity z.1 * b.minusDensity z.2) := by
  change a.minus.prod b.minus = _
  rw [← a.withDensity_minusDensity, ← b.withDensity_minusDensity]
  exact prod_density a.measurable_minusDensity b.measurable_minusDensity

/-- Bhattacharyya multiplicativity for the actual independent conditional
output laws at a variable node. -/
theorem bhattacharyya_variable (a : BinaryObservation Y) (b : BinaryObservation Z) :
    (a.variableNode b).bhattacharyya = a.bhattacharyya * b.bhattacharyya := by
  let μ := a.outputLaw.prod b.outputLaw
  have hp : (a.variableNode b).plus ≪ μ := by rw [variable_plus_withDensity]; exact withDensity_absolutelyContinuous _ _
  have hm : (a.variableNode b).minus ≪ μ := by rw [variable_minus_withDensity]; exact withDensity_absolutelyContinuous _ _
  have hμ : (a.variableNode b).outputLaw ≪ μ :=
    (hp.add_left hm).smul_left (2 : ℝ≥0∞)⁻¹
  have hF : (a.variableNode b).plus.rnDeriv μ =ᵐ[μ] fun z => a.plusDensity z.1 * b.plusDensity z.2 := by
    rw [variable_plus_withDensity]
    exact Measure.rnDeriv_withDensity _ ((a.measurable_plusDensity.comp measurable_fst).mul
      (b.measurable_plusDensity.comp measurable_snd))
  have hG : (a.variableNode b).minus.rnDeriv μ =ᵐ[μ] fun z => a.minusDensity z.1 * b.minusDensity z.2 := by
    rw [variable_minus_withDensity]
    exact Measure.rnDeriv_withDensity _ ((a.measurable_minusDensity.comp measurable_fst).mul
      (b.measurable_minusDensity.comp measurable_snd))
  rw [(a.variableNode b).bhattacharyya_eq_common_density_integral μ hμ, a.bhattacharyya_eq_density_integral,
    b.bhattacharyya_eq_density_integral, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [hF, hG] with z hzF hzG
  rw [hzF, hzG, ENNReal.toReal_mul, ENNReal.toReal_mul, show
    ((a.plusDensity z.1).toReal * (b.plusDensity z.2).toReal) *
    ((a.minusDensity z.1).toReal * (b.minusDensity z.2).toReal) =
    ((a.plusDensity z.1).toReal * (a.minusDensity z.1).toReal) *
    ((b.plusDensity z.2).toReal * (b.minusDensity z.2).toReal) by ring, Real.sqrt_mul (by positivity)]

private theorem half_add_withDensity {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (2 : ℝ≥0∞)⁻¹ • (μ.withDensity f + μ.withDensity g) =
      μ.withDensity (fun z => (2 : ℝ≥0∞)⁻¹ * (f z + g z)) := by
  change _ = μ.withDensity ((2 : ℝ≥0∞)⁻¹ • (f + g))
  rw [withDensity_smul _ (by fun_prop), withDensity_add_left hf]

/-- The same-parity law has the average of the two same-sign product likelihoods. -/
theorem check_plus_withDensity (a : BinaryObservation Y) (b : BinaryObservation Z) :
    (a.check b).plus = (a.outputLaw.prod b.outputLaw).withDensity (fun z =>
      (2 : ℝ≥0∞)⁻¹ * (a.plusDensity z.1 * b.plusDensity z.2 + a.minusDensity z.1 * b.minusDensity z.2)) := by
  change (2 : ℝ≥0∞)⁻¹ • (a.plus.prod b.plus + a.minus.prod b.minus) = _
  rw [← a.withDensity_plusDensity, ← b.withDensity_plusDensity, ← a.withDensity_minusDensity,
    ← b.withDensity_minusDensity, prod_density a.measurable_plusDensity b.measurable_plusDensity,
    prod_density a.measurable_minusDensity b.measurable_minusDensity]
  exact half_add_withDensity _ (by fun_prop) (by fun_prop)

/-- The opposite-parity law has the average of the two opposite-sign product likelihoods. -/
theorem check_minus_withDensity (a : BinaryObservation Y) (b : BinaryObservation Z) :
    (a.check b).minus = (a.outputLaw.prod b.outputLaw).withDensity (fun z =>
      (2 : ℝ≥0∞)⁻¹ * (a.plusDensity z.1 * b.minusDensity z.2 + a.minusDensity z.1 * b.plusDensity z.2)) := by
  change (2 : ℝ≥0∞)⁻¹ • (a.plus.prod b.minus + a.minus.prod b.plus) = _
  rw [← a.withDensity_plusDensity, ← b.withDensity_plusDensity, ← a.withDensity_minusDensity,
    ← b.withDensity_minusDensity, prod_density a.measurable_plusDensity b.measurable_minusDensity,
    prod_density a.measurable_minusDensity b.measurable_plusDensity]
  exact half_add_withDensity _ (by fun_prop) (by fun_prop)

/-- The posterior sign mean of the actual parity observation is the
product of the two individual posterior sign means. -/
theorem posteriorMean_check (a : BinaryObservation Y) (b : BinaryObservation Z) :
    (a.check b).posteriorMean =ᵐ[a.outputLaw.prod b.outputLaw] fun z =>
      a.posteriorMean z.1 * b.posteriorMean z.2 := by
  let μ := a.outputLaw.prod b.outputLaw
  have hP : (a.check b).plusDensity =ᵐ[μ] fun z => (2 : ℝ≥0∞)⁻¹ *
      (a.plusDensity z.1 * b.plusDensity z.2 + a.minusDensity z.1 * b.minusDensity z.2) := by
    unfold plusDensity
    rw [outputLaw_check, check_plus_withDensity]
    exact Measure.rnDeriv_withDensity _ (by fun_prop)
  have hN : (a.check b).minusDensity =ᵐ[μ] fun z => (2 : ℝ≥0∞)⁻¹ *
      (a.plusDensity z.1 * b.minusDensity z.2 + a.minusDensity z.1 * b.plusDensity z.2) := by
    unfold minusDensity
    rw [outputLaw_check, check_minus_withDensity]
    exact Measure.rnDeriv_withDensity _ (by fun_prop)
  let af := Measure.quasiMeasurePreserving_fst (μ := a.outputLaw) (ν := b.outputLaw)
  let bf := Measure.quasiMeasurePreserving_snd (μ := a.outputLaw) (ν := b.outputLaw)
  filter_upwards [hP, hN, af.ae a.plusDensity_ne_top, af.ae a.minusDensity_ne_top,
    bf.ae b.plusDensity_ne_top, bf.ae b.minusDensity_ne_top] with z hzP hzN ap am bp bm
  unfold posteriorMean
  rw [hzP, hzN]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ap bp) (ENNReal.mul_ne_top am bm),
    ENNReal.toReal_add (ENNReal.mul_ne_top ap bm) (ENNReal.mul_ne_top am bp)]
  simp only [ENNReal.toReal_mul]
  ring

/-- Even moments multiply at check nodes on their actual parity-output law. -/
theorem moment_check (a : BinaryObservation Y) (b : BinaryObservation Z) (k : ℕ) :
    (a.check b).moment k = a.moment k * b.moment k := by
  unfold moment
  rw [outputLaw_check, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [posteriorMean_check a b] with z hz
  simp only [reliability, hz, abs_mul, mul_pow]

/-- An independent pair of observations of one sign is output-symmetric
when each component is. -/
theorem variableNode_outputSymmetric {a : BinaryObservation Y} {b : BinaryObservation Z}
    (ha : a.IsOutputSymmetric) (hb : b.IsOutputSymmetric) :
    (a.variableNode b).IsOutputSymmetric := by
  obtain ⟨f, hf, hfmap⟩ := ha
  obtain ⟨g, hg, hgmap⟩ := hb
  refine ⟨f.prodCongr g, fun p => Prod.ext (hf p.1) (hg p.2), ?_⟩
  change (a.minus.prod b.minus).map (Prod.map f g) = a.plus.prod b.plus
  rw [← Measure.map_prod_map _ _ f.measurable g.measurable, hfmap, hgmap]

/-- Flipping either one component's output swaps the two parity states. -/
theorem check_outputSymmetric {a : BinaryObservation Y} (b : BinaryObservation Z)
    (ha : a.IsOutputSymmetric) : (a.check b).IsOutputSymmetric := by
  obtain ⟨f, hf, hfmap⟩ := ha
  have hback : a.plus.map f = a.minus := by
    rw [← hfmap, Measure.map_map f.measurable f.measurable]
    rw [show (f ∘ f) = id from funext hf, Measure.map_id]
  refine ⟨f.prodCongr (MeasurableEquiv.refl Z), fun p => Prod.ext (hf p.1) rfl, ?_⟩
  change ((2 : ℝ≥0∞)⁻¹ • (a.plus.prod b.minus + a.minus.prod b.plus)).map
    (Prod.map f id) = (2 : ℝ≥0∞)⁻¹ • (a.plus.prod b.plus + a.minus.prod b.minus)
  have hfm : Measurable (Prod.map f (@id Z)) := f.measurable.prodMap measurable_id
  rw [Measure.map_smul _ hfm.aemeasurable, Measure.map_add _ _ hfm,
    ← Measure.map_prod_map _ _ f.measurable measurable_id,
    ← Measure.map_prod_map _ _ f.measurable measurable_id, hback, hfmap,
    Measure.map_id, Measure.map_id, add_comm]

/-- The exact moment expansion of the parity-side entropy gap from Lemma 3. -/
theorem hasSum_check_entropyGap (a : BinaryObservation Y) (b : BinaryObservation Z) :
    HasSum (fun n : ℕ => entropyCoefficient n * (1 - a.moment (n + 1)) * b.moment (n + 1))
      ((a.check b).entropy - b.entropy) := by
  convert b.hasSum_entropy_moment.sub (a.check b).hasSum_entropy_moment using 1
  · funext n
    simp only [moment_check]
    ring
  · ring

/-- Retaining the second-moment term gives a finite lower bound on
the parity-side entropy gap for any binary-input observation pair. -/
theorem check_entropyGap_ge_firstMoment (a : BinaryObservation Y) (b : BinaryObservation Z) :
    entropyCoefficient 0 * (1 - a.moment 1) * b.moment 1 ≤ (a.check b).entropy - b.entropy := by
  have h := hasSum_check_entropyGap a b
  rw [← h.tsum_eq]
  exact h.summable.le_tsum 0 (fun n _ =>
    mul_nonneg (mul_nonneg (entropyCoefficient_nonneg n) (sub_nonneg.mpr (a.moment_le_one _)))
      (b.moment_nonneg _))

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation
