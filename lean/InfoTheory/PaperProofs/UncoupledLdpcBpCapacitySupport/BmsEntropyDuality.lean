import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.BmsConvolution

/-! The entropy chain rule for the actual variable and parity observation laws. -/

open MeasureTheory ENNReal Filter

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

/-- The conditional entropy contribution of two likelihoods at an output. -/
private noncomputable def cellEntropy (p q : ℝ) : ℝ :=
  (Real.negMulLog p + Real.negMulLog q - Real.negMulLog (p + q)) / Real.log 2

private theorem cellEntropy_eq_binaryEntropy {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    cellEntropy p q = (p + q) * InfoTheory.binaryEntropy (p / (p + q)) := by
  rcases (add_nonneg hp hq).eq_or_lt with h | h
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    simp [cellEntropy, hp0, hq0]
  let s := p + q
  let x := p / s
  let y := q / s
  have hx : 0 ≤ x := div_nonneg hp h.le
  have hx1 : x ≤ 1 := (div_le_one h).mpr (le_add_of_nonneg_right hq)
  have hsx : s * x = p := mul_div_cancel₀ _ h.ne'
  have hsy : s * y = q := mul_div_cancel₀ _ h.ne'
  have hsum : x + y = 1 := by dsimp [x, y]; rw [← add_div, div_self h.ne']
  change cellEntropy p q = s * InfoTheory.binaryEntropy x
  rw [InfoTheory.Known.binaryEntropy_eq_binEntropy_div hx hx1,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, show 1 - x = y by linarith only [hsum]]
  unfold cellEntropy
  rw [show p + q = s by rfl, ← hsx, ← hsy, Real.negMulLog_mul, Real.negMulLog_mul,
    ← mul_div_assoc]
  congr 1
  linear_combination (Real.negMulLog s) * hsum

private theorem cellEntropy_nonneg_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ cellEntropy p q ∧ cellEntropy p q ≤ p + q := by
  rw [cellEntropy_eq_binaryEntropy hp hq]
  have hsum := add_nonneg hp hq
  have h₀ := div_nonneg hp hsum
  have h₁ := div_le_one_of_le₀ (le_add_of_nonneg_right hq) hsum
  exact ⟨mul_nonneg hsum (InfoTheory.Known.binaryEntropy_nonneg h₀ h₁),
    mul_le_of_le_one_right hsum (InfoTheory.Known.binaryEntropy_le_one h₀ h₁)⟩

private theorem cellEntropy_scale (s p q : ℝ) :
    cellEntropy (s * p) (s * q) = s * cellEntropy p q := by
  unfold cellEntropy
  rw [← mul_add, Real.negMulLog_mul, Real.negMulLog_mul, Real.negMulLog_mul]
  ring

private theorem cellEntropy_parity_chain (p q u v : ℝ)
    (hpq : p + q = 2) (huv : u + v = 2) :
    cellEntropy (p * u) (q * v) + cellEntropy (p * v) (q * u) +
        cellEntropy (p * u + q * v) (p * v + q * u) =
      2 * cellEntropy p q + 2 * cellEntropy u v := by
  unfold cellEntropy
  rw [show p * u + q * v + (p * v + q * u) = (p + q) * (u + v) by ring]
  rw [Real.negMulLog_mul]
  simp only [Real.negMulLog_mul]
  ring_nf
  linear_combination
    (Real.negMulLog p + Real.negMulLog q - Real.negMulLog (p + q)) / Real.log 2 * huv +
    (Real.negMulLog u + Real.negMulLog v - Real.negMulLog (u + v)) / Real.log 2 * hpq

/-- Conditional entropy is the expected Bernoulli entropy of the posterior
probability of the plus sign. -/
theorem entropy_eq_binary_posterior (a : BinaryObservation Y) :
    a.entropy = ∫ y, InfoTheory.binaryEntropy ((a.plusDensity y).toReal / 2) ∂a.outputLaw := by
  apply integral_congr_ae
  filter_upwards [a.density_toReal] with y h
  unfold reliability
  by_cases hy : 0 ≤ a.posteriorMean y
  · rw [abs_of_nonneg hy, h.1, InfoTheory.Known.binaryEntropy_symm ((1 - a.posteriorMean y) / 2)]
    congr 1
    ring
  · rw [abs_of_neg (lt_of_not_ge hy), h.1]
    congr 1
    ring

private theorem entropy_eq_half_cell_integral (a : BinaryObservation Y) :
    a.entropy = (1 / 2 : ℝ) * ∫ y, cellEntropy (a.plusDensity y).toReal
      (a.minusDensity y).toReal ∂a.outputLaw := by
  rw [entropy_eq_binary_posterior a, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [a.density_toReal] with y h
  rw [cellEntropy_eq_binaryEntropy ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    show (a.plusDensity y).toReal + (a.minusDensity y).toReal = 2 by linarith only [h.1, h.2]]
  ring

private theorem integrable_cellEntropy_rnDeriv (a : BinaryObservation Y) (μ : Measure Y) :
    Integrable (fun y => cellEntropy (a.plus.rnDeriv μ y).toReal (a.minus.rnDeriv μ y).toReal) μ := by
  have hmeas : Measurable
      (fun y => cellEntropy (a.plus.rnDeriv μ y).toReal (a.minus.rnDeriv μ y).toReal) := by
    unfold cellEntropy
    fun_prop
  have hp : Integrable (fun y => (a.plus.rnDeriv μ y).toReal) μ := Measure.integrable_toReal_rnDeriv
  have hm : Integrable (fun y => (a.minus.rnDeriv μ y).toReal) μ := Measure.integrable_toReal_rnDeriv
  apply (hp.add hm).mono' hmeas.aestronglyMeasurable
  exact Eventually.of_forall fun y => by
    have h := cellEntropy_nonneg_le
      (p := (a.plus.rnDeriv μ y).toReal) (q := (a.minus.rnDeriv μ y).toReal)
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2

private theorem entropy_eq_half_reference_cell_integral (a : BinaryObservation Y)
    (μ : Measure Y) [SigmaFinite μ] (hμ : a.outputLaw ≪ μ) :
    a.entropy = (1 / 2 : ℝ) * ∫ y, cellEntropy
      (a.plus.rnDeriv μ y).toReal (a.minus.rnDeriv μ y).toReal ∂μ := by
  rw [entropy_eq_half_cell_integral a, ← integral_toReal_rnDeriv_mul hμ]
  congr 1
  apply integral_congr_ae
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := μ) a.plus_absolutelyContinuous,
    Measure.rnDeriv_mul_rnDeriv (κ := μ) a.minus_absolutelyContinuous] with y hp hm
  change a.plusDensity y * a.outputLaw.rnDeriv μ y = a.plus.rnDeriv μ y at hp
  change a.minusDensity y * a.outputLaw.rnDeriv μ y = a.minus.rnDeriv μ y at hm
  rw [← hp, ← hm, ENNReal.toReal_mul, ENNReal.toReal_mul,
    mul_comm (a.plusDensity y).toReal, mul_comm (a.minusDensity y).toReal, cellEntropy_scale]

/-- Apply an invertible measurable change of coordinates to the output. -/
noncomputable def mapEquiv (a : BinaryObservation Y) (f : Y ≃ᵐ Z) : BinaryObservation Z where
  plus := a.plus.map f
  minus := a.minus.map f
  plus_probability := ⟨by rw [Measure.map_apply f.measurable MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩
  minus_probability := ⟨by rw [Measure.map_apply f.measurable MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

theorem outputLaw_mapEquiv (a : BinaryObservation Y) (f : Y ≃ᵐ Z) :
    (a.mapEquiv f).outputLaw = a.outputLaw.map f := by
  change (2 : ℝ≥0∞)⁻¹ • (a.plus.map f + a.minus.map f) =
    ((2 : ℝ≥0∞)⁻¹ • (a.plus + a.minus)).map f
  rw [Measure.map_smul _ f.measurable.aemeasurable, Measure.map_add _ _ f.measurable]

/-- A measurable re-labeling of the output preserves conditional entropy. -/
theorem entropy_mapEquiv (a : BinaryObservation Y) (f : Y ≃ᵐ Z) :
    (a.mapEquiv f).entropy = a.entropy := by
  rw [entropy_eq_binary_posterior, entropy_eq_binary_posterior, outputLaw_mapEquiv, integral_map_equiv]
  apply integral_congr_ae
  filter_upwards [f.measurableEmbedding.rnDeriv_map a.plus a.outputLaw] with y h
  change InfoTheory.binaryEntropy
      ((((a.mapEquiv f).plus).rnDeriv (a.mapEquiv f).outputLaw (f y)).toReal / 2) =
    InfoTheory.binaryEntropy ((a.plusDensity y).toReal / 2)
  rw [outputLaw_mapEquiv, show (a.mapEquiv f).plus = a.plus.map f from rfl, h]
  rfl

/-- Exchange the labels of the two input signs. -/
def swapInputs (a : BinaryObservation Y) : BinaryObservation Y :=
  ⟨a.minus, a.plus, inferInstance, inferInstance⟩

@[simp] theorem outputLaw_swapInputs (a : BinaryObservation Y) :
    a.swapInputs.outputLaw = a.outputLaw := by
  simp only [outputLaw, swapInputs, add_comm a.minus a.plus]

@[simp] theorem plusDensity_swapInputs (a : BinaryObservation Y) :
    a.swapInputs.plusDensity = a.minusDensity := by
  rw [plusDensity, outputLaw_swapInputs]
  rfl

@[simp] theorem minusDensity_swapInputs (a : BinaryObservation Y) :
    a.swapInputs.minusDensity = a.plusDensity := by
  rw [minusDensity, outputLaw_swapInputs]
  rfl

/-- A binary observation is determined by its two conditional laws. -/
theorem eq_of_laws {a b : BinaryObservation Y}
    (hplus : a.plus = b.plus) (hminus : a.minus = b.minus) : a = b := by
  cases a; cases b
  simp_all

/-- In a symmetric binary channel, swapping the inputs is equivalent to
applying its output involution. -/
theorem exists_mapEquiv_eq_swapInputs (a : BinaryObservation Y) (ha : a.IsOutputSymmetric) :
    ∃ f : Y ≃ᵐ Y, a.mapEquiv f = a.swapInputs := by
  obtain ⟨f, hf, hfmap⟩ := ha
  refine ⟨f, eq_of_laws ?_ hfmap⟩
  change a.plus.map f = a.minus
  rw [← hfmap, Measure.map_map f.measurable f.measurable,
    show f ∘ f = id from funext hf, Measure.map_id]

private theorem variableNode_mapEquiv_right (a : BinaryObservation Y) (b : BinaryObservation Z)
    (f : Z ≃ᵐ Z) :
    a.variableNode (b.mapEquiv f) =
      (a.variableNode b).mapEquiv ((MeasurableEquiv.refl Y).prodCongr f) := by
  apply eq_of_laws
  · change a.plus.prod (b.plus.map f) = (a.plus.prod b.plus).map (Prod.map id f)
    rw [← Measure.map_prod_map _ _ measurable_id f.measurable, Measure.map_id]
  · change a.minus.prod (b.minus.map f) = (a.minus.prod b.minus).map (Prod.map id f)
    rw [← Measure.map_prod_map _ _ measurable_id f.measurable, Measure.map_id]

private theorem entropy_cell_of_explicit_density (a : BinaryObservation Y)
    (μ : Measure Y) [SigmaFinite μ] {f g : Y → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hp : a.plus = μ.withDensity f) (hm : a.minus = μ.withDensity g) :
    let F := fun y => cellEntropy (f y).toReal (g y).toReal
    Integrable F μ ∧ a.entropy = (1 / 2 : ℝ) * (∫ y, F y ∂μ) := by
  let F := fun y => cellEntropy (f y).toReal (g y).toReal
  let G := fun y => cellEntropy (a.plus.rnDeriv μ y).toReal (a.minus.rnDeriv μ y).toReal
  have hp' : a.plus.rnDeriv μ =ᵐ[μ] f := hp ▸ Measure.rnDeriv_withDensity μ hf
  have hm' : a.minus.rnDeriv μ =ᵐ[μ] g := hm ▸ Measure.rnDeriv_withDensity μ hg
  have heq : G =ᵐ[μ] F := by
    filter_upwards [hp', hm'] with y hpy hmy
    simp only [F, G, hpy, hmy]
  have hP : a.plus ≪ μ := hp ▸ withDensity_absolutelyContinuous _ _
  have hM : a.minus ≪ μ := hm ▸ withDensity_absolutelyContinuous _ _
  have hA : a.outputLaw ≪ μ := (hP.add_left hM).smul_left (2 : ℝ≥0∞)⁻¹
  refine ⟨(integrable_cellEntropy_rnDeriv a μ).congr heq, ?_⟩
  rw [entropy_eq_half_reference_cell_integral a μ hA, integral_congr_ae heq]

/-- The two-parity entropy split, retaining the two distinct conditional
variable observations before using output symmetry. -/
theorem entropy_parity_split (a : BinaryObservation Y) (b : BinaryObservation Z) :
    a.entropy + b.entropy =
      (a.check b).entropy + ((a.variableNode b).entropy + (a.variableNode b.swapInputs).entropy) / 2 := by
  let μ := a.outputLaw.prod b.outputLaw
  let f (z : Y × Z) := a.plusDensity z.1 * b.plusDensity z.2
  let g (z : Y × Z) := a.minusDensity z.1 * b.minusDensity z.2
  let u (z : Y × Z) := a.plusDensity z.1 * b.minusDensity z.2
  let v (z : Y × Z) := a.minusDensity z.1 * b.plusDensity z.2
  let cp (z : Y × Z) := (2 : ℝ≥0∞)⁻¹ * (f z + g z)
  let cm (z : Y × Z) := (2 : ℝ≥0∞)⁻¹ * (u z + v z)
  have huf : (a.variableNode b.swapInputs).plus = μ.withDensity u := by
    simpa only [outputLaw_swapInputs, plusDensity_swapInputs] using
      variable_plus_withDensity a b.swapInputs
  have hvf : (a.variableNode b.swapInputs).minus = μ.withDensity v := by
    simpa only [outputLaw_swapInputs, minusDensity_swapInputs] using
      variable_minus_withDensity a b.swapInputs
  have hP := entropy_cell_of_explicit_density (a.variableNode b) μ (f := f) (g := g)
    (by dsimp only [f]; fun_prop) (by dsimp only [g]; fun_prop)
    (variable_plus_withDensity a b) (variable_minus_withDensity a b)
  have hQ := entropy_cell_of_explicit_density (a.variableNode b.swapInputs) μ (f := u) (g := v)
    (by dsimp only [u]; fun_prop) (by dsimp only [v]; fun_prop) huf hvf
  have hC := entropy_cell_of_explicit_density (a.check b) μ (f := cp) (g := cm)
    (by dsimp only [cp, f, g]; fun_prop) (by dsimp only [cm, u, v]; fun_prop)
    (check_plus_withDensity a b) (check_minus_withDensity a b)
  let A (y : Y) := cellEntropy (a.plusDensity y).toReal (a.minusDensity y).toReal
  let B (z : Z) := cellEntropy (b.plusDensity z).toReal (b.minusDensity z).toReal
  let P (z : Y × Z) := cellEntropy (f z).toReal (g z).toReal
  let Q (z : Y × Z) := cellEntropy (u z).toReal (v z).toReal
  let C (z : Y × Z) := cellEntropy (cp z).toReal (cm z).toReal
  have hAi : Integrable A a.outputLaw := integrable_cellEntropy_rnDeriv a a.outputLaw
  have hBi : Integrable B b.outputLaw := integrable_cellEntropy_rnDeriv b b.outputLaw
  have hAf : Integrable (fun z : Y × Z => A z.1) μ :=
    (measurePreserving_fst (μ := a.outputLaw) (ν := b.outputLaw)).integrable_comp_of_integrable hAi
  have hBf : Integrable (fun z : Y × Z => B z.2) μ :=
    (measurePreserving_snd (μ := a.outputLaw) (ν := b.outputLaw)).integrable_comp_of_integrable hBi
  let af := Measure.quasiMeasurePreserving_fst (μ := a.outputLaw) (ν := b.outputLaw)
  let bf := Measure.quasiMeasurePreserving_snd (μ := a.outputLaw) (ν := b.outputLaw)
  have hchain : (fun z => P z + Q z + 2 * C z) =ᵐ[μ] fun z => 2 * A z.1 + 2 * B z.2 := by
    filter_upwards [af.ae a.plusDensity_ne_top, af.ae a.minusDensity_ne_top,
      bf.ae b.plusDensity_ne_top, bf.ae b.minusDensity_ne_top,
      af.ae a.density_toReal, bf.ae b.density_toReal] with z ap am bp bm aunit bunit
    have has : (a.plusDensity z.1).toReal + (a.minusDensity z.1).toReal = 2 :=
      by linarith only [aunit.1, aunit.2]
    have hbs : (b.plusDensity z.2).toReal + (b.minusDensity z.2).toReal = 2 :=
      by linarith only [bunit.1, bunit.2]
    dsimp only [P, Q, C, A, B, cp, cm, f, g, u, v]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ap bp) (ENNReal.mul_ne_top am bm),
      ENNReal.toReal_add (ENNReal.mul_ne_top ap bm) (ENNReal.mul_ne_top am bp)]
    simp only [ENNReal.toReal_mul, cellEntropy_scale]
    have hc := cellEntropy_parity_chain _ _ _ _ has hbs
    linarith only [hc]
  have hint := integral_congr_ae hchain
  change (∫ z, P z + Q z + 2 * C z ∂μ) = (∫ z, 2 * A z.1 + 2 * B z.2 ∂μ) at hint
  have hPi : Integrable P μ := hP.1
  have hQi : Integrable Q μ := hQ.1
  have hCi : Integrable C μ := hC.1
  have hPQ : Integrable (fun z => P z + Q z) μ := hPi.add hQi
  rw [integral_add hPQ (hCi.const_mul 2), integral_add hPi hQi,
    integral_add (hAf.const_mul 2) (hBf.const_mul 2), integral_const_mul,
    integral_const_mul, integral_const_mul] at hint
  simp only [μ, integral_fun_fst, integral_fun_snd, probReal_univ, one_smul] at hint
  have hAe : a.entropy = (1 / 2 : ℝ) * (∫ y, A y ∂a.outputLaw) := entropy_eq_half_cell_integral a
  have hBe : b.entropy = (1 / 2 : ℝ) * (∫ y, B y ∂b.outputLaw) := entropy_eq_half_cell_integral b
  rw [hAe, hBe, hP.2, hQ.2, hC.2]
  exact (by linarith only [hint])

/-- Entropy duality for the actual same-sign and parity observation measures. -/
theorem entropy_duality (a : BinaryObservation Y) (b : BinaryObservation Z)
    (hb : b.IsOutputSymmetric) :
    a.entropy + b.entropy = (a.check b).entropy + (a.variableNode b).entropy := by
  obtain ⟨f, hf⟩ := exists_mapEquiv_eq_swapInputs b hb
  have ht : (a.variableNode b.swapInputs).entropy = (a.variableNode b).entropy := by
    rw [← hf, variableNode_mapEquiv_right, entropy_mapEquiv]
  rw [a.entropy_parity_split b, ht]
  ring

/-- Entropy gained by combining the two independent observations of one sign. -/
noncomputable def variableGain (a : BinaryObservation Y) (b : BinaryObservation Z) : ℝ :=
  a.entropy - (a.variableNode b).entropy

/-- The variable gain is the parity-side gap on symmetric output laws. -/
theorem variableGain_eq_check_entropyGap (a : BinaryObservation Y) (b : BinaryObservation Z)
    (hb : b.IsOutputSymmetric) :
    a.variableGain b = (a.check b).entropy - b.entropy := by
  unfold variableGain
  linarith only [a.entropy_duality b hb]

/-- The series in Lemma 3 for the actual variable-node gain. -/
theorem hasSum_variableGain (a : BinaryObservation Y) (b : BinaryObservation Z)
    (hb : b.IsOutputSymmetric) :
    HasSum (fun n : ℕ => entropyCoefficient n * (1 - a.moment (n + 1)) * b.moment (n + 1))
      (a.variableGain b) := by
  rw [a.variableGain_eq_check_entropyGap b hb]
  exact a.hasSum_check_entropyGap b

/-- The first term of the entropy series is a lower bound on the actual gain. -/
theorem variableGain_ge_firstMoment (a : BinaryObservation Y) (b : BinaryObservation Z)
    (hb : b.IsOutputSymmetric) :
    entropyCoefficient 0 * (1 - a.moment 1) * b.moment 1 ≤ a.variableGain b := by
  rw [a.variableGain_eq_check_entropyGap b hb]
  exact a.check_entropyGap_ge_firstMoment b

theorem variableGain_nonneg (a : BinaryObservation Y) (b : BinaryObservation Z)
    (hb : b.IsOutputSymmetric) : 0 ≤ a.variableGain b :=
  (mul_nonneg (mul_nonneg (entropyCoefficient_nonneg 0) (sub_nonneg.mpr (a.moment_le_one 1)))
    (b.moment_nonneg 1)).trans (a.variableGain_ge_firstMoment b hb)

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation
