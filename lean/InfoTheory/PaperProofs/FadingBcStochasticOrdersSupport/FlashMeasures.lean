import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FlashLikelihood
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.LessNoisy
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Transport
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.InformationTransport

/-! The actual Gaussian output measures in the binary flash probe. -/

open MeasureTheory ProbabilityTheory InformationTheory Set
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw (llr_chain llr_withDensity)
open scoped NNReal ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

noncomputable def binaryGaussianOutput (m ε : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - ε) • halfNormal + ENNReal.ofReal ε • gaussianReal m (1/2)

private noncomputable def mixturePdf (m ε y : ℝ) : ℝ :=
  (1 - ε) * gaussianPDFReal 0 (1/2) y + ε * gaussianPDFReal m (1/2) y

private theorem mixturePdf_pos (m ε y : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    0 < mixturePdf m ε y :=
  add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr hε1) (gaussianPDFReal_pos _ _ _ (by norm_num)))
    (mul_nonneg hε0 (gaussianPDFReal_nonneg _ _ _))

private theorem withDensity_mixturePdf (m ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    binaryGaussianOutput m ε = volume.withDensity (fun y => ENNReal.ofReal (mixturePdf m ε y)) := by
  have hv : (1/2 : ℝ≥0) ≠ 0 := by norm_num
  have hm : Measurable (ENNReal.ofReal ε • gaussianPDF m (1/2)) := by
    change Measurable (fun y => ENNReal.ofReal ε * gaussianPDF m (1/2) y)
    exact measurable_const.mul (measurable_gaussianPDF _ _)
  unfold binaryGaussianOutput halfNormal
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_smul _ (measurable_gaussianPDF _ _),
    ← withDensity_smul _ (measurable_gaussianPDF _ _),
    ← withDensity_add_right _ hm]
  congr 1
  funext y
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hε1.le), ← ENNReal.ofReal_mul hε0,
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hε1.le) (gaussianPDFReal_nonneg _ _ _))
      (mul_nonneg hε0 (gaussianPDFReal_nonneg _ _ _))]
  rfl

private theorem binaryGaussianOutput_probability (m ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsProbabilityMeasure (binaryGaussianOutput m ε) := by
  constructor
  simp only [binaryGaussianOutput, add_apply, smul_apply,
    measure_univ, smul_eq_mul, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hε1.le) hε0]
  simp

private theorem halfGaussian_rowLLR (m y : ℝ) :
    gaussianPDFReal m (1/2) y =
      gaussianPDFReal 0 (1/2) y * Real.exp (2*m*y - m^2) := by
  simp only [gaussianPDFReal_def, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, sub_zero]
  simp only [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem gaussianRow_ac_binaryGaussianOutput (b m ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) : gaussianReal b (1/2) ≪ binaryGaussianOutput m ε := by
  have hv : (1/2 : ℝ≥0) ≠ 0 := by norm_num
  rw [withDensity_mixturePdf m ε hε0 hε1]
  refine (gaussianReal_absolutelyContinuous b hv).trans ?_
  apply Measure.AbsolutelyContinuous.mk
  intro t ht hz
  have hq : Measurable (fun y => ENNReal.ofReal (mixturePdf m ε y)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_gaussianPDFReal 0 (1/2)).const_mul (1-ε)).add
        ((measurable_gaussianPDFReal m (1/2)).const_mul ε))
  rw [withDensity_apply _ ht, lintegral_eq_zero_iff hq] at hz
  have he := hz.mono fun y hy =>
    (ENNReal.ofReal_pos.mpr (mixturePdf_pos m ε y hε0 hε1)).ne' hy
  simpa [ae_iff] using (ae_restrict_iff' ht).mp he

private theorem mixtureLLR (b m ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    llr (gaussianReal b (1/2)) (binaryGaussianOutput m ε) =ᵐ[gaussianReal b (1/2)]
      fun y => Real.log (gaussianPDFReal b (1/2) y) - Real.log (mixturePdf m ε y) := by
  have hv : (1/2 : ℝ≥0) ≠ 0 := by norm_num
  let Q := binaryGaussianOutput m ε
  let P := gaussianReal b (1/2)
  let q := fun y => ENNReal.ofReal (mixturePdf m ε y)
  have hQ : Q = volume.withDensity q := withDensity_mixturePdf m ε hε0 hε1
  have hq : Measurable q := ENNReal.measurable_ofReal.comp
    ((measurable_gaussianPDFReal 0 (1/2)).const_mul (1-ε) |>.add
      ((measurable_gaussianPDFReal m (1/2)).const_mul ε))
  have hback : Q ≪ volume := hQ ▸ withDensity_absolutelyContinuous _ _
  have hvP : P ≪ volume := gaussianReal_absolutelyContinuous b hv
  have hac : P ≪ Q := gaussianRow_ac_binaryGaussianOutput b m ε hε0 hε1
  let : IsProbabilityMeasure Q := binaryGaussianOutput_probability m ε hε0 hε1
  have hqlog : llr Q volume =ᵐ[P] fun y => Real.log (mixturePdf m ε y) := by
    rw [hQ]
    filter_upwards [hvP (llr_withDensity volume hq)] with y hy
    rwa [ENNReal.toReal_ofReal (mixturePdf_pos m ε y hε0 hε1).le] at hy
  have hplog : llr P volume =ᵐ[P] fun y => Real.log (gaussianPDFReal b (1/2) y) := by
    have he : P = volume.withDensity (gaussianPDF b (1/2)) := gaussianReal_of_var_ne_zero b hv
    rw [he]
    filter_upwards [withDensity_absolutelyContinuous volume (gaussianPDF b (1/2))
      (llr_withDensity volume (measurable_gaussianPDF b (1/2)))] with y hy
    rwa [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] at hy
  filter_upwards [llr_chain P Q volume hac hback, hqlog, hplog] with y h₁ h₂ h₃
  rw [Pi.add_apply, h₂, h₃] at h₁
  linarith

/-- The logarithm of a convex combination of `1` and `exp t` lies between
`min 0 t` and `max 0 t`. -/
private theorem abs_log_exp_mixture_le (t ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    |Real.log (1 - ε + ε * Real.exp t)| ≤ |t| := by
  have dlo : Real.exp (-|t|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have dhi : 1 ≤ Real.exp |t| := Real.one_le_exp_iff.mpr (abs_nonneg _)
  have elo : Real.exp (-|t|) ≤ Real.exp t := Real.exp_le_exp.mpr (neg_abs_le _)
  have ehi : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.mpr (le_abs_self _)
  have hlo : Real.exp (-|t|) ≤ 1 - ε + ε * Real.exp t := by
    have h := add_le_add (mul_le_mul_of_nonneg_left dlo (sub_nonneg.mpr hε1))
      (mul_le_mul_of_nonneg_left elo hε0)
    linarith
  have hhi : 1 - ε + ε * Real.exp t ≤ Real.exp |t| := by
    have h := add_le_add (mul_le_mul_of_nonneg_left dhi (sub_nonneg.mpr hε1))
      (mul_le_mul_of_nonneg_left ehi hε0)
    linarith
  rw [abs_le]
  constructor
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlo
  · simpa only [Real.log_exp] using Real.log_le_log ((Real.exp_pos _).trans_le hlo) hhi

private noncomputable def shiftLog (m y : ℝ) : ℝ := 2*m*y - m^2

private noncomputable def mixtureLog (m ε y : ℝ) : ℝ :=
  Real.log (1 - ε + ε * Real.exp (shiftLog m y))

private theorem binaryGaussian_llr_ae (m ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (rare : Bool) :
    let P := gaussianReal (if rare then m else 0) (1/2)
    llr P (binaryGaussianOutput m ε) =ᵐ[P] fun y =>
      (if rare then shiftLog m y else 0) - mixtureLog m ε y := by
  dsimp only
  have hm (y : ℝ) : Real.log (mixturePdf m ε y) =
      Real.log (gaussianPDFReal 0 (1/2) y) + mixtureLog m ε y := by
    have hp : 0 < gaussianPDFReal 0 (1/2) y := gaussianPDFReal_pos _ _ _ (by norm_num)
    have hn : 0 < 1 - ε + ε * Real.exp (shiftLog m y) :=
      add_pos_of_pos_of_nonneg (sub_pos.mpr hε1) (mul_nonneg hε0 (Real.exp_nonneg _))
    unfold mixturePdf mixtureLog
    rw [halfGaussian_rowLLR m y, show (1 - ε) * gaussianPDFReal 0 (1/2) y +
        ε * (gaussianPDFReal 0 (1/2) y * Real.exp (2*m*y - m^2)) =
        gaussianPDFReal 0 (1/2) y * (1 - ε + ε * Real.exp (shiftLog m y)) by
          unfold shiftLog; ring]
    exact Real.log_mul hp.ne' hn.ne'
  filter_upwards [mixtureLLR (if rare then m else 0) m ε hε0 hε1] with y hy
  rw [hy, hm]
  cases rare
  · simp
  · simp only [ite_true]
    rw [halfGaussian_rowLLR m y, Real.log_mul (gaussianPDFReal_pos _ _ _ (by norm_num)).ne'
      (Real.exp_ne_zero _), Real.log_exp]
    unfold shiftLog
    ring

private theorem integrable_flashKernelLog (m ε b : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (rare : Bool) : Integrable (fun y => (if rare then shiftLog m y else 0) - mixtureLog m ε y)
      (gaussianReal b (1/2)) := by
  have hid : Integrable (fun y : ℝ => y) (gaussianReal b (1/2)) := by
    exact (memLp_id_gaussianReal' (μ := b) (v := 1/2) 1 (by simp)).integrable le_rfl
  have hlinear : Integrable (shiftLog m) (gaussianReal b (1/2)) :=
    (hid.const_mul (2*m)).sub (integrable_const (m^2))
  have hlog : Integrable (mixtureLog m ε) (gaussianReal b (1/2)) := by
    refine hlinear.norm.mono' ?_ (.of_forall fun y => ?_)
    · exact (Real.measurable_log.comp (by unfold shiftLog; fun_prop)).aestronglyMeasurable
    · simpa only [Real.norm_eq_abs, mixtureLog] using abs_log_exp_mixture_le (shiftLog m y) ε hε0 hε1
  cases rare
  · simpa using hlog.neg
  · simpa only [ite_true, Pi.sub_def] using hlinear.sub hlog

theorem binaryGaussian_row_kl_ne_top (m ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (rare : Bool) : klDiv (gaussianReal (if rare then m else 0) (1/2))
      (binaryGaussianOutput m ε) ≠ ∞ := by
  apply klDiv_ne_top (gaussianRow_ac_binaryGaussianOutput _ m ε hε0 hε1)
  exact (integrable_flashKernelLog m ε _ hε0 hε1.le rare).congr
    (binaryGaussian_llr_ae m ε hε0 hε1 rare).symm

/-- The two real Gaussian row divergences have the claimed likelihood formulas. -/
theorem binaryGaussian_row_kl (m ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (rare : Bool) :
    let P := gaussianReal (if rare then m else 0) (1/2)
    (klDiv P (binaryGaussianOutput m ε)).toReal =
      ∫ y, (if rare then shiftLog m y else 0) - mixtureLog m ε y ∂P := by
  dsimp only
  let : IsProbabilityMeasure (binaryGaussianOutput m ε) :=
    binaryGaussianOutput_probability m ε hε0 hε1
  rw [toReal_klDiv_of_measure_eq (gaussianRow_ac_binaryGaussianOutput _ m ε hε0 hε1) (by simp)]
  exact integral_congr_ae (binaryGaussian_llr_ae m ε hε0 hε1 rare)

/-- The binary input law with mass `ε` on the rare symbol. -/
noncomputable def flashBinaryLaw (ε : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - ε) • Measure.dirac false + ENNReal.ofReal ε • Measure.dirac true

theorem flashBinaryLaw_probability (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsProbabilityMeasure (flashBinaryLaw ε) := by
  constructor
  simp [flashBinaryLaw, add_apply, smul_apply, ← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0]

theorem flashBinaryLaw_lintegral (ε : ℝ) (f : Bool → ℝ≥0∞) :
    (∫⁻ b, f b ∂flashBinaryLaw ε) = ENNReal.ofReal (1 - ε) * f false + ENNReal.ofReal ε * f true := by
  simp only [flashBinaryLaw, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, lintegral_dirac]

noncomputable def flashOutput {Y : Type*} [MeasurableSpace Y] (ε : ℝ) (κ : Kernel Bool Y) :
    Measure Y := ENNReal.ofReal (1 - ε) • κ false + ENNReal.ofReal ε • κ true

/-- For arbitrary binary-input Markov kernels, the joint auxiliary information is
the weighted sum of the two actual row divergences to the output mixture. -/
theorem flashBinary_jointInformation {Y : Type*} [MeasurableSpace Y] (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (κ : Kernel Bool Y) [IsMarkovKernel κ] :
    jointInformation (flashBinaryLaw ε ⊗ₘ κ) =
      ENNReal.ofReal (1 - ε) * klDiv (κ false) (flashOutput ε κ) +
        ENNReal.ofReal ε * klDiv (κ true) (flashOutput ε κ) := by
  let : IsProbabilityMeasure (flashBinaryLaw ε) := flashBinaryLaw_probability ε hε0 hε1
  have hsnd : (flashBinaryLaw ε ⊗ₘ κ).snd = flashOutput ε κ := by
    ext t ht
    rw [Measure.snd_compProd, Measure.bind_apply ht κ.aemeasurable, flashBinaryLaw_lintegral]
    simp [flashOutput, add_apply, smul_apply]
  let : IsProbabilityMeasure (flashOutput ε κ) := hsnd ▸ inferInstance
  rw [jointInformation, Measure.fst_compProd, hsnd, ← Measure.compProd_const,
    GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral,
    flashBinaryLaw_lintegral, Kernel.const_apply, Kernel.const_apply]

/-- Real observation of a binary signal with offset `m` in noise `N(0,1/2)`. -/
noncomputable def binaryGaussianKernel (m : ℝ) : Kernel Bool ℝ :=
  Kernel.ofFunOfCountable fun b => gaussianReal (if b then m else 0) (1/2)

instance (m : ℝ) : IsMarkovKernel (binaryGaussianKernel m) :=
  ⟨fun b => inferInstanceAs (IsProbabilityMeasure (gaussianReal (if b then m else 0) (1/2)))⟩

/-- Exact weighted relative entropy expression for the real binary Gaussian channel. -/
theorem binaryGaussian_jointInformation (m ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (jointInformation (flashBinaryLaw ε ⊗ₘ binaryGaussianKernel m)).toReal =
      (1 - ε) * (klDiv halfNormal (binaryGaussianOutput m ε)).toReal +
        ε * (klDiv (gaussianReal m (1/2)) (binaryGaussianOutput m ε)).toReal := by
  rw [flashBinary_jointInformation ε hε0 hε1.le]
  change (ENNReal.ofReal (1 - ε) * klDiv halfNormal (binaryGaussianOutput m ε) +
    ENNReal.ofReal ε * klDiv (gaussianReal m (1/2)) (binaryGaussianOutput m ε)).toReal = _
  have h0 : klDiv halfNormal (binaryGaussianOutput m ε) ≠ ∞ := by
    simpa [halfNormal] using binaryGaussian_row_kl_ne_top m ε hε0 hε1 false
  have h1 : klDiv (gaussianReal m (1/2)) (binaryGaussianOutput m ε) ≠ ∞ := by
    simpa using binaryGaussian_row_kl_ne_top m ε hε0 hε1 true
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h0)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1.le),
    ENNReal.toReal_ofReal hε0]

theorem binaryGaussian_jointInformation_ne_top (m ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    jointInformation (flashBinaryLaw ε ⊗ₘ binaryGaussianKernel m) ≠ ∞ := by
  rw [flashBinary_jointInformation ε hε0 hε1.le]
  apply ENNReal.add_ne_top.mpr
  exact ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (binaryGaussian_row_kl_ne_top m ε hε0 hε1 false),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (binaryGaussian_row_kl_ne_top m ε hε0 hε1 true)⟩

private theorem binaryGaussian_rare_divergence_le (m ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (klDiv (gaussianReal m (1/2)) (binaryGaussianOutput m ε)).toReal ≤ -Real.log ε := by
  have hr : (klDiv (gaussianReal m (1/2)) (binaryGaussianOutput m ε)).toReal =
      ∫ y, shiftLog m y - mixtureLog m ε y ∂gaussianReal m (1/2) := by
    simpa using binaryGaussian_row_kl m ε hε0.le hε1 true
  rw [hr]
  have hi : Integrable (fun y => shiftLog m y - mixtureLog m ε y) (gaussianReal m (1/2)) := by
    simpa using integrable_flashKernelLog m ε m hε0.le hε1.le true
  have hp (y : ℝ) : shiftLog m y - mixtureLog m ε y ≤ -Real.log ε := by
    have hx : 0 < Real.exp (shiftLog m y) := Real.exp_pos _
    have hh := Real.log_le_log (mul_pos hε0 hx) <|
      le_add_of_nonneg_left (a := ε * Real.exp (shiftLog m y)) (sub_nonneg.mpr hε1.le)
    rw [Real.log_mul hε0.ne' hx.ne', Real.log_exp] at hh
    unfold mixtureLog
    linarith
  simpa using integral_mono hi (integrable_const (-Real.log ε)) hp

/-- Exact identification of the manuscript's normalized likelihood integrals
with joint mutual information of the real binary Gaussian channel. -/
theorem flashGaussian_realInformation_eq (a Δ s : ℝ) (hs : 0 ≤ s)
    (hε : Real.exp (-a * Δ^2) ≤ 1 / 2) :
    (jointInformation (flashBinaryLaw (Real.exp (-a * Δ^2)) ⊗ₘ
      binaryGaussianKernel (Real.sqrt s * Δ))).toReal = flashGaussianLogIntegrals a Δ s := by
  let ε := Real.exp (-a * Δ^2)
  let m := Real.sqrt s * Δ
  have hε0 : 0 ≤ ε := Real.exp_nonneg _
  have hε1 : ε < 1 := hε.trans_lt (by norm_num)
  change (jointInformation (flashBinaryLaw ε ⊗ₘ binaryGaussianKernel m)).toReal = _
  rw [binaryGaussian_jointInformation m ε hε0 hε1]
  have hc : (klDiv halfNormal (binaryGaussianOutput m ε)).toReal =
      ∫ y, -mixtureLog m ε y ∂halfNormal := by
    simpa [halfNormal] using binaryGaussian_row_kl m ε hε0 hε1 false
  have hr : (klDiv (gaussianReal m (1/2)) (binaryGaussianOutput m ε)).toReal =
      ∫ y, shiftLog m y - mixtureLog m ε y ∂gaussianReal m (1/2) := by
    simpa using binaryGaussian_row_kl m ε hε0 hε1 true
  have hm : halfNormal.map (m + ·) = gaussianReal m (1/2) := by
    rw [halfNormal, gaussianReal_map_const_add, zero_add]
  rw [← hm, integral_map_of_stronglyMeasurable (by fun_prop)] at hr
  swap
  · refine Measurable.stronglyMeasurable ?_
    exact (show Measurable (shiftLog m) by unfold shiftLog; fun_prop).sub
      (Real.measurable_log.comp (by unfold shiftLog; fun_prop))
  rw [hm] at hr
  rw [hc, hr, flashGaussianLogIntegrals, add_comm]
  congr 1
  · congr 1
    apply integral_congr_ae
    filter_upwards with z
    have hshift : shiftLog m (m + z) = s * Δ^2 + 2 * Real.sqrt s * Δ * z := by
      have hm2 : m^2 = s * Δ^2 := by dsimp [m]; rw [mul_pow, Real.sq_sqrt hs]
      calc
        _ = m^2 + 2*m*z := by unfold shiftLog; ring
        _ = _ := by rw [hm2]; dsimp [m]; ring
    rw [mixtureLog, hshift, show ε * Real.exp (s * Δ^2 + 2 * Real.sqrt s * Δ * z) =
        Real.exp ((s * Δ^2 + 2 * Real.sqrt s * Δ * z) - a * Δ^2) by
      rw [show ε = Real.exp (-a * Δ^2) from rfl, ← Real.exp_add]; congr 1; ring]

/-- A moment-free bound on the normalized information of the binary flash
probe, uniform in the squared gain. -/
theorem flashGaussianLogIntegrals_uniform (a Δ s : ℝ) (hΔ : 1 ≤ Δ) (hs : 0 ≤ s)
    (hε : Real.exp (-a * Δ^2) ≤ 1 / 2) :
    0 ≤ flashGaussianLogIntegrals a Δ s / (Δ^2 * Real.exp (-a * Δ^2)) ∧
      flashGaussianLogIntegrals a Δ s / (Δ^2 * Real.exp (-a * Δ^2)) ≤ a + 1 := by
  let ε := Real.exp (-a * Δ^2)
  let m := Real.sqrt s * Δ
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε < 1 := hε.trans_lt (by norm_num)
  have hΔpos : 0 < Δ := zero_lt_one.trans_le hΔ
  have hd : 0 < Δ^2 * ε := mul_pos (sq_pos_of_ne_zero hΔpos.ne') hε0
  rw [← flashGaussian_realInformation_eq a Δ s hs hε]
  refine ⟨div_nonneg ENNReal.toReal_nonneg hd.le, (div_le_iff₀ hd).mpr ?_⟩
  change (jointInformation (flashBinaryLaw ε ⊗ₘ binaryGaussianKernel m)).toReal ≤ _
  rw [binaryGaussian_jointInformation m ε hε0.le hε1]
  have hc : (klDiv halfNormal (binaryGaussianOutput m ε)).toReal =
      ∫ y, -mixtureLog m ε y ∂halfNormal := by
    simpa [halfNormal] using binaryGaussian_row_kl m ε hε0.le hε1 false
  rw [hc]
  have hC : (1 - ε) * (∫ y, -mixtureLog m ε y ∂halfNormal) ≤ ε :=
    (flashGaussian_commonLogRatio m ε hε0.le hε).2
  have hR := mul_le_mul_of_nonneg_left (binaryGaussian_rare_divergence_le m ε hε0 hε1) hε0.le
  have helog : -Real.log ε = a * Δ^2 := by simp [ε]
  rw [helog] at hR
  have hΔ2 : 1 ≤ Δ^2 := by nlinarith
  have hεΔ := mul_le_mul_of_nonneg_right hΔ2 hε0.le
  nlinarith [add_le_add hC hR]

end InfoTheory.PaperProofs.FadingBcStochasticOrders
