import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SmoothWitnesses
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SignedRadius
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Real-line spectra obtained from the controlled planar regularization. -/

open Filter MeasureTheory Real Set VectorMeasure
open scoped ContDiff ENNReal NNReal Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private theorem finite_signed_variation {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X) :
    IsFiniteMeasure σ.variation :=
  σ.totalVariation_eq_variation ▸ inferInstanceAs (IsFiniteMeasure σ.totalVariation)

private theorem bounded_signed_integrable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (σ : SignedMeasure X) {f : X → E} {K : ℝ} (hf : AEStronglyMeasurable f σ.variation)
    (hK : ∀ x, ‖f x‖ ≤ K) : σ.Integrable f := by
  have hfin := finite_signed_variation σ
  exact (integrable_const K).mono' hf (Eventually.of_forall hK)

private theorem signed_integral_jordan {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : SignedMeasure X) (f : X → E) {K : ℝ} (hf : StronglyMeasurable f) (hK : ∀ x, ‖f x‖ ≤ K) :
    (∫ᵛ x, f x ∂<•σ) =
      (∫ x, f x ∂σ.toJordanDecomposition.posPart) -
        ∫ x, f x ∂σ.toJordanDecomposition.negPart := by
  let μ := σ.toJordanDecomposition.posPart
  let ν := σ.toJordanDecomposition.negPart
  have hm : μ.toSignedMeasure.Integrable f := bounded_signed_integrable _ hf.aestronglyMeasurable hK
  have hn : ν.toSignedMeasure.Integrable f := bounded_signed_integrable _ hf.aestronglyMeasurable hK
  change (∫ᵛ x, f x ∂<•σ) = (∫ x, f x ∂μ)-(∫ x, f x ∂ν)
  rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition σ]
  change (∫ᵛ x, f x ∂<•(μ.toSignedMeasure-ν.toSignedMeasure)) = _
  rw [VectorMeasure.integral_sub_vectorMeasure hm hn,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]

private theorem signed_integral_complex_re {X : Type*} [MeasurableSpace X]
    (σ : SignedMeasure X) (f : X → ℂ) {K : ℝ} (hf : StronglyMeasurable f) (hK : ∀ x, ‖f x‖ ≤ K) :
    (∫ᵛ x, f x ∂<•σ).re = ∫ᵛ x, (f x).re ∂<•σ := by
  have hl (μ : Measure X) [IsFiniteMeasure μ] :
      (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ := by
    have hi : Integrable f μ :=
      (integrable_const K).mono' hf.aestronglyMeasurable (Eventually.of_forall hK)
    exact (integral_re hi).symm
  rw [signed_integral_jordan σ f hf hK, Complex.sub_re,
    signed_integral_jordan σ (fun x => (f x).re) (Complex.continuous_re.comp_stronglyMeasurable hf)
      (fun x => by rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm (f x)).trans (hK x)),
    hl,hl]

private theorem signed_integral_complex_im {X : Type*} [MeasurableSpace X]
    (σ : SignedMeasure X) (f : X → ℂ) {K : ℝ} (hf : StronglyMeasurable f) (hK : ∀ x, ‖f x‖ ≤ K) :
    (∫ᵛ x, f x ∂<•σ).im = ∫ᵛ x, (f x).im ∂<•σ := by
  have hl (μ : Measure X) [IsFiniteMeasure μ] :
      (∫ x, f x ∂μ).im = ∫ x, (f x).im ∂μ := by
    have hi : Integrable f μ :=
      (integrable_const K).mono' hf.aestronglyMeasurable (Eventually.of_forall hK)
    exact (integral_im hi).symm
  rw [signed_integral_jordan σ f hf hK, Complex.sub_im,
    signed_integral_jordan σ (fun x => (f x).im) (Complex.continuous_im.comp_stronglyMeasurable hf)
      (fun x => by rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm (f x)).trans (hK x)),
    hl,hl]

private theorem realSigned_sin_zero (ν : SignedMeasure ℝ) (heven : ν.map (fun r => -r) = ν) (s : ℝ) :
    (∫ᵛ r, sin (s*r) ∂<•ν) = 0 := by
  let f (r : ℝ) := sin (s*r)
  have hf : Continuous f := by unfold f; fun_prop
  have hBound (r : ℝ) : ‖f (-r)‖ ≤ 1 := by
    simp only [f,Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  have hi := bounded_signed_integrable ν (f := fun r => f (-r))
    (hf.comp continuous_neg).aestronglyMeasurable hBound
  have hm : Measurable (fun r : ℝ => -r) := measurable_neg
  have hh : (∫ᵛ r, f r ∂<•ν.map (fun r => -r)) = ∫ᵛ r, f (-r) ∂<•ν :=
    VectorMeasure.integral_map hm hf.aestronglyMeasurable hi
  rw [heven] at hh
  have hodd (r : ℝ) : f (-r) = -f r := by simp [f]
  simp_rw [hodd,VectorMeasure.integral_fun_neg] at hh
  change (∫ᵛ r, f r ∂<•ν) = 0
  linarith only [hh]

/-- The actual signed real-axis embedding has the original even cosine spectrum
in the real coordinate of the planar frequency. -/
theorem planarWitnessFourier_realAxis (ν : SignedMeasure ℝ)
    (heven : ν.map (fun r => -r) = ν) (ξ : ℂ) :
    planarWitnessFourier (ν.map Complex.ofReal) ξ = (realSignedCosineTransform ν ξ.re : ℂ) := by
  unfold planarWitnessFourier
  let f := radialWitnessFourierPhase ξ
  have hf : Continuous f := by unfold f radialWitnessFourierPhase; fun_prop
  have hfin (r : ℝ) : ‖f (r : ℂ)‖ ≤ 1 := by
    unfold f radialWitnessFourierPhase
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [VectorMeasure.integral_map Complex.continuous_ofReal.measurable hf.aestronglyMeasurable
    (bounded_signed_integrable ν (hf.comp Complex.continuous_ofReal).aestronglyMeasurable hfin)]
  let g (r : ℝ) := f (r : ℂ)
  have hg : Continuous g := hf.comp Complex.continuous_ofReal
  change (∫ᵛ r, g r ∂<•ν) = _
  have he (r : ℝ) : g r = Complex.exp ((-(ξ.re*r) : ℝ)*Complex.I) := by
    unfold g f radialWitnessFourierPhase
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero,sub_zero]
  apply Complex.ext
  · rw [signed_integral_complex_re ν g hg.stronglyMeasurable hfin, Complex.ofReal_re]
    simp_rw [he,Complex.exp_ofReal_mul_I_re,Real.cos_neg,realSignedCosineTransform]
  · rw [signed_integral_complex_im ν g hg.stronglyMeasurable hfin, Complex.ofReal_im]
    simp_rw [he,Complex.exp_ofReal_mul_I_im,Real.sin_neg, VectorMeasure.integral_fun_neg,
      realSigned_sin_zero ν heven ξ.re, neg_zero]

private noncomputable def projectedSquare (z : ℂ) : ℝ≥0 := entropyRadiusSquared z.re

private theorem projectedSquare_continuous : Continuous projectedSquare := by
  unfold projectedSquare entropyRadiusSquared
  exact ((Complex.continuous_re.pow 2).div_const 4).subtype_mk _

/-- The symmetrized real projection of a planar signed witness. -/
noncomputable def evenRealProjection (σ : SignedMeasure ℂ) : SignedMeasure ℝ :=
  signedRadiusMeasure (σ.map projectedSquare)

theorem evenRealProjection_even (σ : SignedMeasure ℂ) :
    (evenRealProjection σ).map (fun r => -r) = evenRealProjection σ :=
  signedRadiusMeasure_even (σ.map projectedSquare)

theorem evenRealProjection_variation (σ : SignedMeasure ℂ) :
    (evenRealProjection σ).totalVariation univ ≤ σ.totalVariation univ := by
  unfold evenRealProjection
  rw [signedRadiusMeasure_totalVariation]
  have h := (VectorMeasure.variation_map_le (μ := σ) (φ := projectedSquare)) univ
  simpa only [← SignedMeasure.totalVariation_eq_variation,
    Measure.map_apply projectedSquare_continuous.measurable MeasurableSet.univ, preimage_univ] using h

/-- The exact moment bound for the even real-plane projection. -/
theorem evenRealProjection_secondMoment (σ : SignedMeasure ℂ)
    (hi : Integrable (fun z : ℂ => ‖z‖^2) σ.totalVariation) :
    Integrable (fun r : ℝ => r^2) (evenRealProjection σ).totalVariation ∧
      (∫ r : ℝ, r^2 ∂(evenRealProjection σ).totalVariation) ≤
        ∫ z : ℂ, ‖z‖^2 ∂σ.totalVariation := by
  have hav (z : ℂ) : 0 ≤ ((projectedSquare z : ℝ≥0) : ℝ) := (projectedSquare z).property
  have hbound (z : ℂ) : ((projectedSquare z : ℝ≥0) : ℝ) ≤ ‖z‖^2/4 := by
    change z.re^2/4 ≤ ‖z‖^2/4
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have h := Complex.abs_re_le_norm z
    exact sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg z)] using h)
  have hM : Integrable (fun z => ((projectedSquare z : ℝ≥0) : ℝ)) σ.totalVariation := by
    apply (hi.div_const 4).mono' (NNReal.continuous_coe.comp projectedSquare_continuous).aestronglyMeasurable
    filter_upwards with z
    change ‖((projectedSquare z : ℝ≥0) : ℝ)‖ ≤ ‖z‖^2/4
    rw [Real.norm_of_nonneg (hav z)]
    exact hbound z
  have hmap : Integrable (fun y : ℝ≥0 => (y : ℝ))
      (Measure.map projectedSquare σ.totalVariation) :=
    (integrable_map_measure NNReal.continuous_coe.aestronglyMeasurable
      projectedSquare_continuous.measurable.aemeasurable).2 hM
  have hvar : SignedMeasure.totalVariation (σ.map projectedSquare) ≤
      Measure.map projectedSquare σ.totalVariation := by
    simp only [SignedMeasure.totalVariation_eq_variation]
    exact VectorMeasure.variation_map_le
  have hproj := hmap.mono_measure hvar
  change Integrable (fun r : ℝ => r^2) (signedRadiusMeasure (σ.map projectedSquare)).totalVariation ∧ _
  refine ⟨(signedRadiusMeasure_integrable_sq_iff _).2 hproj, ?_⟩
  have hmon := integral_mono_measure hvar
    (Eventually.of_forall (fun y : ℝ≥0 => y.property)) hmap
  have hmap_eq : (∫ y : ℝ≥0, (y : ℝ) ∂Measure.map projectedSquare σ.totalVariation) =
      ∫ z, ((projectedSquare z : ℝ≥0) : ℝ) ∂σ.totalVariation :=
    integral_map_of_stronglyMeasurable projectedSquare_continuous.measurable
      NNReal.continuous_coe.stronglyMeasurable
  have hmon' := hmon.trans_eq hmap_eq
  have hM' : (∫ z, ((projectedSquare z : ℝ≥0) : ℝ) ∂σ.totalVariation) ≤
      (∫ z : ℂ, ‖z‖^2 ∂σ.totalVariation)/4 :=
    (integral_mono hM (hi.div_const (4 : ℝ)) hbound).trans_eq
      (integral_div (μ := σ.totalVariation) 4 (fun z : ℂ => ‖z‖^2))
  change (∫ r : ℝ, r^2 ∂(signedRadiusMeasure (σ.map projectedSquare)).totalVariation) ≤ _
  rw [signedRadiusMeasure_sq_moment]
  exact (mul_comm (4 : ℝ) _).le.trans ((le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp
    (hmon'.trans hM'))

/-- Its actual cosine transform is the real part of the planar Fourier transform on the axis. -/
theorem evenRealProjection_cosine (σ : SignedMeasure ℂ) (s : ℝ) :
    realSignedCosineTransform (evenRealProjection σ) s = (planarWitnessFourier σ (s : ℂ)).re := by
  let f (y : ℝ≥0) := cos (s*entropyRadius y)
  have hf : Continuous f := by unfold f entropyRadius; fun_prop
  have hfi : σ.Integrable (fun z => f (projectedSquare z)) :=
    bounded_signed_integrable _ (hf.comp projectedSquare_continuous).aestronglyMeasurable
      (fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  unfold evenRealProjection
  rw [realSignedCosineTransform_radius,signedCosineProfile_eq_integral,
    VectorMeasure.integral_map projectedSquare_continuous.measurable hf.aestronglyMeasurable hfi]
  have he (z : ℂ) : f (projectedSquare z) = cos (s*z.re) := by
    have h : 2*Real.sqrt (z.re^2/4) = |z.re| := by
      rw [Real.sqrt_div (sq_nonneg z.re),Real.sqrt_sq_eq_abs,show Real.sqrt 4 = 2 by norm_num]
      ring
    change cos (s*(2*Real.sqrt (z.re^2/4))) = _
    rw [h]
    rcases le_or_gt 0 z.re with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0,mul_neg,cos_neg]
  have hF : Continuous (radialWitnessFourierPhase (s : ℂ)) := by unfold radialWitnessFourierPhase; fun_prop
  have hFBound (z : ℂ) : ‖radialWitnessFourierPhase (s : ℂ) z‖ ≤ 1 := by
    unfold radialWitnessFourierPhase
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [planarWitnessFourier,signed_integral_complex_re σ _ hF.stronglyMeasurable hFBound]
  have hφ (z : ℂ) : (radialWitnessFourierPhase (s : ℂ) z).re = cos (s*z.re) := by
    unfold radialWitnessFourierPhase
    rw [Complex.exp_ofReal_mul_I_re,Real.cos_neg]
    simp [Complex.mul_re]
  simp_rw [he,hφ]

/-- The inverse-cube cosine pairing kernel on the whole real line. -/
noncomputable def cosineWitnessTarget (r : ℝ) : ℝ :=
  ∫ s in Ioi (1 : ℝ), cos (s*r)*s ^ (-(3 : ℝ))

theorem cosineWitnessTarget_continuous : Continuous cosineWitnessTarget := by
  apply continuous_iff_continuousAt.2
  intro x
  let μ : Measure ℝ := volume.restrict (Ioi 1)
  have hI : Integrable (fun s : ℝ => s ^ (-(3 : ℝ))) μ :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hmeas (r : ℝ) : AEStronglyMeasurable (fun s => cos (s*r)*s ^ (-(3 : ℝ))) μ :=
    ((by fun_prop : Continuous (fun s : ℝ => cos (s*r))).aestronglyMeasurable).mul hI.aestronglyMeasurable
  unfold ContinuousAt cosineWitnessTarget
  refine tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun s => s ^ (-(3 : ℝ)))
    (Eventually.of_forall hmeas) (Eventually.of_forall fun r => ?_) hI ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hp : 0 ≤ s ^ (-(3 : ℝ)) := Real.rpow_nonneg (zero_lt_one.trans hs).le _
    rw [norm_mul,Real.norm_eq_abs (cos _),Real.norm_of_nonneg hp]
    exact mul_le_of_le_one_left hp (abs_cos_le_one _)
  · exact Eventually.of_forall (fun s => ((by fun_prop :
      Continuous (fun r : ℝ => cos (s*r)*s ^ (-(3 : ℝ)))).continuousAt.tendsto))

theorem cosineWitnessTarget_abs_le_half (r : ℝ) : |cosineWitnessTarget r| ≤ 1/2 := by
  unfold cosineWitnessTarget
  rw [← Real.norm_eq_abs]
  have hI : IntegrableOn (fun s : ℝ => s ^ (-(3 : ℝ))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  apply (norm_integral_le_of_norm_le hI ?_).trans_eq (by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one]; norm_num)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hp : 0 ≤ s ^ (-(3 : ℝ)) := Real.rpow_nonneg (zero_lt_one.trans hs).le _
  rw [norm_mul,Real.norm_eq_abs (cos _),Real.norm_of_nonneg hp]
  exact mul_le_of_le_one_left hp (abs_cos_le_one _)

theorem cosineWitnessTarget_even : Function.Even cosineWitnessTarget := by
  intro r
  unfold cosineWitnessTarget
  simp [mul_neg,Real.cos_neg]

private theorem cosineWitnessTarget_pairing_positive (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∫ r, cosineWitnessTarget r ∂μ) =
      ∫ s in Ioi (1 : ℝ), (∫ r, cos (s*r) ∂μ)*s ^ (-(3 : ℝ)) := by
  let γ : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
  have hw : Integrable (fun s : ℝ => s ^ (-(3 : ℝ))) γ :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => cos (p.2*p.1)*p.2 ^ (-(3 : ℝ))) (μ.prod γ) :=
    ((by fun_prop : Continuous (fun p : ℝ × ℝ => cos (p.2*p.1))).aestronglyMeasurable).mul
      (measurable_snd.pow_const (-(3 : ℝ))).aestronglyMeasurable
  have hI : Integrable (fun p : ℝ × ℝ => cos (p.2*p.1)*p.2 ^ (-(3 : ℝ))) (μ.prod γ) := by
    have hOne : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const 1
    apply (hOne.mul_prod hw).mono hmeas
    filter_upwards with p
    change ‖cos (p.2*p.1)*p.2 ^ (-(3 : ℝ))‖ ≤ ‖1*p.2 ^ (-(3 : ℝ))‖
    rw [norm_mul,one_mul,Real.norm_eq_abs (cos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)
  change (∫ r, ∫ s, cos (s*r)*s ^ (-(3 : ℝ)) ∂γ ∂μ) = _
  rw [integral_integral_swap (f := fun r s => cos (s*r)*s ^ (-(3 : ℝ))) hI]
  simp_rw [MeasureTheory.integral_mul_const]
  rfl

/-- Fubini for the actual signed cosine objective. -/
theorem cosineWitnessTarget_pairing (ν : SignedMeasure ℝ) :
    (∫ᵛ r, cosineWitnessTarget r ∂<•ν) = realCosineTail ν 1 := by
  let p := ν.toJordanDecomposition.posPart
  let n := ν.toJordanDecomposition.negPart
  have hI (μ : Measure ℝ) [IsFiniteMeasure μ] :
      IntegrableOn (fun s => (∫ r, cos (s*r) ∂μ)*s ^ (-(3 : ℝ))) (Ioi 1) := by
    let γ : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
    have hw : Integrable (fun s : ℝ => s ^ (-(3 : ℝ))) γ :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    have hc : StronglyMeasurable (fun sr : ℝ × ℝ => cos (sr.1*sr.2)) :=
      (by fun_prop : Continuous (fun sr : ℝ × ℝ => cos (sr.1*sr.2))).stronglyMeasurable
    have hm : StronglyMeasurable (fun s => ∫ r, cos (s*r) ∂μ) := hc.integral_prod_right'
    have hb (s : ℝ) : ‖∫ r, cos (s*r) ∂μ‖ ≤ μ.real univ := by
      simpa only [one_mul] using norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
        (f := fun r => cos (s*r)) (Eventually.of_forall (fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _))
    apply (hw.const_mul (μ.real univ)).mono' (hm.aestronglyMeasurable.mul hw.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1 : ℝ)) measurableSet_Ioi] with s hs
    have hp : 0 ≤ s ^ (-(3 : ℝ)) := Real.rpow_nonneg (zero_lt_one.trans hs).le _
    change ‖(∫ r, cos (s*r) ∂μ)*s ^ (-(3 : ℝ))‖ ≤ μ.real univ*s ^ (-(3 : ℝ))
    rw [norm_mul,Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (hb s) hp
  have he (s : ℝ) : realSignedCosineTransform ν s = (∫ r, cos (s*r) ∂p)-(∫ r, cos (s*r) ∂n) :=
    signed_integral_jordan ν _ (by fun_prop : Continuous (fun r => cos (s*r))).stronglyMeasurable
      (fun r => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  rw [signed_integral_jordan ν _ cosineWitnessTarget_continuous.stronglyMeasurable
    (fun r => by rw [Real.norm_eq_abs]; exact cosineWitnessTarget_abs_le_half r),
    cosineWitnessTarget_pairing_positive, cosineWitnessTarget_pairing_positive]
  unfold realCosineTail
  simp_rw [he,sub_mul]
  exact (integral_sub (hI p) (hI n)).symm

private theorem evenRealProjection_target (σ : SignedMeasure ℂ) :
    (∫ᵛ r, cosineWitnessTarget r ∂<•evenRealProjection σ) =
      ∫ᵛ z, cosineWitnessTarget z.re ∂<•σ := by
  let ν : SignedMeasure ℝ≥0 := σ.map projectedSquare
  let g := cosineWitnessTarget
  have hg := cosineWitnessTarget_continuous
  have hgb (r : ℝ) : ‖g r‖ ≤ 1/2 := by
    rw [Real.norm_eq_abs]
    exact cosineWitnessTarget_abs_le_half r
  have hrad : Continuous entropyRadius := by unfold entropyRadius; fun_prop
  have hmi (f : ℝ≥0 → ℝ) : (ν.map f).Integrable g :=
    bounded_signed_integrable _ hg.aestronglyMeasurable hgb
  have hi (f : ℝ≥0 → ℝ) (hf : Continuous f) : ν.Integrable (fun y => g (f y)) :=
    bounded_signed_integrable _ (hg.comp hf).aestronglyMeasurable (fun _ => hgb _)
  change (∫ᵛ r, g r ∂<•signedRadiusMeasure ν) = _
  rw [signedRadiusMeasure, VectorMeasure.integral_smul_vectorMeasure,
    VectorMeasure.integral_add_vectorMeasure (hmi entropyRadius) (hmi (fun y => -entropyRadius y))]
  have hneg : Continuous (fun y : ℝ≥0 => -entropyRadius y) := hrad.neg
  rw [VectorMeasure.integral_map hrad.measurable hg.aestronglyMeasurable (hi _ hrad),
    VectorMeasure.integral_map hneg.measurable hg.aestronglyMeasurable (hi _ hneg)]
  simp_rw [show ∀ r, cosineWitnessTarget (-r) = cosineWitnessTarget r from cosineWitnessTarget_even]
  rw [← two_mul, smul_eq_mul, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
  have hmi' : σ.Integrable (fun z => g (entropyRadius (projectedSquare z))) :=
    bounded_signed_integrable _ ((hg.comp hrad).comp projectedSquare_continuous).aestronglyMeasurable
      (fun _ => hgb _)
  change (∫ᵛ y, g (entropyRadius y) ∂<•σ.map projectedSquare) = _
  have hmap_eq : (∫ᵛ y, g (entropyRadius y) ∂<•σ.map projectedSquare) =
      ∫ᵛ z, g (entropyRadius (projectedSquare z)) ∂<•σ :=
    VectorMeasure.integral_map projectedSquare_continuous.measurable
      (hg.comp hrad).aestronglyMeasurable hmi'
  rw [hmap_eq]
  have he (z : ℂ) : g (entropyRadius (projectedSquare z)) = g z.re := by
    have hh : entropyRadius (projectedSquare z) = |z.re| := by
      change 2*Real.sqrt (z.re^2/4) = |z.re|
      rw [Real.sqrt_div (sq_nonneg z.re),Real.sqrt_sq_eq_abs,show Real.sqrt 4 = 2 by norm_num]
      ring
    rw [hh]
    rcases le_or_gt 0 z.re with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0,show g (-z.re) = g z.re from cosineWitnessTarget_even z.re]
  simp_rw [he]
  rfl

/-- Strict real even witnesses admit smooth compact-spectrum approximants with
the same strict budgets and arbitrary closeness in the printed objective. -/
theorem exists_smoothCosineWitness_near_strict (ν : SignedMeasure ℝ)
    (heven : ν.map (fun r => -r) = ν)
    {b : ℝ} (hb : 1 < b) (hgap : ∀ s : ℝ, |s| ≤ b → realSignedCosineTransform ν s = 0)
    (hn : ν.totalVariation univ < 1)
    (hi : Integrable (fun r : ℝ => r^2) ν.totalVariation)
    {a η : ℝ} (hm : (∫ r : ℝ, r^2 ∂ν.totalVariation) < 4*a) (hη : 0 < η) :
    ∃ τ : SignedMeasure ℝ, ∃ L U : ℝ,
      1 < L ∧ L < U ∧ τ.map (fun r => -r) = τ ∧ τ.totalVariation univ < 1 ∧
      Integrable (fun r : ℝ => r^2) τ.totalVariation ∧ (∫ r : ℝ, r^2 ∂τ.totalVariation) < 4*a ∧
      ContDiff ℝ ∞ (realSignedCosineTransform τ) ∧
      (∀ s, |s| ≤ L → realSignedCosineTransform τ s = 0) ∧
      (∀ s, U < |s| → realSignedCosineTransform τ s = 0) ∧
      |realCosineTail τ 1-realCosineTail ν 1| < η := by
  let σ : SignedMeasure ℂ := ν.map Complex.ofReal
  have hσvar : σ.totalVariation ≤ Measure.map Complex.ofReal ν.totalVariation := by
    simp only [σ, SignedMeasure.totalVariation_eq_variation]
    exact VectorMeasure.variation_map_le
  have hσnorm : σ.totalVariation univ < 1 := by
    apply (hσvar univ).trans_lt
    rwa [Measure.map_apply Complex.continuous_ofReal.measurable MeasurableSet.univ,preimage_univ]
  have hσgap (ξ : ℂ) (hξ : ‖ξ‖ ≤ b) : planarWitnessFourier σ ξ = 0 := by
    dsimp only [σ]
    rw [planarWitnessFourier_realAxis ν heven, hgap _ ((Complex.abs_re_le_norm ξ).trans hξ),
      Complex.ofReal_zero]
  have hCInt : Integrable (fun z : ℂ => ‖z‖^2) (Measure.map Complex.ofReal ν.totalVariation) := by
    apply (integrable_map_measure (by fun_prop : Continuous (fun z : ℂ => ‖z‖^2)).aestronglyMeasurable
      Complex.continuous_ofReal.measurable.aemeasurable).2
    simp only [Function.comp_def,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact hi
  have hσint : Integrable (fun z : ℂ => ‖z‖^2) σ.totalVariation := hCInt.mono_measure hσvar
  have hσmom : (∫ z : ℂ, ‖z‖^2 ∂σ.totalVariation) < 4*a := by
    refine (integral_mono_measure hσvar (Eventually.of_forall (fun z => sq_nonneg ‖z‖)) hCInt).trans_lt ?_
    rw [integral_map_of_stronglyMeasurable Complex.continuous_ofReal.measurable
      (by fun_prop : Continuous (fun z : ℂ => ‖z‖^2)).stronglyMeasurable]
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hm
  let f (z : ℂ) := cosineWitnessTarget z.re
  have hf := cosineWitnessTarget_continuous.comp Complex.continuous_re
  have hfb (z : ℂ) : ‖f z‖ ≤ 1/2 := by
    rw [Real.norm_eq_abs]
    exact cosineWitnessTarget_abs_le_half _
  obtain ⟨τ,L,U,hL,hU,_,hsm,hlo,hhi,hv,hm',hobj⟩ := exists_planarFourierWitness_near σ hb hσgap
    (P := True) (M := 4*a) (fun _ => ⟨hσint,hσmom⟩) hf hfb hη
  let γ := evenRealProjection τ
  have ht := evenRealProjection_secondMoment τ (hm' trivial).1
  refine ⟨γ,L,U,hL,hU,evenRealProjection_even τ,
    (evenRealProjection_variation τ).trans_lt (hv.trans_lt hσnorm), ht.1,
    ht.2.trans_lt (hm' trivial).2, ?_, ?_, ?_, ?_⟩
  · have hprofile : realSignedCosineTransform γ =
        Complex.reCLM ∘ (planarWitnessFourier τ ∘ Complex.ofRealCLM) :=
      funext fun s => evenRealProjection_cosine τ s
    rw [hprofile]
    exact Complex.reCLM.contDiff.comp (hsm.comp Complex.ofRealCLM.contDiff)
  · intro s hs
    dsimp only [γ]
    rw [evenRealProjection_cosine,hlo _ (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hs)]
    simp
  · intro s hs
    dsimp only [γ]
    rw [evenRealProjection_cosine,hhi _ (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hs)]
    simp
  · dsimp only [γ]
    rw [← cosineWitnessTarget_pairing,← cosineWitnessTarget_pairing,evenRealProjection_target]
    have he : (∫ᵛ z, f z ∂<•σ) = ∫ᵛ r, cosineWitnessTarget r ∂<•ν := by
      unfold σ
      have hmap_eq : (∫ᵛ z, f z ∂<•ν.map Complex.ofReal) =
          ∫ᵛ r : ℝ, f (r : ℂ) ∂<•ν :=
        VectorMeasure.integral_map Complex.continuous_ofReal.measurable hf.aestronglyMeasurable
          (bounded_signed_integrable ν (hf.comp Complex.continuous_ofReal).aestronglyMeasurable (fun _ => hfb _))
      rw [hmap_eq]
      simp [f]
    change |(∫ᵛ z, f z ∂<•τ) - (∫ᵛ z, f z ∂<•σ)| < η at hobj
    rwa [he] at hobj

run_cmd do
  for declaration in #[``planarWitnessFourier_realAxis, ``evenRealProjection, ``evenRealProjection_cosine,
      ``evenRealProjection_even, ``evenRealProjection_variation, ``evenRealProjection_secondMoment, ``cosineWitnessTarget_pairing, ``exists_smoothCosineWitness_near_strict] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
