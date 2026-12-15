import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CosineGap
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.Integral

/-! The norm-preserving signed-measure correspondence used in Lemma 8. -/

open MeasureTheory Set
open scoped ENNReal NNReal
open VectorMeasure

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The nonnegative radius of a point on the entropy scale. -/
noncomputable def entropyRadius (y : ℝ≥0) : ℝ := 2 * Real.sqrt (y : ℝ)

/-- The entropy-scale coordinate recovered from either signed radius. -/
noncomputable def entropyRadiusSquared (r : ℝ) : ℝ≥0 := ⟨r^2/4, by positivity⟩

/-- Push a signed measure to both signs of the radius with equal weights. -/
noncomputable def signedRadiusMeasure (σ : SignedMeasure ℝ≥0) : SignedMeasure ℝ :=
  (1/2 : ℝ) • (σ.map entropyRadius + σ.map (fun y => -entropyRadius y))

private theorem entropyRadius_continuous : Continuous entropyRadius := by
  unfold entropyRadius
  fun_prop

private theorem negEntropyRadius_measurable : Measurable (fun y : ℝ≥0 => -entropyRadius y) :=
  entropyRadius_continuous.neg.measurable

private theorem entropyRadiusSquared_continuous : Continuous entropyRadiusSquared := by
  exact (continuous_id.pow 2 |>.div_const 4).subtype_mk _

private theorem entropyRadiusSquared_radius (y : ℝ≥0) :
    entropyRadiusSquared (entropyRadius y) = y := by
  apply Subtype.ext
  change (2*Real.sqrt (y : ℝ))^2/4 = (y : ℝ)
  rw [mul_pow, Real.sq_sqrt y.coe_nonneg]
  ring

private theorem entropyRadiusSquared_neg (r : ℝ) :
    entropyRadiusSquared (-r) = entropyRadiusSquared r := by
  apply Subtype.ext
  simp [entropyRadiusSquared]

private theorem entropyRadius_radiusSquared (r : ℝ) :
    entropyRadius (entropyRadiusSquared r) = |r| := by
  change 2*Real.sqrt (r^2/4) = |r|
  rw [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq_eq_abs, show Real.sqrt 4 = 2 by norm_num]
  ring

private theorem signed_map_comp {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (σ : SignedMeasure X) {f : X → Y} {g : Y → Z} (hf : Measurable f) (hg : Measurable g) :
    (σ.map f).map g = σ.map (g ∘ f) := by
  ext A hA
  rw [VectorMeasure.map_apply _ hg hA, VectorMeasure.map_apply _ hf (hg hA),
    VectorMeasure.map_apply _ (hg.comp hf) hA]
  rfl

/-- Squaring either signed radius recovers the original signed measure. -/
theorem signedRadiusMeasure_map_squared (σ : SignedMeasure ℝ≥0) :
    (signedRadiusMeasure σ).map entropyRadiusSquared = σ := by
  have hp : entropyRadiusSquared ∘ entropyRadius = id := funext entropyRadiusSquared_radius
  have hn : entropyRadiusSquared ∘ (fun y => -entropyRadius y) = id :=
    funext fun y => (entropyRadiusSquared_neg _).trans (entropyRadiusSquared_radius y)
  rw [signedRadiusMeasure, VectorMeasure.map_smul, VectorMeasure.map_add,
    signed_map_comp _ entropyRadius_continuous.measurable entropyRadiusSquared_continuous.measurable,
    signed_map_comp _ negEntropyRadius_measurable entropyRadiusSquared_continuous.measurable,
    hp, hn, VectorMeasure.map_id, ← two_smul ℝ σ, smul_smul]
  norm_num

/-- The signed radius measure is even under reflection of the real axis. -/
theorem signedRadiusMeasure_even (σ : SignedMeasure ℝ≥0) :
    (signedRadiusMeasure σ).map (fun r => -r) = signedRadiusMeasure σ := by
  rw [signedRadiusMeasure, VectorMeasure.map_smul, VectorMeasure.map_add,
    signed_map_comp _ entropyRadius_continuous.measurable measurable_neg,
    signed_map_comp _ negEntropyRadius_measurable measurable_neg]
  simp only [Function.comp_def, neg_neg, add_comm]

private theorem signed_variation_map_univ_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (σ : SignedMeasure X) {f : X → Y} (hf : Measurable f) :
    (σ.map f).variation univ ≤ σ.variation univ := by
  have h := VectorMeasure.variation_map_le (μ := σ) (φ := f) univ
  rwa [Measure.map_apply hf MeasurableSet.univ, preimage_univ] at h

/-- The symmetrized signed-radius pushforward preserves total variation,
including any atom at zero. Contraction in both directions uses its left inverse. -/
theorem signedRadiusMeasure_totalVariation (σ : SignedMeasure ℝ≥0) :
    (signedRadiusMeasure σ).totalVariation univ = σ.totalVariation univ := by
  simp only [SignedMeasure.totalVariation_eq_variation]
  apply le_antisymm
  · rw [signedRadiusMeasure, VectorMeasure.variation_smul, Measure.coe_nnreal_smul_apply]
    have hadd := VectorMeasure.variation_add_le (μ := σ.map entropyRadius)
      (ν := σ.map (fun y => -entropyRadius y)) univ
    change (σ.map entropyRadius + σ.map (fun y => -entropyRadius y)).variation univ ≤
      (σ.map entropyRadius).variation univ + (σ.map (fun y => -entropyRadius y)).variation univ at hadd
    have hterm := (add_le_add (signed_variation_map_univ_le σ entropyRadius_continuous.measurable)
      (signed_variation_map_univ_le σ entropyRadius_continuous.neg.measurable))
    calc
      _ ≤ (‖(1/2 : ℝ)‖₊ : ℝ≥0∞) * (σ.variation univ + σ.variation univ) := by
        gcongr
        exact hadd.trans hterm
      _ = _ := by
        rw [← two_mul, ← mul_assoc]
        norm_num [Real.nnNorm_of_nonneg]
        rw [ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num), one_mul]
  · simpa only [signedRadiusMeasure_map_squared] using
      signed_variation_map_univ_le (signedRadiusMeasure σ) entropyRadiusSquared_continuous.measurable

/-- Squaring the signed radius transports the full variation measure back to the entropy axis. -/
theorem signedRadiusMeasure_totalVariation_map_squared (σ : SignedMeasure ℝ≥0) :
    Measure.map entropyRadiusSquared (signedRadiusMeasure σ).totalVariation = σ.totalVariation := by
  symm
  apply Measure.eq_of_le_of_measure_univ_eq
  · simp only [SignedMeasure.totalVariation_eq_variation]
    simpa only [signedRadiusMeasure_map_squared] using
      (VectorMeasure.variation_map_le (μ := signedRadiusMeasure σ) (φ := entropyRadiusSquared))
  · rw [Measure.map_apply entropyRadiusSquared_continuous.measurable MeasurableSet.univ,
      preimage_univ, signedRadiusMeasure_totalVariation]

/-- Integrability of the squared radius is exactly integrability of the entropy-scale first moment. -/
theorem signedRadiusMeasure_integrable_sq_iff (σ : SignedMeasure ℝ≥0) :
    Integrable (fun r : ℝ => r^2) (signedRadiusMeasure σ).totalVariation ↔
      Integrable (fun y : ℝ≥0 => (y : ℝ)) σ.totalVariation := by
  have h := integrable_map_measure (μ := (signedRadiusMeasure σ).totalVariation)
    (f := entropyRadiusSquared) (g := fun y : ℝ≥0 => (y : ℝ))
    NNReal.continuous_coe.aestronglyMeasurable entropyRadiusSquared_continuous.measurable.aemeasurable
  rw [signedRadiusMeasure_totalVariation_map_squared] at h
  change Integrable (fun y : ℝ≥0 => (y : ℝ)) σ.totalVariation ↔
    Integrable (fun r : ℝ => r^2/4) (signedRadiusMeasure σ).totalVariation at h
  rw [h]
  constructor
  · intro h'
    exact h'.div_const 4
  · intro h'
    convert h'.const_mul 4 using 1
    ext r
    ring

/-- The exact factor four in the finite-budget signed-radius correspondence. -/
theorem signedRadiusMeasure_sq_moment (σ : SignedMeasure ℝ≥0) :
    (∫ r : ℝ, r^2 ∂(signedRadiusMeasure σ).totalVariation) =
      4*(∫ y : ℝ≥0, (y : ℝ) ∂σ.totalVariation) := by
  have h := integral_map_of_stronglyMeasurable (μ := (signedRadiusMeasure σ).totalVariation)
    entropyRadiusSquared_continuous.measurable (f := fun y : ℝ≥0 => (y : ℝ))
    NNReal.continuous_coe.stronglyMeasurable
  rw [signedRadiusMeasure_totalVariation_map_squared] at h
  change (∫ y : ℝ≥0, (y : ℝ) ∂σ.totalVariation) =
    ∫ r : ℝ, r^2/4 ∂(signedRadiusMeasure σ).totalVariation at h
  rw [h, integral_div]
  ring

private theorem signedMeasure_apply_split_sign (ν : SignedMeasure ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    ν A = ν (A ∩ Ici 0) + ν (A ∩ Iio 0) := by
  have hsplit : (A ∩ Ici 0) ∪ (A ∩ Iio 0) = A := by
    ext r
    simp only [mem_union, mem_inter_iff, mem_Ici, mem_Iio]
    rcases le_or_gt 0 r with hr | hr <;> simp [hr]
  calc
    _ = ν ((A ∩ Ici 0) ∪ (A ∩ Iio 0)) := congrArg ν hsplit.symm
    _ = _ := ν.of_union ((Iio_disjoint_Ici le_rfl).symm.mono inter_subset_right inter_subset_right)
      (hA.inter measurableSet_Ici) (hA.inter measurableSet_Iio)

private theorem signed_map_abs_add_neg_abs (ν : SignedMeasure ℝ) :
    ν.map abs + ν.map (fun r => -|r|) = ν + ν.map (fun r => -r) := by
  ext A hA
  have ha : Measurable (abs : ℝ → ℝ) := continuous_abs.measurable
  have hn : Measurable (fun r : ℝ => -|r|) := continuous_abs.neg.measurable
  change (ν.map abs) A + (ν.map (fun r => -|r|)) A = ν A + (ν.map (fun r => -r)) A
  simp only [VectorMeasure.map_apply _ ha hA,
    VectorMeasure.map_apply _ hn hA, VectorMeasure.map_apply _ measurable_neg hA]
  rw [signedMeasure_apply_split_sign ν (ha hA), signedMeasure_apply_split_sign ν (hn hA),
    signedMeasure_apply_split_sign ν hA, signedMeasure_apply_split_sign ν (measurable_neg hA)]
  have h₁ : (abs ⁻¹' A) ∩ Ici 0 = A ∩ Ici 0 := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_Ici]
    exact and_congr_left fun h => by rw [abs_of_nonneg h]
  have h₂ : (abs ⁻¹' A) ∩ Iio 0 = ((fun r => -r) ⁻¹' A) ∩ Iio 0 := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_Iio]
    exact and_congr_left fun h => by rw [abs_of_neg h]
  have h₃ : ((fun r => -|r|) ⁻¹' A) ∩ Ici 0 = ((fun r => -r) ⁻¹' A) ∩ Ici 0 := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_Ici]
    exact and_congr_left fun h => by rw [abs_of_nonneg h]
  have h₄ : ((fun r => -|r|) ⁻¹' A) ∩ Iio 0 = A ∩ Iio 0 := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_Iio]
    exact and_congr_left fun h => by rw [abs_of_neg h, neg_neg]
  rw [h₁,h₂,h₃,h₄]
  abel

/-- Every even finite signed measure on the real line comes from the unique
signed measure obtained by squaring its radius. -/
theorem signedRadiusMeasure_map_inverse (ν : SignedMeasure ℝ)
    (heven : ν.map (fun r => -r) = ν) :
    signedRadiusMeasure (ν.map entropyRadiusSquared) = ν := by
  have hp : entropyRadius ∘ entropyRadiusSquared = abs := funext entropyRadius_radiusSquared
  have hn : (fun y => -entropyRadius y) ∘ entropyRadiusSquared = (fun r => -|r|) :=
    funext fun r => congrArg Neg.neg (entropyRadius_radiusSquared r)
  rw [signedRadiusMeasure,
    signed_map_comp _ entropyRadiusSquared_continuous.measurable entropyRadius_continuous.measurable,
    signed_map_comp _ entropyRadiusSquared_continuous.measurable negEntropyRadius_measurable,
    hp, hn, signed_map_abs_add_neg_abs, heven, ← two_smul ℝ ν, smul_smul]
  norm_num

/-- Cosine transform of a real signed measure using Mathlib's signed integral. -/
noncomputable def realSignedCosineTransform (ν : SignedMeasure ℝ) (s : ℝ) : ℝ :=
  ∫ᵛ r, Real.cos (s*r) ∂<•ν

private theorem signed_integrable_bounded {X : Type*} [MeasurableSpace X]
    (σ : SignedMeasure X) {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    σ.Integrable f := by
  have : IsFiniteMeasure σ.variation :=
    σ.totalVariation_eq_variation ▸ inferInstanceAs (IsFiniteMeasure σ.totalVariation)
  exact (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hb)

private theorem realSignedCosineTransform_map {X : Type*} [MeasurableSpace X]
    (σ : SignedMeasure X) {φ : X → ℝ} (hφ : Measurable φ) (s : ℝ) :
    realSignedCosineTransform (σ.map φ) s = ∫ᵛ x, Real.cos (s*φ x) ∂<•σ := by
  have hc : Continuous (fun r : ℝ => Real.cos (s*r)) := by fun_prop
  exact VectorMeasure.integral_map hφ hc.aestronglyMeasurable
    (signed_integrable_bounded σ (hc.measurable.comp hφ) (fun _ => Real.abs_cos_le_one _))

private theorem signedCosineProfile_eq_integral (σ : SignedMeasure ℝ≥0) (s : ℝ) :
    signedCosineProfile σ s = ∫ᵛ y, Real.cos (s*entropyRadius y) ∂<•σ := by
  let J := σ.toJordanDecomposition
  let f (y : ℝ≥0) := Real.cos (s*entropyRadius y)
  have hf : Continuous f := by unfold f; exact Real.continuous_cos.comp (continuous_const.mul entropyRadius_continuous)
  have hμ : J.posPart.toSignedMeasure.Integrable f :=
    signed_integrable_bounded _ hf.measurable (fun _ => Real.abs_cos_le_one _)
  have hν : J.negPart.toSignedMeasure.Integrable f :=
    signed_integrable_bounded _ hf.measurable (fun _ => Real.abs_cos_le_one _)
  have hJ : J.posPart.toSignedMeasure - J.negPart.toSignedMeasure = σ :=
    SignedMeasure.toSignedMeasure_toJordanDecomposition σ
  have he (y : ℝ≥0) : Real.cos (2*s*Real.sqrt (y : ℝ)) = f y := by
    unfold f entropyRadius
    exact congrArg Real.cos (by ring)
  calc
    _ = (∫ y, f y ∂J.posPart) - ∫ y, f y ∂J.negPart := by
      change (∫ y : ℝ≥0, Real.cos (2*s*Real.sqrt (y : ℝ)) ∂J.posPart) -
        (∫ y : ℝ≥0, Real.cos (2*s*Real.sqrt (y : ℝ)) ∂J.negPart) = _
      simp_rw [he]
    _ = (∫ᵛ y, f y ∂<•J.posPart.toSignedMeasure) - (∫ᵛ y, f y ∂<•J.negPart.toSignedMeasure) :=
      congrArg₂ Sub.sub (VectorMeasure.integral_toSignedMeasure (f := f)).symm
        (VectorMeasure.integral_toSignedMeasure (f := f)).symm
    _ = ∫ᵛ y, f y ∂<•(J.posPart.toSignedMeasure - J.negPart.toSignedMeasure) :=
      (VectorMeasure.integral_sub_vectorMeasure hμ hν).symm
    _ = _ := congrArg (fun ν : SignedMeasure ℝ≥0 => ∫ᵛ y, f y ∂<•ν) hJ

/-- The real-line cosine transform of the actual symmetrized signed measure
equals the half-line profile of Lemma 8. -/
theorem realSignedCosineTransform_radius (σ : SignedMeasure ℝ≥0) (s : ℝ) :
    realSignedCosineTransform (signedRadiusMeasure σ) s = signedCosineProfile σ s := by
  let f (r : ℝ) := Real.cos (s*r)
  have hf : Measurable f := by unfold f; fun_prop
  have hp : (σ.map entropyRadius).Integrable f :=
    signed_integrable_bounded _ hf (fun _ => Real.abs_cos_le_one _)
  have hn : (σ.map (fun y => -entropyRadius y)).Integrable f :=
    signed_integrable_bounded _ hf (fun _ => Real.abs_cos_le_one _)
  change (∫ᵛ r, f r ∂<•signedRadiusMeasure σ) = _
  rw [signedRadiusMeasure, VectorMeasure.integral_smul_vectorMeasure,
    VectorMeasure.integral_add_vectorMeasure hp hn]
  change (1/2 : ℝ) • (realSignedCosineTransform (σ.map entropyRadius) s +
    realSignedCosineTransform (σ.map (fun y => -entropyRadius y)) s) = _
  rw [realSignedCosineTransform_map σ entropyRadius_continuous.measurable s,
    realSignedCosineTransform_map σ negEntropyRadius_measurable s, signedCosineProfile_eq_integral]
  simp only [mul_neg, Real.cos_neg, smul_eq_mul]
  ring

/-- Dilation of the measure coordinate by a positive constant. -/
noncomputable def dilateSignedMeasure (ν : SignedMeasure ℝ) (c : ℝ) : SignedMeasure ℝ :=
  ν.map (fun r => c*r)

private theorem measurable_dilation (c : ℝ) : Measurable (fun r : ℝ => c*r) := by fun_prop

theorem dilateSignedMeasure_even (ν : SignedMeasure ℝ) (c : ℝ)
    (hν : ν.map (fun r => -r) = ν) :
    (dilateSignedMeasure ν c).map (fun r => -r) = dilateSignedMeasure ν c := by
  unfold dilateSignedMeasure
  rw [signed_map_comp _ (measurable_dilation c) (show Measurable (fun r : ℝ => -r) from measurable_neg),
    ← hν, signed_map_comp _ (show Measurable (fun r : ℝ => -r) from measurable_neg) (measurable_dilation c)]
  congr 1
  funext r
  simp only [Function.comp_apply, mul_neg]

theorem dilateSignedMeasure_totalVariation (ν : SignedMeasure ℝ) {c : ℝ} (hc : c ≠ 0) :
    (dilateSignedMeasure ν c).totalVariation univ = ν.totalVariation univ := by
  simp only [SignedMeasure.totalVariation_eq_variation]
  refine le_antisymm (signed_variation_map_univ_le ν (measurable_dilation c)) ?_
  have h := signed_variation_map_univ_le (dilateSignedMeasure ν c) (measurable_dilation c⁻¹)
  have he : (dilateSignedMeasure ν c).map (fun r => c⁻¹*r) = ν := by
    rw [dilateSignedMeasure, signed_map_comp _ (measurable_dilation c) (measurable_dilation c⁻¹)]
    have hcomp : (fun r : ℝ => c⁻¹*r) ∘ (fun r => c*r) = id := by
      funext r
      simp only [Function.comp_apply, id_eq, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [hcomp, VectorMeasure.map_id]
  rwa [he] at h

theorem realSignedCosineTransform_dilate (ν : SignedMeasure ℝ) (c s : ℝ) :
    realSignedCosineTransform (dilateSignedMeasure ν c) s = realSignedCosineTransform ν (s*c) := by
  rw [dilateSignedMeasure, realSignedCosineTransform_map ν (measurable_dilation c) s]
  simp only [realSignedCosineTransform, mul_assoc]

/-- Objective of an admissible cosine-gap witness at the positive cutoff. -/
noncomputable def realCosineTail (ν : SignedMeasure ℝ) (D : ℝ) : ℝ :=
  ∫ s in Ioi D, realSignedCosineTransform ν s * s ^ (-(3 : ℝ))

/-- The precise cutoff scaling, with the same total-variation budget after
dilation. This identity applies independently of approximation duality. -/
theorem realCosineTail_dilate (ν : SignedMeasure ℝ) {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    realCosineTail (dilateSignedMeasure ν c) D = c^2 * realCosineTail ν (c*D) := by
  let f (v : ℝ) := realSignedCosineTransform ν v * v ^ (-(3 : ℝ))
  have he : (∫ s in Ioi D, realSignedCosineTransform (dilateSignedMeasure ν c) s * s ^ (-(3 : ℝ))) =
      c^3 * ∫ s in Ioi D, f (c*s) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hs₀ : 0 < s := hD.trans hs
    simp only [f, realSignedCosineTransform_dilate, mul_comm s c]
    rw [Real.rpow_neg hs₀.le, Real.rpow_neg (mul_nonneg hc.le hs₀.le),
      Real.rpow_ofNat, Real.rpow_ofNat]
    field_simp [hc.ne', hs₀.ne']
  unfold realCosineTail
  have hec : c^3 * c⁻¹ = c^2 := by rw [pow_succ c 2, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
  rw [he, integral_comp_mul_left_Ioi f D hc, smul_eq_mul, ← mul_assoc, hec]

/-- Cosine tail values of all even unit-variation witnesses at cutoff `D`. -/
def realCosineGapValues (D : ℝ) : Set ℝ :=
  {a | ∃ ν : SignedMeasure ℝ, ν.map (fun r => -r) = ν ∧ ν.totalVariation univ ≤ 1 ∧
    (∀ s ∈ Icc (-D) D, realSignedCosineTransform ν s = 0) ∧ realCosineTail ν D = a}

/-- Bijection of the sets optimized at cutoff one and cutoff `D` in Lemma 8(3). -/
theorem realCosineGapValues_scale {D : ℝ} (hD : 0 < D) :
    realCosineGapValues D = (fun a => a / D^2) '' realCosineGapValues 1 := by
  ext a
  constructor
  · rintro ⟨ν,heven,hnorm,hgap,ha⟩
    refine ⟨realCosineTail (dilateSignedMeasure ν D) 1, ⟨dilateSignedMeasure ν D,
      dilateSignedMeasure_even ν D heven, ?_, ?_, rfl⟩, ?_⟩
    · rw [dilateSignedMeasure_totalVariation _ hD.ne']
      exact hnorm
    · intro s hs
      rw [realSignedCosineTransform_dilate]
      apply hgap
      exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hs.1 hD.le],
        by nlinarith [mul_le_mul_of_nonneg_right hs.2 hD.le]⟩
    · change realCosineTail (dilateSignedMeasure ν D) 1 / D^2 = a
      rw [realCosineTail_dilate ν hD zero_lt_one, mul_one, mul_div_cancel_left₀ _ (pow_ne_zero _ hD.ne'), ha]
  · rintro ⟨b,⟨ν,heven,hnorm,hgap,hb⟩,rfl⟩
    refine ⟨dilateSignedMeasure ν D⁻¹, dilateSignedMeasure_even ν _ heven, ?_, ?_, ?_⟩
    · rw [dilateSignedMeasure_totalVariation _ (inv_ne_zero hD.ne')]
      exact hnorm
    · intro s hs
      rw [realSignedCosineTransform_dilate, ← div_eq_mul_inv]
      exact hgap _ ⟨(le_div_iff₀ hD).mpr (by simpa using hs.1),
        (div_le_iff₀ hD).mpr (by simpa using hs.2)⟩
    · rw [realCosineTail_dilate ν (inv_pos.mpr hD) hD, inv_mul_cancel₀ hD.ne', hb, inv_pow]
      ring

theorem realCosineGapValues_nonempty (D : ℝ) : (realCosineGapValues D).Nonempty := by
  have hz (s : ℝ) : realSignedCosineTransform 0 s = 0 := by simp [realSignedCosineTransform]
  refine ⟨0, 0, ?_, ?_, fun s _ => hz s, ?_⟩
  · exact VectorMeasure.map_zero _
  · simp [SignedMeasure.totalVariation_zero]
  · simp [realCosineTail, hz]

/-- At the level of objective values, dilation rescales the supremum by
exactly the inverse square of the cutoff. -/
theorem realCosineGapValues_sSup_scale {D : ℝ} (hD : 0 < D)
    (hbdd : BddAbove (realCosineGapValues 1)) :
    sSup (realCosineGapValues D) = sSup (realCosineGapValues 1) / D^2 := by
  rw [realCosineGapValues_scale hD]
  exact ((OrderIso.divRight₀ (D^2) (by positivity)).map_csSup'
    (realCosineGapValues_nonempty 1) hbdd).symm

run_cmd do
  for declaration in #[``signedRadiusMeasure_totalVariation_map_squared,
      ``signedRadiusMeasure_integrable_sq_iff, ``signedRadiusMeasure_sq_moment] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
