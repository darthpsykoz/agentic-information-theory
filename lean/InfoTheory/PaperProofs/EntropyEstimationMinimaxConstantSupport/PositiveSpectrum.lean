import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SmoothWitnesses

/-! The positive annular spectral witness in the proof of Lemma 3. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private noncomputable def annularWitnessSpectrum (t : ℝ) : ℝ :=
  expNegInvGlue ((t-4)*(9-t))

private theorem annularWitnessSpectrum_contDiff : ContDiff ℝ ∞ annularWitnessSpectrum :=
  expNegInvGlue.contDiff.comp (by
    change ContDiff ℝ ∞ (fun t : ℝ => (t-4)*(9-t))
    fun_prop)

private theorem annularWitnessSpectrum_zero_left {t : ℝ} (ht : t ≤ 4) :
    annularWitnessSpectrum t = 0 :=
  expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private theorem annularWitnessSpectrum_zero_right {t : ℝ} (ht : 9 ≤ t) :
    annularWitnessSpectrum t = 0 :=
  expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))

private noncomputable def annularWitnessPlanarSpectrum (z : ℂ) : ℂ :=
  annularWitnessSpectrum (‖z‖^2)

private theorem annularWitnessPlanarSpectrum_compact :
    HasCompactSupport annularWitnessPlanarSpectrum := by
  refine (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ Metric.isClosed_closedBall)
  intro z hz
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  exact hz (by
    unfold annularWitnessPlanarSpectrum
    rw [annularWitnessSpectrum_zero_right (by nlinarith), Complex.ofReal_zero])

private theorem annularWitnessPlanarSpectrum_smooth :
    ContDiff ℝ ∞ annularWitnessPlanarSpectrum := by
  apply Complex.ofRealCLM.contDiff.comp
  apply annularWitnessSpectrum_contDiff.comp
  simp_rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  fun_prop

private theorem exists_annularWitness :
    ∃ σ : SignedMeasure ℝ≥0, Integrable (fun y : ℝ≥0 => (y : ℝ)) σ.totalVariation ∧
      ∀ t : ℝ, 0 ≤ t → poissonWitnessTransform σ t = annularWitnessSpectrum t := by
  have hR (u ξ : ℂ) (hu : ‖u‖ = 1) :
      annularWitnessPlanarSpectrum (u*ξ) = annularWitnessPlanarSpectrum ξ := by
    simp only [annularWitnessPlanarSpectrum, norm_mul, hu, one_mul]
  have hReal (ξ : ℂ) : star (annularWitnessPlanarSpectrum ξ) = annularWitnessPlanarSpectrum ξ := by
    simp [annularWitnessPlanarSpectrum]
  obtain ⟨g, hF, hG⟩ := exists_planarWitnessFourier_schwartz_density
    annularWitnessPlanarSpectrum hR hReal annularWitnessPlanarSpectrum_smooth
      annularWitnessPlanarSpectrum_compact
  let σ : SignedMeasure ℝ≥0 :=
    ((volume : Measure ℂ).withDensityᵥ g).map radialWitnessProjection
  refine ⟨σ, ?_, ?_⟩
  · simpa only [pow_one] using planarWitnessRadialDensity_projection_moments g 1
  · intro t ht
    let z : ℂ := Real.sqrt t
    have he := planarWitness_radialDensity_project_fourier g hG z
    change planarWitnessFourier ((volume : Measure ℂ).withDensityᵥ g) z =
      (poissonWitnessTransform σ (‖z‖^2) : ℂ) at he
    have hnorm : ‖z‖^2 = t := by
      dsimp only [z]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht]
    rw [hF, annularWitnessPlanarSpectrum, hnorm] at he
    exact Complex.ofReal_injective he.symm

private theorem annularWitness_integral_pos {c : ℝ} (hc : 0 < c) :
    0 < ∫ t in Ioi (1 : ℝ), c * annularWitnessSpectrum t * t ^ (-(2 : ℝ)) := by
  let f (t : ℝ) := c * annularWitnessSpectrum t * t ^ (-(2 : ℝ))
  have hzero (t : ℝ) (ht : t ≤ 4) : f t = 0 := by
    simp only [f, annularWitnessSpectrum_zero_left ht, mul_zero, zero_mul]
  have hfc : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = 0
    · subst t
      have he : ∀ᶠ t : ℝ in 𝓝 0, t < 4 := Iio_mem_nhds (by norm_num)
      exact continuousAt_const.congr (he.mono fun x hx => (hzero x hx.le).symm)
    · exact (continuousAt_const.mul annularWitnessSpectrum_contDiff.continuous.continuousAt).mul
        (continuousAt_id.rpow_const (Or.inl ht))
  have hfs : HasCompactSupport f := by
    refine isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (isClosed_Icc (a := (4 : ℝ)) (b := 9)))
    intro x hx
    refine ⟨le_of_not_gt (fun h => hx (hzero x h.le)), ?_⟩
    exact le_of_not_gt (fun h => hx (by simp only [f, annularWitnessSpectrum_zero_right h.le,
      mul_zero, zero_mul]))
  have hnonneg (t : ℝ) : 0 ≤ f t := by
    by_cases ht : t ≤ 4
    · rw [hzero t ht]
    · have ht0 : 0 ≤ t := by linarith
      exact mul_nonneg (mul_nonneg hc.le (expNegInvGlue.nonneg _)) (Real.rpow_nonneg ht0 _)
  have h6 : 0 < f 6 := by
    exact mul_pos (mul_pos hc (expNegInvGlue.pos_of_pos (by norm_num)))
      (Real.rpow_pos_of_pos (by norm_num) _)
  change 0 < ∫ t in Ioi (1 : ℝ), f t
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => hzero t (by
    change ¬(1 : ℝ) < t at ht
    linarith [not_lt.mp ht]))]
  exact integral_pos_of_integrable_nonneg_ne_zero hfc (hfc.integrable_of_hasCompactSupport hfs)
    hnonneg h6.ne'

/-- A witness of positive weighted spectral pairing exists already at budget
one, for the actual signed Bessel transform. -/
theorem exists_positiveSpectralWitness_at_one :
    ∃ σ : SignedMeasure ℝ≥0, IsSpectralWitnessAtBudget (1 : ℝ≥0∞) σ ∧
      0 < ∫ t in Ioi (1 : ℝ), poissonWitnessTransform σ t * t ^ (-(2 : ℝ)) := by
  obtain ⟨τ, hI, hH⟩ := exists_annularWitness
  let V := τ.totalVariation.real univ
  let M := ∫ y : ℝ≥0, (y : ℝ) ∂τ.totalVariation
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hM : 0 ≤ M := integral_nonneg fun y => y.coe_nonneg
  have hd : 0 < 1+V+M := by positivity
  let c : ℝ≥0 := ((1+V+M)⁻¹).toNNReal
  have hcr : (c : ℝ) = (1+V+M)⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hd.le)
  have hc : 0 < (c : ℝ) := by rw [hcr]; positivity
  let σ := spectralWitnessDilation τ c 1
  have he (t : ℝ) (ht : 0 ≤ t) :
      poissonWitnessTransform σ t = (c : ℝ) * annularWitnessSpectrum t := by
    unfold σ
    rw [spectralWitnessDilation_transform τ c (show (1 : ℝ≥0) ≠ 0 from one_ne_zero),
      NNReal.coe_one, one_mul, hH t ht]
  refine ⟨σ, ⟨?_, ?_, ?_⟩, ?_⟩
  · change (spectralWitnessDilation τ c 1).totalVariation.real univ ≤ 1
    rw [measureReal_def, spectralWitnessDilation_mass τ c
      (show (1 : ℝ≥0) ≠ 0 from one_ne_zero), ENNReal.toReal_mul, ENNReal.coe_toReal]
    change (c : ℝ)*V ≤ 1
    rw [hcr, ← div_eq_inv_mul]
    exact (div_le_one hd).mpr (by linarith)
  · intro _
    refine ⟨spectralWitnessDilation_integrable_firstMoment τ c one_ne_zero hI, ?_⟩
    change (∫ y : ℝ≥0, (y : ℝ) ∂(spectralWitnessDilation τ c 1).totalVariation) ≤ _
    rw [spectralWitnessDilation_firstMoment τ c (show (1 : ℝ≥0) ≠ 0 from one_ne_zero),
      NNReal.coe_one, mul_one, ENNReal.toReal_one]
    change (c : ℝ)*M ≤ 1
    rw [hcr, ← div_eq_inv_mul]
    exact (div_le_one hd).mpr (by linarith)
  · intro t ht
    rw [he t ht.1, annularWitnessSpectrum_zero_left (by linarith [ht.2]), mul_zero]
  · refine (annularWitness_integral_pos hc).trans_eq ?_
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 1 < t := ht
    change (c : ℝ) * annularWitnessSpectrum t * t^(-(2 : ℝ)) =
      poissonWitnessTransform σ t * t^(-(2 : ℝ))
    rw [he t (by linarith)]

run_cmd do
  for declaration in #[``exists_positiveSpectralWitness_at_one] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
