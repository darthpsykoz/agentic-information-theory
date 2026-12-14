import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.HankelPoisson
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic

/-! Mass scaling and radial shrinking of half-line Bessel witnesses. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Integration against the two Jordan parts of a signed witness. -/
noncomputable def smoothWitnessPairing (σ : SignedMeasure ℝ≥0) (f : ℝ≥0 → ℝ) : ℝ :=
  (∫ y, f y ∂σ.toJordanDecomposition.posPart) -
    ∫ y, f y ∂σ.toJordanDecomposition.negPart

/-- A mass scaling by mass and a spatial scaling in the squared-radius coordinate
by q. The manuscript's shrinkage of the radius by ρ uses q = ρ². -/
noncomputable def spectralWitnessDilation (σ : SignedMeasure ℝ≥0) (mass q : ℝ≥0) :
    SignedMeasure ℝ≥0 :=
  mass • σ.map (fun y => q*y)

private theorem signedMeasure_jordan_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (σ : SignedMeasure X) {f : X → Y} (hf : MeasurableEmbedding f) :
    ∃ j : JordanDecomposition Y, SignedMeasure.toJordanDecomposition (σ.map f) = j ∧
      j.posPart = σ.toJordanDecomposition.posPart.map f ∧
      j.negPart = σ.toJordanDecomposition.negPart.map f := by
  let j₀ := σ.toJordanDecomposition
  let j : JordanDecomposition Y :=
    ⟨j₀.posPart.map f, j₀.negPart.map f, hf.mutuallySingular_map j₀.mutuallySingular⟩
  have hj : j.toSignedMeasure = σ.map f := by
    conv_rhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition σ]
    ext s hs
    rw [VectorMeasure.map_apply _ hf.measurable hs]
    unfold JordanDecomposition.toSignedMeasure
    rw [Measure.toSignedMeasure_sub_apply hs, Measure.toSignedMeasure_sub_apply (hf.measurable hs)]
    simp only [j, j₀, measureReal_def, Measure.map_apply hf.measurable hs]
  exact ⟨j, by rw [← hj, JordanDecomposition.toJordanDecomposition_toSignedMeasure], rfl, rfl⟩

private theorem spectralWitnessDilation_jordan (σ : SignedMeasure ℝ≥0) (mass : ℝ≥0)
    {q : ℝ≥0} (hq : q ≠ 0) :
    (spectralWitnessDilation σ mass q).toJordanDecomposition.posPart =
        mass • σ.toJordanDecomposition.posPart.map (fun y => q*y) ∧
      (spectralWitnessDilation σ mass q).toJordanDecomposition.negPart =
        mass • σ.toJordanDecomposition.negPart.map (fun y => q*y) := by
  have hf : MeasurableEmbedding (fun y : ℝ≥0 => q*y) :=
    (Homeomorph.mulLeft₀ q hq).measurableEmbedding
  obtain ⟨j,hj,h₁,h₂⟩ := signedMeasure_jordan_map σ hf
  simp [spectralWitnessDilation, SignedMeasure.toJordanDecomposition_smul, hj, h₁, h₂]

/-- The total variation of the shrunk witness is the correspondingly scaled
pushforward of the original variation. -/
theorem spectralWitnessDilation_totalVariation (σ : SignedMeasure ℝ≥0) (mass : ℝ≥0)
    {q : ℝ≥0} (hq : q ≠ 0) :
    (spectralWitnessDilation σ mass q).totalVariation =
      mass • σ.totalVariation.map (fun y => q*y) := by
  obtain ⟨h₁,h₂⟩ := spectralWitnessDilation_jordan σ mass hq
  have hf : Measurable (fun y : ℝ≥0 => q*y) := by fun_prop
  rw [SignedMeasure.totalVariation, h₁, h₂, ← smul_add, ← Measure.map_add _ _ hf]
  rfl

/-- The exact signed pairing after mass and radius scaling. -/
theorem spectralWitnessDilation_pairing (σ : SignedMeasure ℝ≥0) (mass : ℝ≥0) {q : ℝ≥0}
    (hq : q ≠ 0) {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    smoothWitnessPairing (spectralWitnessDilation σ mass q) f =
      (mass : ℝ) * smoothWitnessPairing σ (fun y => f (q*y)) := by
  obtain ⟨h₁,h₂⟩ := spectralWitnessDilation_jordan σ mass hq
  have hq' : Measurable (fun y : ℝ≥0 => q*y) := by fun_prop
  rw [smoothWitnessPairing, h₁, h₂, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_map hq'.aemeasurable hf.aestronglyMeasurable,
    integral_map hq'.aemeasurable hf.aestronglyMeasurable]
  change (mass : ℝ) * _ - (mass : ℝ) * _ = _
  rw [smoothWitnessPairing, mul_sub]

private theorem poissonBesselKernel_measurable_y (t : ℝ) :
    Measurable (fun y : ℝ≥0 => poissonBesselKernel t y) := by
  apply Continuous.measurable
  let F (p : ℝ≥0 × ℝ) := Real.cos (2*Real.sqrt (t*(p.1 : ℝ))*Real.cos p.2)
  have hF : Continuous F := by unfold F; fun_prop
  have hπ : 0 ≤ 2*Real.pi := by positivity
  have hc : Continuous (fun y : ℝ≥0 => ∫ θ in Icc (0 : ℝ) (2*Real.pi), F (y, θ)) :=
    continuous_parametric_integral_of_continuous (f := fun y θ => F (y,θ)) hF isCompact_Icc
  convert hc.div_const (2*Real.pi) using 1
  funext y
  rw [poissonBesselKernel, intervalIntegral.integral_of_le hπ, integral_Icc_eq_integral_Ioc]

/-- Bessel frequencies scale reciprocally to the squared-radius dilation. -/
theorem spectralWitnessDilation_transform (σ : SignedMeasure ℝ≥0) (mass : ℝ≥0)
    {q : ℝ≥0} (hq : q ≠ 0) (t : ℝ) :
    poissonWitnessTransform (spectralWitnessDilation σ mass q) t =
      (mass : ℝ) * poissonWitnessTransform σ ((q : ℝ)*t) := by
  change smoothWitnessPairing (spectralWitnessDilation σ mass q) (fun y => poissonBesselKernel t y) =
    (mass : ℝ) * smoothWitnessPairing σ (fun y => poissonBesselKernel ((q : ℝ)*t) y)
  rw [spectralWitnessDilation_pairing σ mass hq (poissonBesselKernel_measurable_y t)]
  have he : (fun y : ℝ≥0 => poissonBesselKernel t ((q*y : ℝ≥0) : ℝ)) =
      fun y : ℝ≥0 => poissonBesselKernel ((q : ℝ)*t) y := by
    funext y
    simp only [poissonBesselKernel, NNReal.coe_mul]
    rw [show t*((q : ℝ)*y) = (q : ℝ)*t*y by ring]
  rw [he]

/-- The dilation expands the entire closed gap from [0,1] to [0,1/q]. -/
theorem spectralWitnessDilation_gap (σ : SignedMeasure ℝ≥0) (mass : ℝ≥0)
    {q : ℝ≥0} (hq : 0 < q)
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, poissonWitnessTransform σ t = 0) :
    ∀ t ∈ Icc (0 : ℝ) (q : ℝ)⁻¹, poissonWitnessTransform (spectralWitnessDilation σ mass q) t = 0 := by
  intro t ht
  have hq₀ : 0 < (q : ℝ) := hq
  have ht' : (q : ℝ)*t ∈ Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg hq₀.le ht.1, ?_⟩
    simpa only [mul_inv_cancel₀ hq₀.ne'] using mul_le_mul_of_nonneg_left ht.2 hq₀.le
  rw [spectralWitnessDilation_transform σ mass hq.ne', hgap _ ht', mul_zero]

/-- Exact scaling of the positive power moments of the Jordan variation. -/
theorem spectralWitnessDilation_moment (σ : SignedMeasure ℝ≥0) (mass : ℝ≥0)
    {q : ℝ≥0} (hq : q ≠ 0) (m : ℕ) :
    (∫⁻ y : ℝ≥0, (y : ℝ≥0∞)^m ∂(spectralWitnessDilation σ mass q).totalVariation) =
      (mass : ℝ≥0∞) * (q : ℝ≥0∞)^m * ∫⁻ y : ℝ≥0, (y : ℝ≥0∞)^m ∂σ.totalVariation := by
  have hf : Measurable (fun y : ℝ≥0 => q*y) := by fun_prop
  have hpow : Measurable (fun y : ℝ≥0 => (y : ℝ≥0∞)^m) := by fun_prop
  rw [spectralWitnessDilation_totalVariation σ mass hq, lintegral_smul_measure, lintegral_map hpow hf]
  simp only [ENNReal.coe_mul, mul_pow, lintegral_const_mul _ hpow, mul_assoc]
  rfl

/-- The total variation mass has the exact scale factor mass. -/
theorem spectralWitnessDilation_mass (σ : SignedMeasure ℝ≥0) (mass : ℝ≥0)
    {q : ℝ≥0} (hq : q ≠ 0) :
    (spectralWitnessDilation σ mass q).totalVariation univ = (mass : ℝ≥0∞) * σ.totalVariation univ := by
  have hf : Measurable (fun y : ℝ≥0 => q*y) := by fun_prop
  rw [spectralWitnessDilation_totalVariation σ mass hq, Measure.coe_nnreal_smul_apply,
    Measure.map_apply hf MeasurableSet.univ, preimage_univ]

/-- The actual first moment is scaled by massq. -/
theorem spectralWitnessDilation_firstMoment (σ : SignedMeasure ℝ≥0) (mass : ℝ≥0)
    {q : ℝ≥0} (hq : q ≠ 0) :
    (∫ y : ℝ≥0, (y : ℝ) ∂(spectralWitnessDilation σ mass q).totalVariation) =
      (mass : ℝ) * (q : ℝ) * ∫ y : ℝ≥0, (y : ℝ) ∂σ.totalVariation := by
  have hf : Measurable (fun y : ℝ≥0 => q*y) := by fun_prop
  rw [spectralWitnessDilation_totalVariation σ mass hq, integral_smul_nnreal_measure,
    integral_map hf.aemeasurable NNReal.continuous_coe.aestronglyMeasurable]
  simp only [NNReal.coe_mul, integral_const_mul, NNReal.smul_def, mul_assoc]
  rfl

/-- The first moment remains integrable under positive squared-radius dilation. -/
theorem spectralWitnessDilation_integrable_firstMoment (σ : SignedMeasure ℝ≥0) (mass : ℝ≥0)
    {q : ℝ≥0} (hq : q ≠ 0) (hi : Integrable (fun y : ℝ≥0 => (y : ℝ)) σ.totalVariation) :
    Integrable (fun y : ℝ≥0 => (y : ℝ)) (spectralWitnessDilation σ mass q).totalVariation := by
  have hf : Measurable (fun y : ℝ≥0 => q*y) := by fun_prop
  rw [spectralWitnessDilation_totalVariation σ mass hq]
  apply Integrable.smul_measure_nnreal
  apply (integrable_map_measure NNReal.continuous_coe.aestronglyMeasurable hf.aemeasurable).mpr
  simpa only [Function.comp_def, NNReal.coe_mul] using hi.const_mul (q : ℝ)

private theorem pairing_tendsto_dilation_part (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (q : ℕ → ℝ≥0) (hq : Tendsto q atTop (𝓝 1)) {f : ℝ≥0 → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) :
    Tendsto (fun n => ∫ y, f (q n*y) ∂μ) atTop (𝓝 (∫ y, f y ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro n
    exact (hf.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Filter.Eventually.of_forall fun y => hC (q n*y)
  · exact Filter.Eventually.of_forall fun y => by
      simpa only [Function.comp_def, one_mul] using (hf.tendsto (1*y)).comp (hq.mul_const y)

/-- Weak convergence for bounded continuous tests as both dilation parameters
approach one. -/
theorem spectralWitnessDilation_pairing_tendsto (σ : SignedMeasure ℝ≥0) (mass q : ℕ → ℝ≥0)
    (hq : ∀ n, q n ≠ 0) (hmasslim : Tendsto mass atTop (𝓝 1)) (hqlim : Tendsto q atTop (𝓝 1))
    {f : ℝ≥0 → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) :
    Tendsto (fun n => smoothWitnessPairing (spectralWitnessDilation σ (mass n) (q n)) f)
      atTop (𝓝 (smoothWitnessPairing σ f)) := by
  simp_rw [spectralWitnessDilation_pairing σ _ (hq _) hf.measurable]
  have hmass : Tendsto (fun n => (mass n : ℝ)) atTop (𝓝 1) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hmasslim
  have hp := pairing_tendsto_dilation_part σ.toJordanDecomposition.posPart q hqlim hf hC
  have hn := pairing_tendsto_dilation_part σ.toJordanDecomposition.negPart q hqlim hf hC
  simpa only [smoothWitnessPairing, one_mul] using hmass.mul (hp.sub hn)

private noncomputable def spectralWitnessShrinkSequence (n : ℕ) : ℝ≥0 :=
  (1 - ((n : ℝ)+2)⁻¹).toNNReal

private theorem spectralWitnessShrinkSequence_pos_lt (n : ℕ) :
    0 < spectralWitnessShrinkSequence n ∧ spectralWitnessShrinkSequence n < 1 := by
  have h : (1 : ℝ) < (n : ℝ)+2 := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos : 0 < 1 - ((n : ℝ)+2)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  have he : (spectralWitnessShrinkSequence n : ℝ) = 1 - ((n : ℝ)+2)⁻¹ :=
    Real.coe_toNNReal _ hpos.le
  exact ⟨NNReal.coe_pos.mp (he.symm ▸ hpos), NNReal.coe_lt_coe.mp (he.symm ▸ sub_lt_self _ (by positivity))⟩

private theorem spectralWitnessShrinkSequence_tendsto :
    Tendsto spectralWitnessShrinkSequence atTop (𝓝 1) := by
  have h := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h₁ : Tendsto (fun n : ℕ => 1 - ((n : ℝ)+2)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, sub_zero] using tendsto_const_nhds.sub h
  change Tendsto (fun n : ℕ => (1-((n : ℝ)+2)⁻¹).toNNReal) atTop (𝓝 1)
  simpa only [Function.comp_def, Real.toNNReal_one] using
    (continuous_real_toNNReal.tendsto 1).comp h₁

/-- Every admissible witness can be approximated in a bounded continuous test
while making the variation and any positive finite first-moment budget strict
and opening a larger closed Bessel gap. -/
theorem exists_strictSpectralWitness_near (σ : SignedMeasure ℝ≥0)
    (hTV : σ.totalVariation.real univ ≤ 1)
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, poissonWitnessTransform σ t = 0)
    {f : ℝ≥0 → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : SignedMeasure ℝ≥0, ∃ b : ℝ, 1 < b ∧ τ.totalVariation.real univ < 1 ∧
      (∀ a : ℝ, 0 < a → Integrable (fun y : ℝ≥0 => (y : ℝ)) σ.totalVariation →
        (∫ y : ℝ≥0, (y : ℝ) ∂σ.totalVariation) ≤ a →
        Integrable (fun y : ℝ≥0 => (y : ℝ)) τ.totalVariation ∧
          (∫ y : ℝ≥0, (y : ℝ) ∂τ.totalVariation) < a) ∧
      (∀ t ∈ Icc (0 : ℝ) b, poissonWitnessTransform τ t = 0) ∧
      |smoothWitnessPairing τ f - smoothWitnessPairing σ f| < ε := by
  let q := spectralWitnessShrinkSequence
  have hq₀ (n : ℕ) : 0 < q n := (spectralWitnessShrinkSequence_pos_lt n).1
  have ht := spectralWitnessDilation_pairing_tendsto σ q q (fun n => (hq₀ n).ne')
    spectralWitnessShrinkSequence_tendsto spectralWitnessShrinkSequence_tendsto hf hC
  obtain ⟨n,hn⟩ := (ht.eventually (Metric.ball_mem_nhds _ hε)).exists
  have hqpos : 0 < (q n : ℝ) := hq₀ n
  have hqlt : (q n : ℝ) < 1 := (spectralWitnessShrinkSequence_pos_lt n).2
  let τ := spectralWitnessDilation σ (q n) (q n)
  refine ⟨τ, (q n : ℝ)⁻¹, (one_lt_inv₀ hqpos).mpr hqlt, ?_, ?_,
    spectralWitnessDilation_gap σ (q n) (hq₀ n) hgap, ?_⟩
  · dsimp only [τ]
    rw [measureReal_def, spectralWitnessDilation_mass σ _ (hq₀ n).ne',
      ENNReal.toReal_mul, ENNReal.coe_toReal]
    exact (mul_le_of_le_one_right hqpos.le hTV).trans_lt hqlt
  · intro a ha hi hm
    refine ⟨spectralWitnessDilation_integrable_firstMoment σ _ (hq₀ n).ne' hi, ?_⟩
    dsimp only [τ]
    rw [spectralWitnessDilation_firstMoment σ _ (hq₀ n).ne']
    calc
      _ ≤ (q n : ℝ) * (q n : ℝ) * a := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ (q n : ℝ) * a := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hqpos.le hqlt.le) ha.le
      _ < _ := mul_lt_of_lt_one_left ha hqlt
  · simpa only [τ, Metric.mem_ball, Real.dist_eq] using hn

run_cmd do
  for declaration in #[``smoothWitnessPairing, ``spectralWitnessDilation, ``spectralWitnessDilation_totalVariation,
      ``spectralWitnessDilation_pairing, ``spectralWitnessDilation_transform, ``spectralWitnessDilation_gap,
      ``spectralWitnessDilation_moment, ``spectralWitnessDilation_mass, ``spectralWitnessDilation_firstMoment,
      ``spectralWitnessDilation_integrable_firstMoment, ``spectralWitnessDilation_pairing_tendsto,
      ``exists_strictSpectralWitness_near] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
