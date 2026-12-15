import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.HankelPoisson
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic

/-! Mass scaling and radial shrinking of half-line Bessel witnesses. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap Topology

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

/-- Radius squared divided by four, in the entropy variable. -/
noncomputable def radialWitnessProjection (z : ℂ) : ℝ≥0 := ⟨‖z‖^2/4, by positivity⟩

private theorem radialWitnessProjection_continuous : Continuous radialWitnessProjection :=
  (continuous_norm.pow 2 |>.div_const 4).subtype_mk _

/-- A planar point of squared radius four times the first coordinate. -/
noncomputable def radialWitnessPoint (p : ℝ≥0 × ℝ) : ℂ :=
  (2*Real.sqrt (p.1 : ℝ) : ℝ) * Complex.exp ((p.2 : ℂ)*Complex.I)

private theorem radialWitnessPoint_continuous : Continuous radialWitnessPoint := by
  unfold radialWitnessPoint
  fun_prop

private theorem radialWitnessProjection_point (p : ℝ≥0 × ℝ) :
    radialWitnessProjection (radialWitnessPoint p) = p.1 := by
  apply Subtype.ext
  change ‖radialWitnessPoint p‖^2/4 = (p.1 : ℝ)
  have h : 0 ≤ 2*Real.sqrt (p.1 : ℝ) := by positivity
  rw [radialWitnessPoint, norm_mul, Complex.norm_real, Real.norm_of_nonneg h,
    Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow, Real.sq_sqrt p.1.coe_nonneg]
  ring

/-- The normalized angular law for the radial lift. -/
noncomputable def radialWitnessAngle : Measure ℝ :=
  (ENNReal.ofReal (2*Real.pi))⁻¹ • volume.restrict (Ioc (0 : ℝ) (2*Real.pi))

instance : IsProbabilityMeasure radialWitnessAngle where
  measure_univ := by
    have hp : 0 < 2*Real.pi := by positivity
    rw [radialWitnessAngle, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.inv_mul_cancel ((ENNReal.ofReal_pos.mpr hp).ne') ENNReal.ofReal_ne_top

/-- Radially lift a positive half-line measure by an independent uniform angle. -/
noncomputable def radialWitnessLiftMeasure (μ : Measure ℝ≥0) : Measure ℂ :=
  (μ.prod radialWitnessAngle).map radialWitnessPoint

instance (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : IsFiniteMeasure (radialWitnessLiftMeasure μ) := by
  unfold radialWitnessLiftMeasure
  infer_instance

/-- Projecting a radial lift recovers the original positive measure. -/
theorem radialWitnessLiftMeasure_projection (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    (radialWitnessLiftMeasure μ).map radialWitnessProjection = μ := by
  rw [radialWitnessLiftMeasure, Measure.map_map radialWitnessProjection_continuous.measurable
    radialWitnessPoint_continuous.measurable]
  have he : radialWitnessProjection ∘ radialWitnessPoint = Prod.fst :=
    funext radialWitnessProjection_point
  rw [he, Measure.map_fst_prod, measure_univ, one_smul]

/-- The signed planar lift uses the independent uniform angle on each Jordan
part. -/
noncomputable def radialWitnessLift (σ : SignedMeasure ℝ≥0) : SignedMeasure ℂ :=
  (radialWitnessLiftMeasure σ.toJordanDecomposition.posPart).toSignedMeasure -
    (radialWitnessLiftMeasure σ.toJordanDecomposition.negPart).toSignedMeasure

private theorem radialWitnessLift_jordan (σ : SignedMeasure ℝ≥0) :
    (radialWitnessLift σ).toJordanDecomposition.posPart =
        radialWitnessLiftMeasure σ.toJordanDecomposition.posPart ∧
      (radialWitnessLift σ).toJordanDecomposition.negPart =
        radialWitnessLiftMeasure σ.toJordanDecomposition.negPart := by
  let J := σ.toJordanDecomposition
  let μ := radialWitnessLiftMeasure J.posPart
  let ν := radialWitnessLiftMeasure J.negPart
  have hsing : μ ⟂ₘ ν := by
    obtain ⟨s, hs, hp, hn⟩ := J.mutuallySingular
    have hf := radialWitnessProjection_continuous.measurable
    refine ⟨radialWitnessProjection ⁻¹' s, hf hs, ?_, ?_⟩
    · rwa [← Measure.map_apply hf hs, radialWitnessLiftMeasure_projection]
    · rwa [← preimage_compl, ← Measure.map_apply hf hs.compl, radialWitnessLiftMeasure_projection]
  let J' : JordanDecomposition ℂ := ⟨μ,ν,hsing⟩
  have he : radialWitnessLift σ = J'.toSignedMeasure := rfl
  rw [he, JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  exact ⟨rfl,rfl⟩

/-- The planar signed lift projects back to the half-line witness. -/
theorem radialWitnessLift_projection (σ : SignedMeasure ℝ≥0) :
    (radialWitnessLift σ).map radialWitnessProjection = σ := by
  have hf := radialWitnessProjection_continuous.measurable
  conv_rhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition σ]
  ext s hs
  simp only [VectorMeasure.map_apply _ hf hs, radialWitnessLift, JordanDecomposition.toSignedMeasure]
  rw [Measure.toSignedMeasure_sub_apply (hf hs), Measure.toSignedMeasure_sub_apply hs]
  simp_rw [measureReal_def, ← Measure.map_apply hf hs, radialWitnessLiftMeasure_projection]

/-- Projecting the variation of the radial lift recovers the original
variation as a measure, so the construction preserves total variation. -/
theorem radialWitnessLift_variation_projection (σ : SignedMeasure ℝ≥0) :
    (radialWitnessLift σ).totalVariation.map radialWitnessProjection = σ.totalVariation := by
  obtain ⟨hμ,hν⟩ := radialWitnessLift_jordan σ
  rw [SignedMeasure.totalVariation, hμ, hν, Measure.map_add _ _ radialWitnessProjection_continuous.measurable,
    radialWitnessLiftMeasure_projection, radialWitnessLiftMeasure_projection]
  rfl

/-- The radial lift preserves the total variation mass. -/
theorem radialWitnessLift_totalVariation (σ : SignedMeasure ℝ≥0) :
    (radialWitnessLift σ).totalVariation univ = σ.totalVariation univ := by
  rw [← radialWitnessLift_variation_projection σ,
    Measure.map_apply radialWitnessProjection_continuous.measurable MeasurableSet.univ, preimage_univ]

/-- Exact second moment of the planar lift with respect to its variation. -/
theorem radialWitnessLift_secondMoment (σ : SignedMeasure ℝ≥0) :
    (∫ z, ‖z‖^2 ∂(radialWitnessLift σ).totalVariation) =
      4 * ∫ y : ℝ≥0, (y : ℝ) ∂σ.totalVariation := by
  rw [← radialWitnessLift_variation_projection σ, integral_map
    radialWitnessProjection_continuous.measurable.aemeasurable
    NNReal.continuous_coe.aestronglyMeasurable, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change ‖z‖^2 = 4 * (radialWitnessProjection z : ℝ)
    change ‖z‖^2 = 4 * (‖z‖^2/4)
    ring

/-- The entropy pairing agrees with the planar pairing of the pullback
of the same measurable test. -/
theorem radialWitnessLift_pairing (σ : SignedMeasure ℝ≥0) {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    (∫ z, f (radialWitnessProjection z) ∂(radialWitnessLift σ).toJordanDecomposition.posPart) -
        (∫ z, f (radialWitnessProjection z) ∂(radialWitnessLift σ).toJordanDecomposition.negPart) =
      smoothWitnessPairing σ f := by
  obtain ⟨hμ,hν⟩ := radialWitnessLift_jordan σ
  rw [hμ,hν,smoothWitnessPairing]
  simp_rw [← integral_map radialWitnessProjection_continuous.measurable.aemeasurable
    hf.aestronglyMeasurable, radialWitnessLiftMeasure_projection]

private theorem radialWitnessAngle_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ θ, f θ ∂radialWitnessAngle) =
      (2*Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2*Real.pi), f θ := by
  have hp : 0 < 2*Real.pi := by positivity
  rw [radialWitnessAngle, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le,
    intervalIntegral.integral_of_le hp.le]

private theorem period_two_pi_comp_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f (2*Real.pi)) (a : ℝ) :
    (∫ θ in (0 : ℝ)..(2*Real.pi), f (θ+a)) = ∫ θ in (0 : ℝ)..(2*Real.pi), f θ := by
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm a] using hf.intervalIntegral_add_eq a 0

private theorem radialWitness_sin_average (r : ℝ) :
    (∫ θ in (0 : ℝ)..(2*Real.pi), Real.sin (r*Real.cos θ)) = 0 := by
  let f (θ : ℝ) := Real.sin (r*Real.cos θ)
  have hf : Function.Periodic f (2*Real.pi) := by intro θ; simp [f, Real.cos_add_two_pi]
  have h := period_two_pi_comp_add hf Real.pi
  have he : (fun θ => f (θ+Real.pi)) = fun θ => -f θ := by
    funext θ
    simp [f, Real.cos_add_pi, mul_neg]
  rw [he, intervalIntegral.integral_neg] at h
  linarith

private theorem radialWitness_exp_average (r a : ℝ) :
    (∫ θ in (0 : ℝ)..(2*Real.pi), Complex.exp ((-(r*Real.cos (θ-a)) : ℝ)*Complex.I)) =
      (↑(∫ θ in (0 : ℝ)..(2*Real.pi), Real.cos (r*Real.cos θ)) : ℂ) := by
  let f (θ : ℝ) := Complex.exp ((-(r*Real.cos θ) : ℝ)*Complex.I)
  have hf : Function.Periodic f (2*Real.pi) := by
    intro θ
    unfold f
    rw [Real.cos_add_two_pi]
  have hi : IntervalIntegrable f volume 0 (2*Real.pi) := by
    apply Continuous.intervalIntegrable
    unfold f
    fun_prop
  change (∫ θ in (0 : ℝ)..(2*Real.pi), f (θ-a)) = _
  simp only [sub_eq_add_neg]
  rw [period_two_pi_comp_add hf (-a)]
  apply Complex.ext
  · change RCLike.re (∫ θ in (0 : ℝ)..(2*Real.pi), f θ) = _
    rw [← intervalIntegral.intervalIntegral_re hi, Complex.ofReal_re]
    apply intervalIntegral.integral_congr
    intro θ _
    change (Complex.exp ((-(r*Real.cos θ) : ℝ)*Complex.I)).re = _
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  · change RCLike.im (∫ θ in (0 : ℝ)..(2*Real.pi), f θ) = _
    rw [← intervalIntegral.intervalIntegral_im hi, Complex.ofReal_im]
    trans ∫ θ in (0 : ℝ)..(2*Real.pi), -Real.sin (r*Real.cos θ)
    · apply intervalIntegral.integral_congr
      intro θ _
      change (Complex.exp ((-(r*Real.cos θ) : ℝ)*Complex.I)).im = _
      rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    · rw [intervalIntegral.integral_neg, radialWitness_sin_average, neg_zero]

/-- The Fourier phase on the plane with the manuscript's convention. -/
noncomputable def radialWitnessFourierPhase (ξ z : ℂ) : ℂ :=
  Complex.exp ((-(star ξ * z).re : ℝ)*Complex.I)

private theorem radialWitnessFourierPhase_continuous (ξ : ℂ) :
    Continuous (radialWitnessFourierPhase ξ) := by
  unfold radialWitnessFourierPhase
  fun_prop

private theorem radialWitnessFourierPhase_norm (ξ z : ℂ) :
    ‖radialWitnessFourierPhase ξ z‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem radialWitnessPoint_phase (ξ : ℂ) (y : ℝ≥0) (θ : ℝ) :
    radialWitnessFourierPhase ξ (radialWitnessPoint (y,θ)) =
      Complex.exp ((-(2*Real.sqrt (y : ℝ)*‖ξ‖*Real.cos (θ-ξ.arg)) : ℝ)*Complex.I) := by
  unfold radialWitnessFourierPhase
  have he : (star ξ * radialWitnessPoint (y,θ)).re =
      2*Real.sqrt (y : ℝ)*‖ξ‖*Real.cos (θ-ξ.arg) := by
    change ((starRingEnd ℂ ξ) * ((2*Real.sqrt (y : ℝ) : ℝ) *
      Complex.exp ((θ : ℂ)*Complex.I))).re = _
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      ← Complex.norm_mul_cos_arg ξ, ← Complex.norm_mul_sin_arg ξ, Real.cos_sub]
    ring
  rw [he]

private theorem radialWitnessFourierPhase_angle (ξ : ℂ) (y : ℝ≥0) :
    (∫ θ, radialWitnessFourierPhase ξ (radialWitnessPoint (y,θ)) ∂radialWitnessAngle) =
      (poissonBesselKernel (‖ξ‖^2) y : ℂ) := by
  have hprod : 2*Real.sqrt ((‖ξ‖^2)*(y : ℝ)) = 2*Real.sqrt (y : ℝ)*‖ξ‖ := by
    rw [Real.sqrt_mul (sq_nonneg ‖ξ‖), Real.sqrt_sq (norm_nonneg ξ)]
    ring
  rw [radialWitnessAngle_integral]
  simp_rw [radialWitnessPoint_phase]
  rw [radialWitness_exp_average, poissonBesselKernel, hprod]
  simp only [Complex.real_smul, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

private theorem radialWitnessLiftMeasure_fourier (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (ξ : ℂ) :
    (∫ z, radialWitnessFourierPhase ξ z ∂radialWitnessLiftMeasure μ) =
      (↑(∫ y : ℝ≥0, poissonBesselKernel (‖ξ‖^2) y ∂μ) : ℂ) := by
  let F (p : ℝ≥0 × ℝ) := radialWitnessFourierPhase ξ (radialWitnessPoint p)
  have hφ := radialWitnessFourierPhase_continuous ξ
  have hF : Integrable F (μ.prod radialWitnessAngle) := by
    refine (integrable_const (1 : ℝ)).mono' (hφ.comp radialWitnessPoint_continuous).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p => (radialWitnessFourierPhase_norm ξ _).le
  rw [radialWitnessLiftMeasure, integral_map radialWitnessPoint_continuous.measurable.aemeasurable
    hφ.aestronglyMeasurable]
  change (∫ p, F p ∂μ.prod radialWitnessAngle) = _
  rw [integral_prod F hF, ← integral_complex_ofReal]
  exact integral_congr_ae (Filter.Eventually.of_forall (radialWitnessFourierPhase_angle ξ))

/-- The actual two-dimensional Fourier transform of the signed radial lift
is the Bessel transform evaluated at the squared frequency norm. -/
theorem radialWitnessLift_fourier (σ : SignedMeasure ℝ≥0) (ξ : ℂ) :
    (∫ z, radialWitnessFourierPhase ξ z ∂(radialWitnessLift σ).toJordanDecomposition.posPart) -
        (∫ z, radialWitnessFourierPhase ξ z ∂(radialWitnessLift σ).toJordanDecomposition.negPart) =
      (poissonWitnessTransform σ (‖ξ‖^2) : ℂ) := by
  obtain ⟨hμ,hν⟩ := radialWitnessLift_jordan σ
  rw [hμ, hν, radialWitnessLiftMeasure_fourier, radialWitnessLiftMeasure_fourier,
    poissonWitnessTransform, Complex.ofReal_sub]

/-- The convolution of two planar positive measures. -/
noncomputable def planarWitnessConvolutionMeasure (μ κ : Measure ℂ) : Measure ℂ :=
  (μ.prod κ).map (fun p : ℂ × ℂ => p.1+p.2)

instance (μ κ : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure κ] :
    IsFiniteMeasure (planarWitnessConvolutionMeasure μ κ) := by
  unfold planarWitnessConvolutionMeasure
  infer_instance

/-- Convolving a signed planar witness with a finite positive measure. -/
noncomputable def planarWitnessConvolution (σ : SignedMeasure ℂ) (κ : Measure ℂ)
    [IsFiniteMeasure κ] : SignedMeasure ℂ :=
  (planarWitnessConvolutionMeasure σ.toJordanDecomposition.posPart κ).toSignedMeasure -
    (planarWitnessConvolutionMeasure σ.toJordanDecomposition.negPart κ).toSignedMeasure

/-- Variation contracts against the positive convolution of the original
variation measure. -/
theorem planarWitnessConvolution_variation_le (σ : SignedMeasure ℂ) (κ : Measure ℂ)
    [IsFiniteMeasure κ] :
    (planarWitnessConvolution σ κ).totalVariation ≤
      planarWitnessConvolutionMeasure σ.totalVariation κ := by
  rw [SignedMeasure.totalVariation_eq_variation, planarWitnessConvolution]
  have h := VectorMeasure.variation_sub_le
    (μ := (planarWitnessConvolutionMeasure σ.toJordanDecomposition.posPart κ).toSignedMeasure)
    (ν := (planarWitnessConvolutionMeasure σ.toJordanDecomposition.negPart κ).toSignedMeasure)
  rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure] at h
  refine h.trans_eq ?_
  unfold planarWitnessConvolutionMeasure SignedMeasure.totalVariation
  rw [Measure.add_prod, Measure.map_add]
  fun_prop

/-- Convolution with a probability kernel preserves the variation mass bound. -/
theorem planarWitnessConvolution_mass_le (σ : SignedMeasure ℂ) (κ : Measure ℂ)
    [IsProbabilityMeasure κ] :
    (planarWitnessConvolution σ κ).totalVariation univ ≤ σ.totalVariation univ := by
  have h := planarWitnessConvolution_variation_le σ κ univ
  rw [planarWitnessConvolutionMeasure, Measure.map_apply (by fun_prop :
    Measurable (fun p : ℂ × ℂ => p.1+p.2)) MeasurableSet.univ, preimage_univ,
    ← univ_prod_univ, Measure.prod_prod, (measure_univ (μ := κ)), mul_one] at h
  exact h

private theorem planarWitnessConvolutionMeasure_secondMoment (μ κ : Measure ℂ)
    [IsFiniteMeasure μ] [IsProbabilityMeasure κ]
    (hμ : Integrable (fun x : ℂ => ‖x‖^2) μ) (hκ : Integrable (fun z : ℂ => ‖z‖^2) κ)
    (hk : ∫ z, z ∂κ = 0) :
    Integrable (fun z : ℂ => ‖z‖^2) (planarWitnessConvolutionMeasure μ κ) ∧
      (∫ z, ‖z‖^2 ∂planarWitnessConvolutionMeasure μ κ) =
        (∫ x, ‖x‖^2 ∂μ) + μ.real univ * ∫ z, ‖z‖^2 ∂κ := by
  let addMap (p : ℂ × ℂ) := p.1+p.2
  let G (p : ℂ × ℂ) := ‖addMap p‖^2
  have ha : Measurable addMap := by unfold addMap; fun_prop
  have hF : Integrable G (μ.prod κ) := by
    have hC : Continuous G := by unfold G addMap; fun_prop
    apply ((hμ.comp_fst κ).add (hκ.comp_snd μ)).const_mul 2 |>.mono' hC.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change ‖p.1+p.2‖^2 ≤ 2*(‖p.1‖^2+‖p.2‖^2)
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans (by nlinarith [sq_nonneg (‖p.1‖-‖p.2‖)])
  have hir : AEStronglyMeasurable (fun z : ℂ => ‖z‖^2) (planarWitnessConvolutionMeasure μ κ) :=
    (continuous_norm.pow 2).aestronglyMeasurable
  refine ⟨(integrable_map_measure hir ha.aemeasurable).mpr hF,?_⟩
  have hk' : Integrable (fun z : ℂ => z) κ := by
    apply ((integrable_const (1 : ℝ)).add hκ).mono' continuous_id.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      change ‖z‖ ≤ 1+‖z‖^2
      nlinarith [sq_nonneg (‖z‖-1)]
  have hinner (x : ℂ) : (∫ z, ‖x+z‖^2 ∂κ) = ‖x‖^2 + ∫ z, ‖z‖^2 ∂κ := by
    let f (z : ℂ) := (star x * z).re
    have hf : Integrable f κ := (hk'.const_mul (star x)).re
    have hf0 : (∫ z, f z ∂κ) = 0 := by
      change (∫ z, RCLike.re (star x * z) ∂κ) = 0
      rw [integral_re (hk'.const_mul (star x)), integral_const_mul, hk, mul_zero]
      rfl
    have he (z : ℂ) : ‖x+z‖^2 = ‖x‖^2 + ‖z‖^2 + 2*f z := by
      change ‖x+z‖^2 = ‖x‖^2 + ‖z‖^2 + 2*((starRingEnd ℂ x) * z).re
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [he]
    have hc : Integrable (fun _ : ℂ => ‖x‖^2) κ := integrable_const _
    have hA : Integrable (fun z : ℂ => ‖x‖^2 + ‖z‖^2) κ := hc.add hκ
    have h₂ : Integrable (fun z : ℂ => 2*f z) κ := hf.const_mul 2
    rw [integral_add hA h₂, integral_add hc hκ, integral_const_mul, hf0, mul_zero, add_zero,
      integral_const]
    simp
  rw [planarWitnessConvolutionMeasure, integral_map ha.aemeasurable hir]
  change (∫ p, G p ∂μ.prod κ) = _
  rw [integral_prod G hF]
  change (∫ x, (∫ z, ‖x+z‖^2 ∂κ) ∂μ) = _
  simp_rw [hinner]
  rw [integral_add hμ (integrable_const _), integral_const, smul_eq_mul]

/-- A centered probability convolution adds at most its second moment times
the original variation mass to the weighted variation of the witness. -/
theorem planarWitnessConvolution_secondMoment_le (σ : SignedMeasure ℂ) (κ : Measure ℂ)
    [IsProbabilityMeasure κ] (hσ : Integrable (fun x : ℂ => ‖x‖^2) σ.totalVariation)
    (hκ : Integrable (fun z : ℂ => ‖z‖^2) κ) (hk : ∫ z, z ∂κ = 0) :
    Integrable (fun z : ℂ => ‖z‖^2) (planarWitnessConvolution σ κ).totalVariation ∧
    (∫ z, ‖z‖^2 ∂(planarWitnessConvolution σ κ).totalVariation) ≤
      (∫ x, ‖x‖^2 ∂σ.totalVariation) + σ.totalVariation.real univ * ∫ z, ‖z‖^2 ∂κ := by
  have h := planarWitnessConvolutionMeasure_secondMoment σ.totalVariation κ hσ hκ hk
  have hv := planarWitnessConvolution_variation_le σ κ
  exact ⟨h.1.mono_measure hv, (integral_mono_measure hv
    (Filter.Eventually.of_forall fun z => sq_nonneg ‖z‖) h.1).trans_eq h.2⟩

private theorem radialWitnessFourierPhase_add (ξ x z : ℂ) :
    radialWitnessFourierPhase ξ (x+z) =
      radialWitnessFourierPhase ξ x * radialWitnessFourierPhase ξ z := by
  unfold radialWitnessFourierPhase
  rw [← Complex.exp_add, mul_add, Complex.add_re, neg_add, Complex.ofReal_add, add_mul]

private theorem radialWitnessFourierPhase_integrable (μ : Measure ℂ) [IsFiniteMeasure μ] (ξ : ℂ) :
    Integrable (radialWitnessFourierPhase ξ) μ :=
  (integrable_const (1 : ℝ)).mono' (radialWitnessFourierPhase_continuous ξ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => (radialWitnessFourierPhase_norm _ _).le)

/-- The Fourier transform of a signed planar measure, with no 2π in its
phase. -/
noncomputable def planarWitnessFourier (σ : SignedMeasure ℂ) (ξ : ℂ) : ℂ :=
  ∫ᵛ z, radialWitnessFourierPhase ξ z ∂<•σ

private theorem planarWitnessFourier_eq_jordan (σ : SignedMeasure ℂ) (ξ : ℂ) :
    planarWitnessFourier σ ξ =
      (∫ z, radialWitnessFourierPhase ξ z ∂σ.toJordanDecomposition.posPart) -
        ∫ z, radialWitnessFourierPhase ξ z ∂σ.toJordanDecomposition.negPart := by
  let J := σ.toJordanDecomposition
  have hμ : J.posPart.toSignedMeasure.Integrable (radialWitnessFourierPhase ξ) := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact radialWitnessFourierPhase_integrable _ _
  have hν : J.negPart.toSignedMeasure.Integrable (radialWitnessFourierPhase ξ) := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact radialWitnessFourierPhase_integrable _ _
  unfold planarWitnessFourier
  conv_lhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition σ]
  change (∫ᵛ z, radialWitnessFourierPhase ξ z ∂<•(J.posPart.toSignedMeasure - J.negPart.toSignedMeasure)) = _
  rw [VectorMeasure.integral_sub_vectorMeasure hμ hν, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]

/-- In the signed Fourier representation, the radial lift transforms a
half-line Bessel spectrum into a radial spectrum in the plane. -/
theorem planarWitnessFourier_radialWitnessLift (σ : SignedMeasure ℝ≥0) (ξ : ℂ) :
    planarWitnessFourier (radialWitnessLift σ) ξ = (poissonWitnessTransform σ (‖ξ‖^2) : ℂ) := by
  rw [planarWitnessFourier_eq_jordan, radialWitnessLift_fourier]

private theorem planarWitnessConvolutionMeasure_fourier (μ κ : Measure ℂ)
    [IsFiniteMeasure μ] [IsFiniteMeasure κ] (ξ : ℂ) :
    (∫ z, radialWitnessFourierPhase ξ z ∂planarWitnessConvolutionMeasure μ κ) =
      (∫ z, radialWitnessFourierPhase ξ z ∂μ) * ∫ z, radialWitnessFourierPhase ξ z ∂κ := by
  have ha : Measurable (fun p : ℂ × ℂ => p.1+p.2) := by fun_prop
  rw [planarWitnessConvolutionMeasure, integral_map ha.aemeasurable
    (radialWitnessFourierPhase_continuous ξ).aestronglyMeasurable]
  simp_rw [radialWitnessFourierPhase_add]
  exact integral_prod_mul _ _

/-- Convolving the witness multiplies its Fourier transform by the positive
kernel's transform. -/
theorem planarWitnessConvolution_fourier (σ : SignedMeasure ℂ) (κ : Measure ℂ)
    [IsFiniteMeasure κ] (ξ : ℂ) :
    planarWitnessFourier (planarWitnessConvolution σ κ) ξ =
      planarWitnessFourier σ ξ * ∫ z, radialWitnessFourierPhase ξ z ∂κ := by
  let μ := planarWitnessConvolutionMeasure σ.toJordanDecomposition.posPart κ
  let ν := planarWitnessConvolutionMeasure σ.toJordanDecomposition.negPart κ
  have hμ : μ.toSignedMeasure.Integrable (radialWitnessFourierPhase ξ) := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact radialWitnessFourierPhase_integrable _ _
  have hν : ν.toSignedMeasure.Integrable (radialWitnessFourierPhase ξ) := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact radialWitnessFourierPhase_integrable _ _
  conv_rhs => rw [planarWitnessFourier_eq_jordan]
  change (∫ᵛ z, radialWitnessFourierPhase ξ z ∂<•(μ.toSignedMeasure - ν.toSignedMeasure)) = _
  rw [VectorMeasure.integral_sub_vectorMeasure hμ hν, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]
  dsimp only [μ,ν]
  rw [planarWitnessConvolutionMeasure_fourier, planarWitnessConvolutionMeasure_fourier, sub_mul]

/-- Band-limited smoothing preserves a disk gap and confines the remaining
Fourier support to the corresponding closed annulus. -/
theorem planarWitnessConvolution_fourier_support (σ : SignedMeasure ℂ) (κ : Measure ℂ)
    [IsFiniteMeasure κ] {b B : ℝ}
    (hgap : ∀ ξ : ℂ, ‖ξ‖ ≤ b → planarWitnessFourier σ ξ = 0)
    (hband : ∀ ξ : ℂ, B < ‖ξ‖ → (∫ z, radialWitnessFourierPhase ξ z ∂κ) = 0) :
    tsupport (planarWitnessFourier (planarWitnessConvolution σ κ)) ⊆ {ξ : ℂ | ‖ξ‖ ∈ Icc b B} := by
  apply closure_minimal _ (isClosed_Icc.preimage continuous_norm)
  intro ξ hξ
  rw [Function.mem_support] at hξ
  have hb : b ≤ ‖ξ‖ := by
    by_contra! h
    exact hξ (by rw [planarWitnessConvolution_fourier, hgap ξ h.le, zero_mul])
  have hB : ‖ξ‖ ≤ B := by
    by_contra! h
    exact hξ (by rw [planarWitnessConvolution_fourier, hband ξ h, mul_zero])
  exact ⟨hb,hB⟩

/-- The pushforward of the smoothing kernel by spatial dilation. -/
noncomputable def planarWitnessScaleKernel (κ : Measure ℂ) (δ : ℝ) : Measure ℂ :=
  κ.map (fun z => δ • z)

instance (κ : Measure ℂ) [IsProbabilityMeasure κ] (δ : ℝ) :
    IsProbabilityMeasure (planarWitnessScaleKernel κ δ) := by
  unfold planarWitnessScaleKernel
  infer_instance

/-- Spatial scaling preserves centering and multiplies the kernel's second
moment by the square of the scale. -/
theorem planarWitnessScaleKernel_moments (κ : Measure ℂ) (δ : ℝ)
    (hκ : Integrable (fun z : ℂ => ‖z‖^2) κ) (hk : ∫ z, z ∂κ = 0) :
    (∫ z, z ∂planarWitnessScaleKernel κ δ) = 0 ∧
      Integrable (fun z : ℂ => ‖z‖^2) (planarWitnessScaleKernel κ δ) ∧
      (∫ z, ‖z‖^2 ∂planarWitnessScaleKernel κ δ) = δ^2 * ∫ z, ‖z‖^2 ∂κ := by
  have hm : Measurable (fun z : ℂ => δ • z) := by fun_prop
  have he (z : ℂ) : ‖δ • z‖^2 = δ^2 * ‖z‖^2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hId : Continuous (fun z : ℂ => z) := continuous_id
  have hNorm : Continuous (fun z : ℂ => ‖z‖^2) := continuous_norm.pow 2
  unfold planarWitnessScaleKernel
  refine ⟨?_,?_,?_⟩
  · rw [integral_map hm.aemeasurable hId.aestronglyMeasurable, integral_smul, hk, smul_zero]
  · apply (integrable_map_measure hNorm.aestronglyMeasurable hm.aemeasurable).mpr
    change Integrable (fun z : ℂ => ‖δ • z‖^2) κ
    simpa only [he] using hκ.const_mul (δ^2)
  · rw [integral_map hm.aemeasurable hNorm.aestronglyMeasurable]
    simp_rw [he]
    rw [integral_const_mul]

/-- The variation cost of the scaled centered convolution is at most
δ² times the kernel second moment times the original variation mass. -/
theorem planarWitnessConvolution_scaled_secondMoment_le (σ : SignedMeasure ℂ) (κ : Measure ℂ)
    [IsProbabilityMeasure κ] (δ : ℝ) (hσ : Integrable (fun z : ℂ => ‖z‖^2) σ.totalVariation)
    (hκ : Integrable (fun z : ℂ => ‖z‖^2) κ) (hk : ∫ z, z ∂κ = 0) :
    (∫ z, ‖z‖^2 ∂(planarWitnessConvolution σ (planarWitnessScaleKernel κ δ)).totalVariation) ≤
      (∫ z, ‖z‖^2 ∂σ.totalVariation) +
        δ^2 * (∫ z, ‖z‖^2 ∂κ) * σ.totalVariation.real univ := by
  obtain ⟨h₁,h₂,h₃⟩ := planarWitnessScaleKernel_moments κ δ hκ hk
  have h := (planarWitnessConvolution_secondMoment_le σ (planarWitnessScaleKernel κ δ) hσ h₂ h₁).2
  rw [h₃] at h
  linarith

private theorem planarWitnessConvolutionMeasure_scale_test (μ κ : Measure ℂ)
    [IsFiniteMeasure μ] [IsProbabilityMeasure κ] (δ : ℝ)
    {f : ℂ → ℝ} (hf : Measurable f) :
    (∫ z, f z ∂planarWitnessConvolutionMeasure μ (planarWitnessScaleKernel κ δ)) =
      ∫ p : ℂ × ℂ, f (p.1+δ • p.2) ∂μ.prod κ := by
  have hm : Measurable (fun z : ℂ => δ • z) := by fun_prop
  have ha : Measurable (fun p : ℂ × ℂ => p.1+p.2) := by fun_prop
  unfold planarWitnessConvolutionMeasure planarWitnessScaleKernel
  have hmap := Measure.map_prod_map μ κ (measurable_id : Measurable (id : ℂ → ℂ)) hm
  rw [Measure.map_id] at hmap
  rw [hmap, Measure.map_map ha (measurable_id.prodMap hm)]
  exact integral_map (ha.comp (measurable_id.prodMap hm)).aemeasurable hf.aestronglyMeasurable

private theorem planarWitnessConvolutionMeasure_scale_tendsto (μ κ : Measure ℂ)
    [IsFiniteMeasure μ] [IsProbabilityMeasure κ]
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {f : ℂ → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun n => ∫ z, f z ∂planarWitnessConvolutionMeasure μ (planarWitnessScaleKernel κ (δ n)))
      atTop (𝓝 (∫ z, f z ∂μ)) := by
  simp_rw [planarWitnessConvolutionMeasure_scale_test μ κ _ hf.measurable]
  have hF : Tendsto (fun n => ∫ p : ℂ × ℂ, f (p.1 + δ n • p.2) ∂μ.prod κ)
      atTop (𝓝 (∫ p : ℂ × ℂ, f p.1 ∂μ.prod κ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · intro n
      apply Continuous.aestronglyMeasurable
      exact hf.comp (by fun_prop)
    · exact integrable_const _
    · exact fun n => Filter.Eventually.of_forall fun p => hC _
    · exact Filter.Eventually.of_forall fun p => by
        have hp : Tendsto (fun n => p.1 + δ n • p.2) atTop (𝓝 p.1) := by
          have hprod : Tendsto (fun n : ℕ => δ n • p.2) atTop (𝓝 ((0 : ℝ) • p.2)) :=
            hδ.smul (tendsto_const_nhds (x := p.2))
          simpa only [zero_smul, add_zero] using (tendsto_const_nhds (x := p.1)).add hprod
        exact (hf.tendsto p.1).comp hp
  have he : (∫ p : ℂ × ℂ, f p.1 ∂μ.prod κ) = ∫ z, f z ∂μ := by
    rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
      Measure.map_fst_prod, measure_univ, one_smul]
  rwa [he] at hF

private theorem planarWitness_signedBoundedIntegrable (σ : SignedMeasure ℂ)
    {f : ℂ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : σ.Integrable f := by
  rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation σ]
  exact (integrable_const C).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hC)

/-- As the scale tends to zero, the convolution converges against each bounded
continuous test in the actual signed measure pairing. -/
theorem planarWitnessConvolution_scaled_pairing_tendsto (σ : SignedMeasure ℂ) (κ : Measure ℂ)
    [IsProbabilityMeasure κ] {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {f : ℂ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun n => ∫ᵛ x, f x ∂<•planarWitnessConvolution σ (planarWitnessScaleKernel κ (δ n)))
      atTop (𝓝 (∫ᵛ x, f x ∂<•σ)) := by
  let p := σ.toJordanDecomposition.posPart
  let q := σ.toJordanDecomposition.negPart
  have hgoal : (∫ᵛ x, f x ∂<•σ) = (∫ z, f z ∂p) - ∫ z, f z ∂q := by
    conv_lhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition σ]
    change (∫ᵛ x, f x ∂<•(p.toSignedMeasure - q.toSignedMeasure)) = _
    rw [VectorMeasure.integral_sub_vectorMeasure
      (planarWitness_signedBoundedIntegrable _ hf.measurable hC)
      (planarWitness_signedBoundedIntegrable _ hf.measurable hC),
      VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  have he (n : ℕ) :
      (∫ᵛ x, f x ∂<•planarWitnessConvolution σ (planarWitnessScaleKernel κ (δ n))) =
        (∫ z, f z ∂planarWitnessConvolutionMeasure p (planarWitnessScaleKernel κ (δ n))) -
          ∫ z, f z ∂planarWitnessConvolutionMeasure q (planarWitnessScaleKernel κ (δ n)) := by
    unfold planarWitnessConvolution
    rw [VectorMeasure.integral_sub_vectorMeasure
      (planarWitness_signedBoundedIntegrable _ hf.measurable hC)
      (planarWitness_signedBoundedIntegrable _ hf.measurable hC),
      VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  simp_rw [he, hgoal]
  exact (planarWitnessConvolutionMeasure_scale_tendsto p κ hδ hf hC).sub
    (planarWitnessConvolutionMeasure_scale_tendsto q κ hδ hf hC)

/-- Multiply a signed planar measure by a real spatial profile. -/
noncomputable def planarWitnessTaper (σ : SignedMeasure ℂ) (ψ : ℂ → ℝ) : SignedMeasure ℂ :=
  σ.withDensity ψ (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip

/-- The exact Jordan variation density of the tapered witness. -/
theorem planarWitnessTaper_variation (σ : SignedMeasure ℂ) {ψ : ℂ → ℝ}
    (hψ : σ.Integrable ψ) :
    (planarWitnessTaper σ ψ).totalVariation =
      σ.totalVariation.withDensity (fun z => ‖ψ z‖ₑ) := by
  simp only [SignedMeasure.totalVariation_eq_variation, planarWitnessTaper]
  rw [VectorMeasure.variation_withDensity hψ, VectorMeasure.variation_transpose_lsmul_flip]
  intro x y
  simp [mul_comm]

/-- A profile bounded by one only reduces the variation as a measure. -/
theorem planarWitnessTaper_variation_le (σ : SignedMeasure ℂ) {ψ : ℂ → ℝ}
    (hψ : Measurable ψ) (hbound : ∀ z, ‖ψ z‖ ≤ 1) :
    (planarWitnessTaper σ ψ).totalVariation ≤ σ.totalVariation := by
  have hi := planarWitness_signedBoundedIntegrable σ hψ hbound
  rw [planarWitnessTaper_variation σ hi]
  conv_rhs => rw [← withDensity_one (μ := σ.totalVariation)]
  apply withDensity_mono
  exact Filter.Eventually.of_forall fun z => by
    change ‖ψ z‖ₑ ≤ 1
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hbound z)

/-- Rapid decay of the multiplier gives all variation moments even for a
witness that only started with finite mass. -/
theorem planarWitnessTaper_allMoments (σ : SignedMeasure ℂ) {ψ : ℂ → ℝ}
    (hψ : Measurable ψ) (hbound : ∀ z, ‖ψ z‖ ≤ 1)
    (hdecay : ∀ m : ℕ, ∃ C : ℝ, ∀ z, ‖ψ z‖ * ‖z‖^m ≤ C) (m : ℕ) :
    Integrable (fun z => ‖z‖^m) (planarWitnessTaper σ ψ).totalVariation := by
  obtain ⟨C,hC⟩ := hdecay m
  rw [planarWitnessTaper_variation σ (planarWitness_signedBoundedIntegrable σ hψ hbound)]
  apply (integrable_withDensity_iff_integrable_smul' hψ.eNorm
    (Filter.Eventually.of_forall fun _ => ENNReal.coe_lt_top)).mpr
  refine (integrable_const C).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact (hψ.eNorm.ennreal_toReal.mul (continuous_norm.pow m).measurable).aestronglyMeasurable
  · rw [smul_eq_mul, toReal_eNorm, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))]
    exact hC z

private theorem taperPositiveFinite (μ : Measure ℂ) {ψ : ℂ → ℝ}
    (hi : Integrable ψ μ) :
    IsFiniteMeasure (μ.withDensity fun z => ENNReal.ofReal (ψ z)) := by
  apply isFiniteMeasure_withDensity
  have he : (∫⁻ z, ENNReal.ofReal (ψ z) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (max (ψ z) 0) ∂μ := by simp
  have hp : Integrable (fun z => max (ψ z) 0) μ := hi.pos_part
  rw [he, ← ofReal_integral_eq_lintegral_ofReal hp (Filter.Eventually.of_forall fun _ => le_max_right _ _)]
  exact ENNReal.ofReal_ne_top

private theorem planarWitnessPositiveTaper_eq (μ : Measure ℂ)
    {ψ : ℂ → ℝ} (hψ : Measurable ψ) (hi : Integrable ψ μ) :
    haveI := taperPositiveFinite μ hi
    haveI := taperPositiveFinite μ (ψ := fun z => -ψ z) hi.neg
    μ.withDensityᵥ ψ = (μ.withDensity fun z => ENNReal.ofReal (ψ z)).toSignedMeasure -
      (μ.withDensity fun z => ENNReal.ofReal (-ψ z)).toSignedMeasure := by
  let instP : IsFiniteMeasure (μ.withDensity fun z => ENNReal.ofReal (ψ z)) :=
    taperPositiveFinite μ hi
  let instQ : IsFiniteMeasure (μ.withDensity fun z => ENNReal.ofReal (-ψ z)) :=
    taperPositiveFinite μ (ψ := fun z => -ψ z) hi.neg
  ext s hs
  rw [withDensityᵥ_apply hi hs, Measure.toSignedMeasure_sub_apply hs]
  have hp : ((μ.withDensity fun z => ENNReal.ofReal (ψ z)).real s) =
      ∫ z in s, max (ψ z) 0 ∂μ := by
    have hm : Measurable (fun z => max (ψ z) 0) := hψ.max measurable_const
    rw [measureReal_def, withDensity_apply _ hs,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun z => le_max_right (ψ z) 0))
        hm.aestronglyMeasurable]
    simp
  have hn : ((μ.withDensity fun z => ENNReal.ofReal (-ψ z)).real s) =
      ∫ z in s, max (-ψ z) 0 ∂μ := by
    have hm : Measurable (fun z => max (-ψ z) 0) := hψ.neg.max measurable_const
    rw [measureReal_def, withDensity_apply _ hs,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun z => le_max_right (-ψ z) 0))
        hm.aestronglyMeasurable]
    simp
  have hpos : Integrable (fun z => max (ψ z) 0) (μ.restrict s) := hi.pos_part.restrict
  have hneg : Integrable (fun z => max (-ψ z) 0) (μ.restrict s) := hi.neg.pos_part.restrict
  rw [hp,hn, ← integral_sub hpos hneg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change ψ z = max (ψ z) 0 - max (-ψ z) 0
    by_cases hz : 0 ≤ ψ z
    · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), sub_zero]
    · have hzn := neg_pos.mpr (lt_of_not_ge hz)
      rw [max_eq_right (le_of_not_ge hz), max_eq_left hzn.le, zero_sub, neg_neg]

private theorem signedPlanar_integrable_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (σ : SignedMeasure ℂ) {f : ℂ → E} (hf : Measurable f) {C : ℝ}
    (hC : ∀ z, ‖f z‖ ≤ C) : σ.Integrable f := by
  rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation σ]
  exact (integrable_const C).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hC)

private theorem planarWitnessPositiveTaper_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (μ : Measure ℂ)
    {ψ : ℂ → ℝ} (hψ : Measurable ψ) (hi : Integrable ψ μ) {f : ℂ → E} (hf : Measurable f) {C : ℝ}
    (hC : ∀ z, ‖f z‖ ≤ C) :
    (∫ᵛ z, f z ∂<•(μ.withDensityᵥ ψ)) = ∫ z, ψ z • f z ∂μ := by
  let p := μ.withDensity (fun z => ENNReal.ofReal (ψ z))
  let q := μ.withDensity (fun z => ENNReal.ofReal (-ψ z))
  let instP : IsFiniteMeasure p := taperPositiveFinite μ hi
  let instQ : IsFiniteMeasure q := taperPositiveFinite μ (ψ := fun z => -ψ z) hi.neg
  have he : μ.withDensityᵥ ψ = p.toSignedMeasure - q.toSignedMeasure :=
    planarWitnessPositiveTaper_eq μ hψ hi
  rw [he, VectorMeasure.integral_sub_vectorMeasure (signedPlanar_integrable_bounded _ hf hC)
    (signedPlanar_integrable_bounded _ hf hC), VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]
  dsimp only [p,q]
  have hnMeas : Measurable (fun z => ENNReal.ofReal (-ψ z)) := hψ.neg.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hψ.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hnMeas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal']
  have hmax (z : ℂ) : max (ψ z) 0 - max (-ψ z) 0 = ψ z := by
    by_cases hz : 0 ≤ ψ z
    · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), sub_zero]
    · have hzn := neg_pos.mpr (lt_of_not_ge hz)
      rw [max_eq_right (le_of_not_ge hz), max_eq_left hzn.le, zero_sub, neg_neg]
  have hInt {g : ℂ → ℝ} (hg : Measurable g) (hgI : Integrable g μ) :
      Integrable (fun z => g z • f z) μ := by
    have hI : Integrable (fun z => ‖g z‖ * C) μ := hgI.norm.mul_const C
    refine hI.mono' (hg.smul hf).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _)
  have hmP : Measurable (fun z => max (ψ z) 0) := hψ.max measurable_const
  have hmQ : Measurable (fun z => max (-ψ z) 0) := hψ.neg.max measurable_const
  rw [← integral_sub (hInt hmP hi.pos_part) (hInt hmQ hi.neg.pos_part)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change max (ψ z) 0 • f z - max (-ψ z) 0 • f z = ψ z • f z
    rw [← sub_smul, hmax]

private theorem planarWitnessTaper_eq_difference (σ : SignedMeasure ℂ) {ψ : ℂ → ℝ}
    (hψ : Measurable ψ) (hbound : ∀ z, ‖ψ z‖ ≤ 1) :
    planarWitnessTaper σ ψ =
      σ.toJordanDecomposition.posPart.withDensityᵥ ψ - σ.toJordanDecomposition.negPart.withDensityᵥ ψ := by
  let p := σ.toJordanDecomposition.posPart
  let q := σ.toJordanDecomposition.negPart
  have hp : p.toSignedMeasure.Integrable ψ := signedPlanar_integrable_bounded _ hψ hbound
  have hq : q.toSignedMeasure.Integrable ψ := signedPlanar_integrable_bounded _ hψ hbound
  ext s hs
  have hI := signedPlanar_integrable_bounded σ hψ hbound
  rw [planarWitnessTaper, VectorMeasure.withDensity_apply hI]
  have hps : Integrable ψ p := by
    rwa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] at hp
  have hqs : Integrable ψ q := by
    rwa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] at hq
  change (∫ᵛ z in s, ψ z ∂<•σ) = (p.withDensityᵥ ψ - q.withDensityᵥ ψ) s
  conv_lhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition σ]
  change (∫ᵛ z, ψ z ∂<•(p.toSignedMeasure - q.toSignedMeasure).restrict s) = _
  rw [VectorMeasure.restrict_sub, VectorMeasure.integral_sub_vectorMeasure hp.restrict hq.restrict,
    VectorMeasure.restrict_toSignedMeasure hs, VectorMeasure.restrict_toSignedMeasure hs,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
    sub_apply, withDensityᵥ_apply hps hs, withDensityᵥ_apply hqs hs]

/-- Testing the tapered measure is exactly testing the original measure with
the spatial multiplier. -/
theorem planarWitnessTaper_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (σ : SignedMeasure ℂ) {ψ : ℂ → ℝ} (hψ : Measurable ψ)
    (hbound : ∀ z, ‖ψ z‖ ≤ 1) {f : ℂ → E} (hf : Measurable f) {C : ℝ}
    (hC : ∀ z, ‖f z‖ ≤ C) :
    (∫ᵛ z, f z ∂<•planarWitnessTaper σ ψ) = ∫ᵛ z, ψ z • f z ∂<•σ := by
  let p := σ.toJordanDecomposition.posPart
  let q := σ.toJordanDecomposition.negPart
  have hI (μ : Measure ℂ) [IsFiniteMeasure μ] : Integrable ψ μ :=
    (integrable_const (1 : ℝ)).mono' hψ.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  rw [planarWitnessTaper_eq_difference σ hψ hbound,
    VectorMeasure.integral_sub_vectorMeasure (signedPlanar_integrable_bounded _ hf hC)
      (signedPlanar_integrable_bounded _ hf hC), planarWitnessPositiveTaper_integral _ hψ (hI p) hf hC,
    planarWitnessPositiveTaper_integral _ hψ (hI q) hf hC]
  have hC' (z : ℂ) : ‖ψ z • f z‖ ≤ C := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hbound z)).trans (hC z)
  conv_rhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition σ]
  change _ = ∫ᵛ z, ψ z • f z ∂<•(p.toSignedMeasure - q.toSignedMeasure)
  have hF : Measurable (fun z => ψ z • f z) := hψ.smul hf
  rw [VectorMeasure.integral_sub_vectorMeasure (signedPlanar_integrable_bounded _ hF hC')
    (signedPlanar_integrable_bounded _ hF hC'), VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]

/-- The real characteristic function of the taper's frequency probability
measure, evaluated at the scaled spatial coordinate. -/
noncomputable def planarWitnessCosineTaper (κ : Measure ℂ) (ε : ℝ) (z : ℂ) : ℝ :=
  ∫ η, Real.cos (ε*(star η*z).re) ∂κ

private theorem planarWitnessCosineTaper_continuous (κ : Measure ℂ) [IsFiniteMeasure κ] (ε : ℝ) :
    Continuous (planarWitnessCosineTaper κ ε) := by
  unfold planarWitnessCosineTaper
  apply continuous_of_dominated (bound := fun _ => 1)
  · exact fun z => (show Continuous (fun η : ℂ => Real.cos (ε*(star η*z).re)) by fun_prop).aestronglyMeasurable
  · exact fun _ => Filter.Eventually.of_forall fun _ => Real.abs_cos_le_one _
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun η => by fun_prop

private theorem planarWitnessCosineTaper_norm (κ : Measure ℂ) [IsProbabilityMeasure κ] (ε : ℝ) (z : ℂ) :
    ‖planarWitnessCosineTaper κ ε z‖ ≤ 1 := by
  have hi : Continuous (fun η : ℂ => Real.cos (ε*(star η*z).re)) := by fun_prop
  have h := (integrable_const (μ := κ) (1 : ℝ)).mono' hi.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => Real.abs_cos_le_one _)
  calc
    _ ≤ ∫ η, ‖Real.cos (ε*(star η*z).re)‖ ∂κ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℂ, (1 : ℝ) ∂κ := integral_mono h.norm (integrable_const _)
      (fun _ => Real.abs_cos_le_one _)
    _ = _ := by simp

private theorem planarWitnessCosineTaper_atZero (κ : Measure ℂ) [IsProbabilityMeasure κ] :
    planarWitnessCosineTaper κ 0 = fun _ => 1 := by
  funext z
  simp [planarWitnessCosineTaper]

private theorem radialWitnessFourierPhase_freq_add (ξ η z : ℂ) :
    radialWitnessFourierPhase (ξ+η) z = radialWitnessFourierPhase ξ z * radialWitnessFourierPhase η z := by
  unfold radialWitnessFourierPhase
  rw [← Complex.exp_add, star_add, add_mul, Complex.add_re, neg_add, Complex.ofReal_add, add_mul]

private theorem radialWitnessFourierPhase_taper_identity (ξ η z : ℂ) (ε : ℝ) :
    (Real.cos (ε*(star η*z).re) : ℝ) • radialWitnessFourierPhase ξ z =
      (radialWitnessFourierPhase (ξ+ε • η) z + radialWitnessFourierPhase (ξ-ε • η) z) / 2 := by
  rw [sub_eq_add_neg, radialWitnessFourierPhase_freq_add, radialWitnessFourierPhase_freq_add,
    ← mul_add]
  have he : (star (ε • η) * z).re = ε*(star η*z).re := by
    rw [star_smul, star_trivial, smul_mul_assoc, Complex.smul_re, smul_eq_mul]
  have hneg : (star (-(ε • η)) * z).re = -(ε*(star η*z).re) := by
    rw [star_neg, neg_mul, Complex.neg_re, he]
  have hcos (a : ℝ) : Complex.exp ((-a : ℝ)*Complex.I) + Complex.exp ((a : ℝ)*Complex.I) =
      2 * (Real.cos a : ℝ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]
    apply Complex.ext
    · rw [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
        Real.cos_neg, Complex.ofReal_re]
      ring
    · rw [Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
        Real.sin_neg, neg_add_cancel, Complex.ofReal_im]
  have hsum : radialWitnessFourierPhase (ε • η) z +
      radialWitnessFourierPhase (-(ε • η)) z = 2 * (Real.cos (ε*(star η*z).re) : ℝ) := by
    unfold radialWitnessFourierPhase
    rw [he, hneg, neg_neg]
    exact hcos _
  rw [hsum, Complex.real_smul]
  ring

private theorem planarWitnessCosineTaper_positive_fourier (μ κ : Measure ℂ)
    [IsFiniteMeasure μ] [IsProbabilityMeasure κ] (ε : ℝ) (ξ : ℂ) :
    (∫ z, planarWitnessCosineTaper κ ε z • radialWitnessFourierPhase ξ z ∂μ) =
      ∫ η, ((∫ z, radialWitnessFourierPhase (ξ+ε • η) z ∂μ) +
        (∫ z, radialWitnessFourierPhase (ξ-ε • η) z ∂μ)) / 2 ∂κ := by
  let F (p : ℂ × ℂ) := (Real.cos (ε*(star p.2*p.1).re) : ℝ) • radialWitnessFourierPhase ξ p.1
  have hF : Integrable F (μ.prod κ) := by
    have hC : Continuous F := by unfold F radialWitnessFourierPhase; fun_prop
    refine (integrable_const (1 : ℝ)).mono' hC.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p => by
      change ‖(Real.cos (ε*(star p.2*p.1).re) : ℝ) • radialWitnessFourierPhase ξ p.1‖ ≤ 1
      rw [norm_smul, radialWitnessFourierPhase_norm, mul_one]
      exact Real.abs_cos_le_one _
  calc
    _ = ∫ z, (∫ η, F (z,η) ∂κ) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        change (planarWitnessCosineTaper κ ε z : ℂ) * radialWitnessFourierPhase ξ z =
          ∫ η, (Real.cos (ε*(star η*z).re) : ℝ) • radialWitnessFourierPhase ξ z ∂κ
        simp only [Complex.real_smul, integral_mul_const, integral_complex_ofReal, planarWitnessCosineTaper]
    _ = ∫ η, (∫ z, F (z,η) ∂μ) ∂κ := (integral_prod F hF).symm.trans (integral_prod_symm F hF)
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun η => by
        simp only [F, radialWitnessFourierPhase_taper_identity]
        rw [integral_div, integral_add (radialWitnessFourierPhase_integrable _ _)
          (radialWitnessFourierPhase_integrable _ _)]

/-- Multiplication by the real characteristic-function taper averages the
frequency shifts in both directions. This form needs no symmetry assumption
on the frequency measure. -/
theorem planarWitnessCosineTaper_fourier (σ : SignedMeasure ℂ) (κ : Measure ℂ)
    [IsProbabilityMeasure κ] (ε : ℝ) (ξ : ℂ) :
    planarWitnessFourier (planarWitnessTaper σ (planarWitnessCosineTaper κ ε)) ξ =
      ∫ η, (planarWitnessFourier σ (ξ+ε • η) + planarWitnessFourier σ (ξ-ε • η)) / 2 ∂κ := by
  rw [planarWitnessFourier, planarWitnessTaper_integral σ (planarWitnessCosineTaper_continuous κ ε).measurable
    (planarWitnessCosineTaper_norm κ ε) (radialWitnessFourierPhase_continuous ξ).measurable
    (fun z => (radialWitnessFourierPhase_norm ξ z).le)]
  let F (z : ℂ) := planarWitnessCosineTaper κ ε z • radialWitnessFourierPhase ξ z
  have hF : Measurable F :=
    (planarWitnessCosineTaper_continuous κ ε).measurable.smul (radialWitnessFourierPhase_continuous ξ).measurable
  have hF' (z : ℂ) : ‖F z‖ ≤ 1 := by
    rw [show F z = planarWitnessCosineTaper κ ε z • radialWitnessFourierPhase ξ z from rfl,
      norm_smul, radialWitnessFourierPhase_norm, mul_one]
    exact planarWitnessCosineTaper_norm κ ε z
  let μ := σ.toJordanDecomposition.posPart
  let ν := σ.toJordanDecomposition.negPart
  conv_lhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition σ]
  change (∫ᵛ z, F z ∂<•(μ.toSignedMeasure-ν.toSignedMeasure)) = _
  rw [VectorMeasure.integral_sub_vectorMeasure (signedPlanar_integrable_bounded _ hF hF')
    (signedPlanar_integrable_bounded _ hF hF'), VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure, planarWitnessCosineTaper_positive_fourier,
    planarWitnessCosineTaper_positive_fourier]
  let A (κ' : Measure ℂ) (η : ℂ) :=
    ((∫ z, radialWitnessFourierPhase (ξ+ε • η) z ∂κ') +
      (∫ z, radialWitnessFourierPhase (ξ-ε • η) z ∂κ')) / 2
  have hA (κ' : Measure ℂ) [IsFiniteMeasure κ'] : Integrable (A κ') κ := by
    have hB (s : ℝ) : Continuous (fun η : ℂ => ∫ z, radialWitnessFourierPhase (ξ+s • η) z ∂κ') := by
      apply continuous_of_dominated (bound := fun _ => 1)
      · intro η
        exact (radialWitnessFourierPhase_continuous _).aestronglyMeasurable
      · exact fun _ => Filter.Eventually.of_forall fun _ => (radialWitnessFourierPhase_norm _ _).le
      · exact integrable_const _
      · exact Filter.Eventually.of_forall fun _ => by unfold radialWitnessFourierPhase; fun_prop
    have hC : Continuous (A κ') := by
      have hm : Continuous (fun η : ℂ => ∫ z, radialWitnessFourierPhase (ξ-ε • η) z ∂κ') := by
        simpa only [sub_eq_add_neg, neg_smul] using hB (-ε)
      exact ((hB ε).add hm).div_const 2
    refine (integrable_const (κ'.real univ)).mono' hC.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun η => by
      have H (x : ℂ) : ‖∫ z, radialWitnessFourierPhase x z ∂κ'‖ ≤ κ'.real univ := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        simp_rw [radialWitnessFourierPhase_norm]
        simp
      unfold A
      rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      exact (norm_add_le _ _).trans ((add_le_add (H _) (H _)).trans_eq (by ring))
  change (∫ η, A μ η ∂κ) - (∫ η, A ν η ∂κ) = _
  rw [← integral_sub (hA μ) (hA ν)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun η => by
    change A μ η - A ν η =
      (planarWitnessFourier σ (ξ+ε • η) + planarWitnessFourier σ (ξ-ε • η))/2
    rw [planarWitnessFourier_eq_jordan, planarWitnessFourier_eq_jordan]
    unfold A μ ν
    ring

/-- The cosine taper preserves the disk gap after subtracting the spectral
width of the taper. -/
theorem planarWitnessCosineTaper_fourier_gap (σ : SignedMeasure ℂ) (κ : Measure ℂ)
    [IsProbabilityMeasure κ] {b ε : ℝ} (hε : 0 ≤ ε)
    (hκ : ∀ᵐ η ∂κ, ‖η‖ ≤ 1)
    (hgap : ∀ ξ : ℂ, ‖ξ‖ ≤ b → planarWitnessFourier σ ξ = 0) :
    ∀ ξ : ℂ, ‖ξ‖ ≤ b-ε →
      planarWitnessFourier (planarWitnessTaper σ (planarWitnessCosineTaper κ ε)) ξ = 0 := by
  intro ξ hξ
  rw [planarWitnessCosineTaper_fourier, ← integral_zero ℂ]
  apply integral_congr_ae
  filter_upwards [hκ] with η hη
  have hshift : ‖ε • η‖ ≤ ε := by
    rw [norm_smul, Real.norm_of_nonneg hε]
    exact mul_le_of_le_one_right hε hη
  have h₁ := (norm_add_le ξ (ε • η)).trans (add_le_add hξ hshift)
  have h₂ := (norm_sub_le ξ (ε • η)).trans (add_le_add hξ hshift)
  rw [hgap _ (by linarith), hgap _ (by linarith), zero_add, zero_div]

private noncomputable def planarWitnessRawBump (z : ℂ) : ℝ :=
  expNegInvGlue (1 - ‖z‖^2)

private theorem planarWitnessRawBump_contDiff : ContDiff ℝ ∞ planarWitnessRawBump := by
  unfold planarWitnessRawBump
  apply expNegInvGlue.contDiff.comp
  simp_rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  fun_prop

private theorem planarWitnessRawBump_zero {z : ℂ} (hz : 1 ≤ ‖z‖) : planarWitnessRawBump z = 0 :=
  expNegInvGlue.zero_of_nonpos (by nlinarith [sq_nonneg (‖z‖-1)])

private theorem planarWitnessRawBump_hasCompactSupport : HasCompactSupport planarWitnessRawBump := by
  apply isCompact_closedBall (0 : ℂ) 1 |>.of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h => hz (planarWitnessRawBump_zero h.le)

private theorem planarWitnessRawBump_integral_pos :
    0 < ∫ z : ℂ, planarWitnessRawBump z := by
  apply integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℂ))
    planarWitnessRawBump_contDiff.continuous
    (planarWitnessRawBump_contDiff.continuous.integrable_of_hasCompactSupport
      planarWitnessRawBump_hasCompactSupport)
    (fun _ => expNegInvGlue.nonneg _) _
  exact (show 0 < planarWitnessRawBump 0 from by
    simpa only [planarWitnessRawBump, norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero] using
      expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 from zero_lt_one)).ne'

/-- The normalized nonnegative smooth radial frequency bump on the unit disk. -/
noncomputable def planarWitnessFrequencyBump (z : ℂ) : ℝ :=
  planarWitnessRawBump z / ∫ w : ℂ, planarWitnessRawBump w

theorem planarWitnessFrequencyBump_nonneg (z : ℂ) : 0 ≤ planarWitnessFrequencyBump z :=
  div_nonneg (expNegInvGlue.nonneg _) planarWitnessRawBump_integral_pos.le

theorem planarWitnessFrequencyBump_contDiff : ContDiff ℝ ∞ planarWitnessFrequencyBump :=
  planarWitnessRawBump_contDiff.div_const _

theorem planarWitnessFrequencyBump_hasCompactSupport : HasCompactSupport planarWitnessFrequencyBump := by
  change HasCompactSupport ((fun x : ℝ => x / ∫ z : ℂ, planarWitnessRawBump z) ∘ planarWitnessRawBump)
  exact planarWitnessRawBump_hasCompactSupport.comp_left (zero_div _)

theorem planarWitnessFrequencyBump_integral : (∫ z : ℂ, planarWitnessFrequencyBump z) = 1 := by
  simp only [planarWitnessFrequencyBump, integral_div, div_self planarWitnessRawBump_integral_pos.ne']

/-- The radial frequency probability measure used to taper the witness. -/
noncomputable def planarWitnessFrequencyMeasure : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal (planarWitnessFrequencyBump z))

instance : IsProbabilityMeasure planarWitnessFrequencyMeasure where
  measure_univ := by
    have hf : Integrable planarWitnessFrequencyBump (volume : Measure ℂ) :=
      planarWitnessFrequencyBump_contDiff.continuous.integrable_of_hasCompactSupport
        planarWitnessFrequencyBump_hasCompactSupport
    rw [planarWitnessFrequencyMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall planarWitnessFrequencyBump_nonneg),
      planarWitnessFrequencyBump_integral, ENNReal.ofReal_one]

/-- The frequency measure of the smooth bump is supported by the closed
unit disk. -/
theorem planarWitnessFrequencyMeasure_ae_unit :
    ∀ᵐ z ∂planarWitnessFrequencyMeasure, ‖z‖ ≤ 1 := by
  have hm : Measurable (fun z => ENNReal.ofReal (planarWitnessFrequencyBump z)) :=
    planarWitnessFrequencyBump_contDiff.continuous.measurable.ennreal_ofReal
  rw [planarWitnessFrequencyMeasure, ae_withDensity_iff hm]
  exact Filter.Eventually.of_forall fun z hz => le_of_not_gt fun h => hz (by
    rw [planarWitnessFrequencyBump, planarWitnessRawBump_zero h.le, zero_div, ENNReal.ofReal_zero])

set_option maxHeartbeats 900000 in
private theorem planarWitnessCosineTaper_rapidDecay (χ : ℂ → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (hn : ∀ η, 0 ≤ χ η)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ C : ℝ, ∀ z, ‖planarWitnessCosineTaper (volume.withDensity
        (fun η => ENNReal.ofReal (χ η))) ε z‖ * ‖z‖^m ≤ C := by
  have hgC : HasCompactSupport (fun η : ℂ => (χ η : ℂ)) := hs.comp_left Complex.ofReal_zero
  have hgS : ContDiff ℝ ∞ (fun η : ℂ => (χ η : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  let g : 𝓢(ℂ,ℂ) := hgC.toSchwartzMap hgS
  let s := ε / (2*Real.pi)
  have hs₀ : 0 < s := div_pos hε (by positivity)
  let C := (SchwartzMap.seminorm ℝ m 0) (𝓕 g)
  have he (z : ℂ) : planarWitnessCosineTaper (volume.withDensity
      (fun η => ENNReal.ofReal (χ η))) ε z = (𝓕 g (s • z)).re := by
    unfold planarWitnessCosineTaper
    rw [integral_withDensity_eq_integral_toReal_smul hχ.continuous.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hP (η : ℂ) : (Complex.exp ((↑(-2*Real.pi*⟪η,s • z⟫_ℝ))*Complex.I)) =
        Complex.exp ((↑(-(ε*(star η*z).re)))*Complex.I) := by
      have hInner : ⟪η,z⟫_ℝ = (star η*z).re := by
        exact congrArg Complex.re (RCLike.inner_apply' η z)
      have hscale : 2*Real.pi*s = ε := by unfold s; field_simp
      apply congrArg (fun a : ℝ => Complex.exp ((a : ℂ)*Complex.I))
      rw [real_inner_smul_right, hInner]
      calc
        _ = -(2*Real.pi*s) * (star η*z).re := by ring
        _ = _ := by rw [hscale]; ring
    change (∫ η, (ENNReal.ofReal (χ η)).toReal • Real.cos (ε*(star η*z).re)) =
      ((𝓕 (g : ℂ → ℂ)) (s • z)).re
    rw [Real.fourier_eq' (g : ℂ → ℂ) (s • z)]
    simp_rw [hP]
    let F (η : ℂ) := Complex.exp ((↑(-(ε*(star η*z).re)))*Complex.I) * g η
    have hF : Integrable F volume := by
      have hm : Continuous (fun η : ℂ => Complex.exp ((↑(-(ε*(star η*z).re)))*Complex.I)) := by fun_prop
      have hg : Integrable (fun η : ℂ => g η) (volume : Measure ℂ) := g.integrable
      refine hg.bdd_mul hm.aestronglyMeasurable (c := 1) ?_
      exact Filter.Eventually.of_forall fun η => (Complex.norm_exp_ofReal_mul_I _).le
    change (∫ η, (ENNReal.ofReal (χ η)).toReal • Real.cos (ε*(star η*z).re)) = RCLike.re (∫ η, F η)
    rw [← integral_re hF]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun η => by
      change (ENNReal.ofReal (χ η)).toReal * Real.cos (ε*(star η*z).re) = (F η).re
      rw [ENNReal.toReal_ofReal (hn η)]
      change χ η * Real.cos (ε*(star η*z).re) =
        (Complex.exp ((↑(-(ε*(star η*z).re)))*Complex.I) * (χ η : ℂ)).re
      rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_comm]
  refine ⟨C/s^m, fun z => ?_⟩
  rw [he]
  have H := SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 g) m (s • z)
  rw [norm_smul, Real.norm_of_nonneg hs₀.le, mul_pow] at H
  change s^m * ‖z‖^m * ‖(𝓕 g) (s • z)‖ ≤ C at H
  apply (le_div_iff₀ (pow_pos hs₀ _)).mpr
  calc
    _ ≤ ‖(𝓕 g) (s • z)‖ * ‖z‖^m * s^m :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (by positivity)) (by positivity)
    _ = s^m * ‖z‖^m * ‖(𝓕 g) (s • z)‖ := by ring
    _ ≤ _ := H

/-- The explicit smooth frequency bump gives all moments for the tapered
spatial witness at every positive scale. -/
theorem planarWitnessFrequencyBump_taper_allMoments (σ : SignedMeasure ℂ)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    Integrable (fun z => ‖z‖^m)
      (planarWitnessTaper σ (planarWitnessCosineTaper planarWitnessFrequencyMeasure ε)).totalVariation :=
  planarWitnessTaper_allMoments σ (planarWitnessCosineTaper_continuous planarWitnessFrequencyMeasure ε).measurable
    (planarWitnessCosineTaper_norm planarWitnessFrequencyMeasure ε) (planarWitnessCosineTaper_rapidDecay _
      planarWitnessFrequencyBump_contDiff planarWitnessFrequencyBump_hasCompactSupport
      planarWitnessFrequencyBump_nonneg hε) m

private theorem planarWitnessFourier_continuous (σ : SignedMeasure ℂ) :
    Continuous (planarWitnessFourier σ) := by
  let inst : IsFiniteMeasure σ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation σ]
    infer_instance
  unfold planarWitnessFourier
  apply VectorMeasure.continuous_of_dominated (bound := fun _ => 1)
  · exact fun ξ => (radialWitnessFourierPhase_continuous ξ).aestronglyMeasurable
  · exact fun _ => Filter.Eventually.of_forall fun _ => (radialWitnessFourierPhase_norm _ _).le
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun _ => by unfold radialWitnessFourierPhase; fun_prop

private theorem planarWitnessFourier_shift_contDiff (σ : SignedMeasure ℂ)
    {d : ℝ} (hd : d ≠ 0) :
    ContDiff ℝ ∞ (fun ξ => ∫ η, planarWitnessFourier σ (ξ - d • η) ∂planarWitnessFrequencyMeasure) := by
  let D := |(d ^ Module.finrank ℝ ℂ)⁻¹|
  let g (η : ℂ) := D * planarWitnessFrequencyBump (d⁻¹ • η)
  let F := planarWitnessFourier σ
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul
    (planarWitnessFrequencyBump_contDiff.comp (by fun_prop))
  have hgs : HasCompactSupport g := by
    have h := planarWitnessFrequencyBump_hasCompactSupport.comp_homeomorph
      (Homeomorph.smulOfNeZero d⁻¹ (inv_ne_zero hd))
    exact h.comp_left (g := fun x => D*x) (mul_zero _)
  have hFloc : LocallyIntegrable F volume := (planarWitnessFourier_continuous σ).locallyIntegrable
  have hsmooth := hgs.contDiff_convolution_left L hg hFloc
  have he : (fun ξ => ∫ η, F (ξ-d • η) ∂planarWitnessFrequencyMeasure) =
      MeasureTheory.convolution g F L volume := by
    funext ξ
    have hχ := planarWitnessFrequencyBump_contDiff.continuous.measurable
    rw [planarWitnessFrequencyMeasure, integral_withDensity_eq_integral_toReal_smul hχ.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (planarWitnessFrequencyBump_nonneg _)]
    let G (η : ℂ) := planarWitnessFrequencyBump (d⁻¹ • η) • F (ξ-η)
    have h := Measure.integral_comp_smul volume G d
    have hv : (fun η => G (d • η)) = fun η => planarWitnessFrequencyBump η • F (ξ - d • η) := by
      funext η
      simp only [G, smul_smul, inv_mul_cancel₀ hd, one_smul]
    rw [hv] at h
    change (∫ η, planarWitnessFrequencyBump η • F (ξ - d • η)) = ∫ η, g η • F (ξ-η)
    rw [h, ← integral_smul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun η => by
      change D • (planarWitnessFrequencyBump (d⁻¹ • η) • F (ξ-η)) = g η • F (ξ-η)
      rw [smul_smul]
  rw [he]
  exact hsmooth

/-- With the explicit smooth frequency bump, the tapered witness has a
smooth planar Fourier transform. -/
theorem planarWitnessFrequencyBump_taper_fourier_contDiff (σ : SignedMeasure ℂ)
    {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ ∞ (planarWitnessFourier
      (planarWitnessTaper σ (planarWitnessCosineTaper planarWitnessFrequencyMeasure ε))) := by
  let F := planarWitnessFourier σ
  let κ := planarWitnessFrequencyMeasure
  have h₁ := planarWitnessFourier_shift_contDiff σ (neg_ne_zero.mpr hε)
  have h₂ := planarWitnessFourier_shift_contDiff σ hε
  have he : planarWitnessFourier
      (planarWitnessTaper σ (planarWitnessCosineTaper κ ε)) =
      fun ξ => ((∫ η, F (ξ-(-ε) • η) ∂κ) + ∫ η, F (ξ-ε • η) ∂κ) / 2 := by
    funext ξ
    rw [planarWitnessCosineTaper_fourier, integral_div]
    simp only [neg_smul, sub_neg_eq_add]
    have hF : Continuous F := planarWitnessFourier_continuous σ
    have hb (x) : ‖F x‖ ≤ σ.totalVariation.real univ := by
      have h (μ : Measure ℂ) : ‖∫ z, radialWitnessFourierPhase x z ∂μ‖ ≤ μ.real univ := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        simp_rw [radialWitnessFourierPhase_norm]
        simp
      change ‖planarWitnessFourier σ x‖ ≤ _
      rw [planarWitnessFourier_eq_jordan, SignedMeasure.totalVariation, measureReal_add_apply]
      exact (norm_sub_le _ _).trans (add_le_add (h _) (h _))
    have hi (s : ℝ) : Integrable (fun η : ℂ => F (ξ+s • η)) κ :=
      (integrable_const (σ.totalVariation.real univ)).mono'
        (hF.comp (by fun_prop)).aestronglyMeasurable (Filter.Eventually.of_forall fun _ => hb _)
    have hminus : Integrable (fun η : ℂ => F (ξ-ε • η)) κ := by
      simpa only [sub_eq_add_neg, neg_smul] using hi (-ε)
    rw [integral_add (hi ε) hminus]
  rw [he]
  exact (h₁.add h₂).div_const 2

/-- Scaling the taper to zero preserves each bounded continuous signed
pairing in the limit. -/
theorem planarWitnessCosineTaper_pairing_tendsto (σ : SignedMeasure ℂ) (κ : Measure ℂ)
    [IsProbabilityMeasure κ] {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {f : ℂ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) :
    Tendsto (fun n => ∫ᵛ z, f z ∂<•planarWitnessTaper σ (planarWitnessCosineTaper κ (ε n)))
      atTop (𝓝 (∫ᵛ z, f z ∂<•σ)) := by
  let inst : IsFiniteMeasure σ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation σ]
    infer_instance
  simp_rw [planarWitnessTaper_integral σ (planarWitnessCosineTaper_continuous κ _).measurable
    (planarWitnessCosineTaper_norm κ _) hf.measurable hC]
  apply VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro n
    exact ((planarWitnessCosineTaper_continuous κ (ε n)).mul hf).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Filter.Eventually.of_forall fun z => by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (planarWitnessCosineTaper_norm κ _ _)).trans (hC z)
  · exact Filter.Eventually.of_forall fun z => by
      have hc : Continuous (fun e : ℝ => planarWitnessCosineTaper κ e z) := by
        apply continuous_of_dominated (bound := fun _ => 1)
        · intro e
          exact (show Continuous (fun η : ℂ => Real.cos (e*(star η*z).re)) by fun_prop).aestronglyMeasurable
        · exact fun _ => Filter.Eventually.of_forall fun _ => Real.abs_cos_le_one _
        · exact integrable_const _
        · exact Filter.Eventually.of_forall fun _ => by fun_prop
      simpa only [Function.comp_def, planarWitnessCosineTaper_atZero, one_smul] using
        ((hc.tendsto 0).comp hε).smul (tendsto_const_nhds (x := f z))

private noncomputable def planarWitnessBumpSchwartz : 𝓢(ℂ,ℂ) :=
  (planarWitnessFrequencyBump_hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp planarWitnessFrequencyBump_contDiff)

private theorem planarWitnessBumpSchwartz_apply (z : ℂ) :
    planarWitnessBumpSchwartz z = (planarWitnessFrequencyBump z : ℂ) := rfl

private theorem fourier_eq_planarWitnessPhase (f : ℂ → ℂ) (ξ : ℂ) :
    𝓕 f ξ = ∫ z, radialWitnessFourierPhase ((2*Real.pi) • ξ) z * f z := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change Complex.exp ((↑(-2*Real.pi*⟪z,ξ⟫_ℝ))*Complex.I) * f z =
      radialWitnessFourierPhase ((2*Real.pi) • ξ) z * f z
    have hi : ⟪z,ξ⟫_ℝ = (star ξ*z).re :=
      (real_inner_comm ξ z).trans (congrArg Complex.re (RCLike.inner_apply' ξ z))
    have hr : (star ((2*Real.pi) • ξ) * z).re = (2*Real.pi)*(star ξ*z).re := by
      rw [star_smul, star_trivial, smul_mul_assoc, Complex.smul_re, smul_eq_mul]
    rw [radialWitnessFourierPhase, hi, hr, neg_mul]
    rw [neg_mul]

private noncomputable def planarWitnessRotation (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv :=
    { Equiv.mulLeft₀ u (by intro h; simp [h] at hu) with
      map_add' := fun x y => mul_add u x y
      map_smul' := fun r z => mul_smul_comm r u z }
  norm_map' z := by
    change ‖u*z‖ = ‖z‖
    rw [norm_mul, hu, one_mul]

private theorem planarWitnessFourierPhase_rotate (u ξ z : ℂ) (hu : ‖u‖ = 1) :
    radialWitnessFourierPhase (u*ξ) (u*z) = radialWitnessFourierPhase ξ z := by
  have huu : star u*u = 1 := by
    change (starRingEnd ℂ u)*u = 1
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
  unfold radialWitnessFourierPhase
  have he : star (u*ξ) * (u*z) = star ξ * z := by
    rw [star_mul, show star ξ * star u * (u*z) = (star u*u) * (star ξ*z) by ring, huu, one_mul]
  rw [he]

private theorem planarWitnessFrequencyBump_rotate (u z : ℂ) (hu : ‖u‖ = 1) :
    planarWitnessFrequencyBump (u*z) = planarWitnessFrequencyBump z := by
  simp only [planarWitnessFrequencyBump, planarWitnessRawBump, norm_mul, hu, one_mul]

private theorem planarWitnessBumpFourier_rotate (u z : ℂ) (hu : ‖u‖ = 1) :
    (𝓕 planarWitnessBumpSchwartz) (u*z) = (𝓕 planarWitnessBumpSchwartz) z := by
  simp only [SchwartzMap.fourier_coe, fourier_eq_planarWitnessPhase]
  let e := planarWitnessRotation u hu
  let f (η : ℂ) := radialWitnessFourierPhase ((2*Real.pi) • (u*z)) η * planarWitnessBumpSchwartz η
  change (∫ η, f η) = _
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun η => by
    change radialWitnessFourierPhase ((2*Real.pi) • (u*z)) (u*η) * planarWitnessBumpSchwartz (u*η) =
      radialWitnessFourierPhase ((2*Real.pi) • z) η * planarWitnessBumpSchwartz η
    rw [← mul_smul_comm, planarWitnessFourierPhase_rotate _ _ _ hu,
      planarWitnessBumpSchwartz_apply, planarWitnessBumpSchwartz_apply, planarWitnessFrequencyBump_rotate _ _ hu]

private theorem planarWitnessBumpFourier_even (z : ℂ) :
    (𝓕 planarWitnessBumpSchwartz) (-z) = (𝓕 planarWitnessBumpSchwartz) z := by
  simpa only [neg_one_mul] using planarWitnessBumpFourier_rotate (-1) z (by norm_num)

private theorem radialWitnessFourierPhase_star (ξ z : ℂ) :
    star (radialWitnessFourierPhase ξ z) = radialWitnessFourierPhase (-ξ) z := by
  unfold radialWitnessFourierPhase
  rw [star_neg, neg_mul, Complex.neg_re, neg_neg]
  change starRingEnd ℂ (Complex.exp ((↑(-((star ξ*z).re)))*Complex.I)) = _
  rw [← Complex.exp_conj]
  simp
  congr 1
  ring

private theorem planarWitnessBumpFourier_im (z : ℂ) :
    ((𝓕 planarWitnessBumpSchwartz) z).im = 0 := by
  let F (η : ℂ) := radialWitnessFourierPhase ((2*Real.pi) • z) η * planarWitnessBumpSchwartz η
  have he := planarWitnessBumpFourier_even z
  simp only [SchwartzMap.fourier_coe, fourier_eq_planarWitnessPhase, smul_neg] at he
  have hF : ∫ η, star (F η) = ∫ η, F η := by
    calc
      _ = ∫ η, radialWitnessFourierPhase (-((2*Real.pi) • z)) η * planarWitnessBumpSchwartz η := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun η => by
          change star (F η) = _
          rw [show F η = radialWitnessFourierPhase ((2*Real.pi) • z) η * planarWitnessBumpSchwartz η from rfl,
            star_mul, radialWitnessFourierPhase_star, planarWitnessBumpSchwartz_apply]
          change (starRingEnd ℂ) (planarWitnessFrequencyBump η : ℂ) *
            radialWitnessFourierPhase (-((2*Real.pi) • z)) η = _
          rw [Complex.conj_ofReal]
          change (planarWitnessFrequencyBump η : ℂ) * radialWitnessFourierPhase (-((2*Real.pi) • z)) η =
            radialWitnessFourierPhase (-((2*Real.pi) • z)) η * planarWitnessBumpSchwartz η
          rw [planarWitnessBumpSchwartz_apply η, mul_comm]
      _ = _ := he
  have hstar : (∫ η, star (F η)) = star (∫ η, F η) := integral_conj
  rw [hstar] at hF
  rw [SchwartzMap.fourier_coe, fourier_eq_planarWitnessPhase]
  have h := congrArg Complex.im hF
  change -(∫ η, F η).im = (∫ η, F η).im at h
  change (∫ η, F η).im = 0
  linarith

private noncomputable def planarWitnessBumpSelfConvolution : 𝓢(ℂ,ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) planarWitnessBumpSchwartz planarWitnessBumpSchwartz

private theorem planarWitnessBumpSelfConvolution_zero {ξ : ℂ} (hξ : 2 < ‖ξ‖) :
    planarWitnessBumpSelfConvolution ξ = 0 := by
  rw [planarWitnessBumpSelfConvolution, SchwartzMap.convolution_apply]
  rw [MeasureTheory.convolution]
  rw [← integral_zero ℂ]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun η => by
    change planarWitnessBumpSchwartz η * planarWitnessBumpSchwartz (ξ-η) = 0
    simp only [planarWitnessBumpSchwartz_apply]
    have hb (w : ℂ) (hw : 1 < ‖w‖) : planarWitnessFrequencyBump w = 0 := by
      rw [planarWitnessFrequencyBump, planarWitnessRawBump_zero hw.le, zero_div]
    by_cases h : 1 < ‖η‖
    · rw [hb _ h, Complex.ofReal_zero, zero_mul]
    · have h' : 1 < ‖ξ-η‖ := by
        have ht := norm_add_le η (ξ-η)
        rw [show η+(ξ-η)=ξ by ring] at ht
        linarith
      rw [hb _ h', Complex.ofReal_zero, mul_zero]

private noncomputable def planarWitnessKernelRawSchwartz : 𝓢(ℂ,ℝ) :=
  SchwartzMap.postcompCLM Complex.reCLM (𝓕 planarWitnessBumpSelfConvolution)

private theorem planarWitnessKernelComplex_eq (z : ℂ) :
    (𝓕 planarWitnessBumpSelfConvolution) z = (𝓕 planarWitnessBumpSchwartz) z ^ 2 := by
  rw [planarWitnessBumpSelfConvolution, SchwartzMap.fourier_convolution]
  change (𝓕 planarWitnessBumpSchwartz) z * (𝓕 planarWitnessBumpSchwartz) z = _
  rw [sq]

private theorem planarWitnessKernelRawSchwartz_apply (z : ℂ) :
    planarWitnessKernelRawSchwartz z = ((𝓕 planarWitnessBumpSchwartz) z).re^2 := by
  rw [planarWitnessKernelRawSchwartz, SchwartzMap.postcompCLM_apply, planarWitnessKernelComplex_eq]
  change (((𝓕 planarWitnessBumpSchwartz) z)^2).re = _
  simp only [sq, Complex.mul_re, planarWitnessBumpFourier_im, zero_mul, sub_zero]

private theorem planarWitnessKernelRawSchwartz_coe (z : ℂ) :
    (planarWitnessKernelRawSchwartz z : ℂ) = (𝓕 planarWitnessBumpSelfConvolution) z := by
  rw [planarWitnessKernelRawSchwartz_apply, planarWitnessKernelComplex_eq]
  apply Complex.ext
  · simp only [Complex.ofReal_re, sq, Complex.mul_re, planarWitnessBumpFourier_im, zero_mul, sub_zero]
  · simp [sq, Complex.mul_im, planarWitnessBumpFourier_im]

private theorem planarWitnessKernelRawSchwartz_integral_pos :
    0 < ∫ z, planarWitnessKernelRawSchwartz z := by
  apply integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℂ))
    planarWitnessKernelRawSchwartz.continuous planarWitnessKernelRawSchwartz.integrable
    (fun z => by rw [planarWitnessKernelRawSchwartz_apply]; positivity)
  have hz : (𝓕 planarWitnessBumpSchwartz) 0 = (1 : ℂ) := by
    rw [SchwartzMap.fourier_coe, fourier_eq_planarWitnessPhase, smul_zero]
    simp only [radialWitnessFourierPhase, star_zero, zero_mul, Complex.zero_re, neg_zero,
      Complex.ofReal_zero, Complex.exp_zero, one_mul, planarWitnessBumpSchwartz_apply, integral_complex_ofReal,
      planarWitnessFrequencyBump_integral, Complex.ofReal_one]
  simp [planarWitnessKernelRawSchwartz_apply, hz]

/-- The radial nonnegative Schwartz probability density used to truncate the
support of the witness's Fourier transform. -/
noncomputable def planarWitnessBandKernelDensity : 𝓢(ℂ,ℝ) :=
  (∫ z, planarWitnessKernelRawSchwartz z)⁻¹ • planarWitnessKernelRawSchwartz

theorem planarWitnessBandKernelDensity_nonneg (z : ℂ) : 0 ≤ planarWitnessBandKernelDensity z := by
  change 0 ≤ (∫ z, planarWitnessKernelRawSchwartz z)⁻¹ * planarWitnessKernelRawSchwartz z
  rw [planarWitnessKernelRawSchwartz_apply z]
  exact mul_nonneg (inv_nonneg.mpr planarWitnessKernelRawSchwartz_integral_pos.le) (sq_nonneg _)

theorem planarWitnessBandKernelDensity_rotate (u z : ℂ) (hu : ‖u‖ = 1) :
    planarWitnessBandKernelDensity (u*z) = planarWitnessBandKernelDensity z := by
  simp only [planarWitnessBandKernelDensity, smul_apply,
    planarWitnessKernelRawSchwartz_apply, planarWitnessBumpFourier_rotate u z hu]

theorem planarWitnessBandKernelDensity_integral : (∫ z, planarWitnessBandKernelDensity z) = 1 := by
  simp only [planarWitnessBandKernelDensity, smul_apply, smul_eq_mul, integral_const_mul,
    inv_mul_cancel₀ planarWitnessKernelRawSchwartz_integral_pos.ne']

/-- A centered radial probability kernel with Schwartz density and bounded
Fourier support. -/
noncomputable def planarWitnessBandKernel : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal (planarWitnessBandKernelDensity z))

instance : IsProbabilityMeasure planarWitnessBandKernel where
  measure_univ := by
    have hi : Integrable (fun z => planarWitnessBandKernelDensity z) (volume : Measure ℂ) :=
      planarWitnessBandKernelDensity.integrable
    rw [planarWitnessBandKernel, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall planarWitnessBandKernelDensity_nonneg),
      planarWitnessBandKernelDensity_integral, ENNReal.ofReal_one]

theorem planarWitnessBandKernel_secondMoment :
    Integrable (fun z : ℂ => ‖z‖^2) planarWitnessBandKernel := by
  have hm := planarWitnessBandKernelDensity.continuous.measurable.ennreal_ofReal
  rw [planarWitnessBandKernel, integrable_withDensity_iff_integrable_smul' hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (planarWitnessBandKernelDensity_nonneg _), smul_eq_mul]
  simpa only [smul_eq_mul, mul_comm, Real.norm_of_nonneg (planarWitnessBandKernelDensity_nonneg _)] using
    planarWitnessBandKernelDensity.integrable_pow_mul volume 2

theorem planarWitnessBandKernel_centered : (∫ z, z ∂planarWitnessBandKernel) = 0 := by
  let f (z : ℂ) := planarWitnessBandKernelDensity z • z
  have he (z : ℂ) : f (-z) = -f z := by
    have h := planarWitnessBandKernelDensity_rotate (-1) z (by norm_num)
    dsimp only [f]
    rw [show planarWitnessBandKernelDensity (-z) = planarWitnessBandKernelDensity z by
      simpa only [neg_one_mul] using h, smul_neg]
  have h := (Measure.measurePreserving_neg (volume : Measure ℂ)).integral_comp
    (Homeomorph.neg ℂ).measurableEmbedding f
  simp_rw [he, integral_neg] at h
  rw [planarWitnessBandKernel, integral_withDensity_eq_integral_toReal_smul
    planarWitnessBandKernelDensity.continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (planarWitnessBandKernelDensity_nonneg _)]
  change (∫ z, f z) = 0
  exact neg_eq_self.mp h

/-- The exact Fourier cutoff of the radial Schwartz smoothing kernel. -/
theorem planarWitnessBandKernel_fourier_zero {ξ : ℂ} (hξ : 4*Real.pi < ‖ξ‖) :
    (∫ z, radialWitnessFourierPhase ξ z ∂planarWitnessBandKernel) = 0 := by
  let w : ℂ := (2*Real.pi)⁻¹ • ξ
  have hp : 0 < 2*Real.pi := by positivity
  have hw : (2*Real.pi) • w = ξ := by
    unfold w
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have hw' : 2 < ‖w‖ := by
    unfold w
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), ← div_eq_inv_mul]
    apply (lt_div_iff₀ hp).mpr
    linarith
  have hη : (𝓕 (𝓕 planarWitnessBumpSelfConvolution)) w = planarWitnessBumpSelfConvolution (-w) := by
    have hh : (𝓕⁻ (𝓕 planarWitnessBumpSelfConvolution : 𝓢(ℂ,ℂ)) : 𝓢(ℂ,ℂ)) =
        planarWitnessBumpSelfConvolution := FourierTransform.fourierInv_fourier_eq _
    have h := congrArg (fun f : 𝓢(ℂ,ℂ) => f (-w)) hh
    simpa only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg, SchwartzMap.fourier_coe] using h
  rw [planarWitnessBandKernel, integral_withDensity_eq_integral_toReal_smul
    planarWitnessBandKernelDensity.continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (planarWitnessBandKernelDensity_nonneg _)]
  have hc (z : ℂ) : planarWitnessBandKernelDensity z • radialWitnessFourierPhase ξ z =
      (∫ x, planarWitnessKernelRawSchwartz x)⁻¹ •
        (planarWitnessKernelRawSchwartz z • radialWitnessFourierPhase ξ z) := by
    change ((∫ x, planarWitnessKernelRawSchwartz x)⁻¹ • planarWitnessKernelRawSchwartz z) •
      radialWitnessFourierPhase ξ z = _
    exact smul_assoc _ _ _
  simp_rw [hc]
  rw [integral_smul]
  have he : (∫ z, planarWitnessKernelRawSchwartz z • radialWitnessFourierPhase ξ z) =
      (𝓕 (𝓕 planarWitnessBumpSelfConvolution)) w := by
    have hfour : (𝓕 (𝓕 planarWitnessBumpSelfConvolution)) w =
        ∫ z, radialWitnessFourierPhase ((2*Real.pi) • w) z *
          (𝓕 planarWitnessBumpSelfConvolution) z :=
      fourier_eq_planarWitnessPhase ((𝓕 planarWitnessBumpSelfConvolution : 𝓢(ℂ,ℂ)) : ℂ → ℂ) w
    rw [hfour,hw]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      change planarWitnessKernelRawSchwartz z • radialWitnessFourierPhase ξ z =
        radialWitnessFourierPhase ξ z * (𝓕 planarWitnessBumpSelfConvolution) z
      rw [Complex.real_smul, planarWitnessKernelRawSchwartz_coe, mul_comm]
  rw [he, hη, planarWitnessBumpSelfConvolution_zero (by simpa only [norm_neg] using hw'), smul_zero]

private theorem planarWitnessMeasure_charFun (μ : Measure ℂ) (ξ : ℂ) :
    charFun μ (-ξ) = ∫ z, radialWitnessFourierPhase ξ z ∂μ := by
  rw [charFun_apply]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    have hi : ⟪z,ξ⟫_ℝ = (star ξ*z).re :=
      (real_inner_comm ξ z).trans (congrArg Complex.re (RCLike.inner_apply' ξ z))
    change Complex.exp ((⟪z,-ξ⟫_ℝ : ℂ)*Complex.I) = radialWitnessFourierPhase ξ z
    rw [radialWitnessFourierPhase, inner_neg_right, hi]

/-- The planar Fourier characteristic transform determines the signed
measure. -/
theorem planarWitnessFourier_injective : Function.Injective planarWitnessFourier := by
  intro σ τ h
  let p := σ.toJordanDecomposition.posPart
  let q := σ.toJordanDecomposition.negPart
  let r := τ.toJordanDecomposition.posPart
  let s := τ.toJordanDecomposition.negPart
  have he : p+s = r+q := by
    apply Measure.ext_of_charFun
    funext ξ
    rw [← neg_neg ξ, planarWitnessMeasure_charFun, planarWitnessMeasure_charFun]
    rw [integral_add_measure (radialWitnessFourierPhase_integrable p _) (radialWitnessFourierPhase_integrable s _),
      integral_add_measure (radialWitnessFourierPhase_integrable r _) (radialWitnessFourierPhase_integrable q _)]
    have h' := congrFun h (-ξ)
    rw [planarWitnessFourier_eq_jordan, planarWitnessFourier_eq_jordan] at h'
    change (∫ x, radialWitnessFourierPhase (-ξ) x ∂p) -
        (∫ x, radialWitnessFourierPhase (-ξ) x ∂q) =
      (∫ x, radialWitnessFourierPhase (-ξ) x ∂r) -
        (∫ x, radialWitnessFourierPhase (-ξ) x ∂s) at h'
    exact sub_eq_sub_iff_add_eq_add.mp h'
  have he' : p.toSignedMeasure + s.toSignedMeasure = r.toSignedMeasure + q.toSignedMeasure := by
    rw [← Measure.toSignedMeasure_add, ← Measure.toSignedMeasure_add]
    ext1 U hU
    rw [Measure.toSignedMeasure_apply_measurable hU, Measure.toSignedMeasure_apply_measurable hU, he]
  have hs : σ = p.toSignedMeasure - q.toSignedMeasure :=
    (SignedMeasure.toSignedMeasure_toJordanDecomposition σ).symm
  have ht : τ = r.toSignedMeasure - s.toSignedMeasure :=
    (SignedMeasure.toSignedMeasure_toJordanDecomposition τ).symm
  rw [hs, ht]
  exact sub_eq_sub_iff_add_eq_add.mpr he'

private theorem planarWitnessFourier_neg (σ : SignedMeasure ℂ) (ξ : ℂ) :
    planarWitnessFourier σ (-ξ) = star (planarWitnessFourier σ ξ) := by
  rw [planarWitnessFourier_eq_jordan, planarWitnessFourier_eq_jordan, star_sub]
  change _ = starRingEnd ℂ (∫ z, radialWitnessFourierPhase ξ z ∂σ.toJordanDecomposition.posPart) -
    starRingEnd ℂ (∫ z, radialWitnessFourierPhase ξ z ∂σ.toJordanDecomposition.negPart)
  rw [← integral_conj, ← integral_conj]
  simp_rw [show ∀ z, (starRingEnd ℂ) (radialWitnessFourierPhase ξ z) = radialWitnessFourierPhase (-ξ) z
    from radialWitnessFourierPhase_star ξ]

private theorem radialWitnessFourierPhase_scale (δ : ℝ) (ξ z : ℂ) :
    radialWitnessFourierPhase ξ (δ • z) = radialWitnessFourierPhase (δ • ξ) z := by
  unfold radialWitnessFourierPhase
  have h : star ξ * (δ • z) = star (δ • ξ) * z := by
    rw [star_smul, star_trivial δ, smul_mul_assoc, mul_smul_comm δ]
  rw [h]

/-- Spatial scaling of a kernel scales the argument of its Fourier transform. -/
theorem planarWitnessScaleKernel_fourier (κ : Measure ℂ) (δ : ℝ) (ξ : ℂ) :
    (∫ z, radialWitnessFourierPhase ξ z ∂planarWitnessScaleKernel κ δ) =
      ∫ z, radialWitnessFourierPhase (δ • ξ) z ∂κ := by
  have hm : Measurable (fun z : ℂ => δ • z) := by fun_prop
  rw [planarWitnessScaleKernel, integral_map hm.aemeasurable
    (radialWitnessFourierPhase_continuous ξ).aestronglyMeasurable]
  simp only [radialWitnessFourierPhase_scale]

/-- A positive shrinkage of the smoothing kernel keeps a finite Fourier
cutoff at the reciprocally dilated radius. -/
theorem planarWitnessBandKernel_scaled_fourier_zero {δ : ℝ} (hδ : 0 < δ) {ξ : ℂ}
    (hξ : (4*Real.pi)/δ < ‖ξ‖) :
    (∫ z, radialWitnessFourierPhase ξ z ∂planarWitnessScaleKernel planarWitnessBandKernel δ) = 0 := by
  rw [planarWitnessScaleKernel_fourier]
  apply planarWitnessBandKernel_fourier_zero
  rw [norm_smul, Real.norm_of_nonneg hδ.le]
  simpa only [mul_comm δ] using (div_lt_iff₀ hδ).mp hξ

private theorem radialWitnessFourierPhase_neg_space (ξ z : ℂ) :
    radialWitnessFourierPhase ξ (-z) = radialWitnessFourierPhase (-ξ) z := by
  unfold radialWitnessFourierPhase
  rw [mul_neg, star_neg, neg_mul]

private theorem planarWitnessSchwartzFourier_rotate (S : 𝓢(ℂ,ℂ))
    (hR : ∀ u η : ℂ, ‖u‖ = 1 → S (u*η) = S η) (u z : ℂ) (hu : ‖u‖ = 1) :
    (𝓕 S) (u*z) = (𝓕 S) z := by
  rw [SchwartzMap.fourier_coe, fourier_eq_planarWitnessPhase, fourier_eq_planarWitnessPhase]
  let e := planarWitnessRotation u hu
  let f (η : ℂ) := radialWitnessFourierPhase ((2*Real.pi) • (u*z)) η * S η
  change (∫ η, f η) = _
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun η => by
    change radialWitnessFourierPhase ((2*Real.pi) • (u*z)) (u*η) * S (u*η) =
      radialWitnessFourierPhase ((2*Real.pi) • z) η * S η
    rw [← mul_smul_comm, planarWitnessFourierPhase_rotate _ _ _ hu, hR u η hu]

private theorem planarWitnessSchwartzFourier_real (S : 𝓢(ℂ,ℂ))
    (hEven : ∀ η : ℂ, S (-η) = S η) (hReal : ∀ η : ℂ, star (S η) = S η) (z : ℂ) :
    ((𝓕 S) z).im = 0 := by
  rw [SchwartzMap.fourier_coe, fourier_eq_planarWitnessPhase]
  let F (η : ℂ) := radialWitnessFourierPhase ((2*Real.pi) • z) η * S η
  have he (η : ℂ) : F (-η) = star (F η) := by
    change radialWitnessFourierPhase ((2*Real.pi) • z) (-η) * S (-η) = _
    rw [show F η = radialWitnessFourierPhase ((2*Real.pi) • z) η * S η from rfl,
      star_mul, radialWitnessFourierPhase_star, radialWitnessFourierPhase_neg_space, hReal, hEven, mul_comm]
  have hc : (∫ η, star (F η)) = star (∫ η, F η) := integral_conj
  have h := (Measure.measurePreserving_neg (volume : Measure ℂ)).integral_comp
    (Homeomorph.neg ℂ).measurableEmbedding F
  change (∫ η, F (-η)) = ∫ η, F η at h
  simp_rw [he] at h
  rw [hc] at h
  have hh := congrArg Complex.im h
  change -(∫ η, F η).im = (∫ η, F η).im at hh
  change (∫ η, F η).im = 0
  linarith

private theorem planarWitnessSchwartzFourierInv_eval (S : 𝓢(ℂ,ℂ)) (z : ℂ) :
    (𝓕⁻ S : 𝓢(ℂ,ℂ)) z = (𝓕 S : 𝓢(ℂ,ℂ)) (-z) := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe]
  exact Real.fourierInv_eq_fourier_neg (S : ℂ → ℂ) z

set_option maxHeartbeats 700000 in
/-- A real radial smooth compactly supported spectrum is the Fourier transform
of a signed real radial Schwartz density. -/
theorem exists_planarWitnessFourier_schwartz_density (F : ℂ → ℂ)
    (hR : ∀ u ξ : ℂ, ‖u‖ = 1 → F (u*ξ) = F ξ) (hReal : ∀ ξ, star (F ξ) = F ξ)
    (hSmooth : ContDiff ℝ ∞ F) (hSupport : HasCompactSupport F) :
    ∃ g : 𝓢(ℂ,ℝ), planarWitnessFourier ((volume : Measure ℂ).withDensityᵥ g) = F ∧
      ∀ u z : ℂ, ‖u‖ = 1 → g (u*z) = g z := by
  let c := 2*Real.pi
  have hc : 0 < c := by unfold c; positivity
  let f (ξ : ℂ) := F (c • ξ)
  have hfs : HasCompactSupport f := hSupport.comp_homeomorph (Homeomorph.smulOfNeZero c hc.ne')
  have hfd : ContDiff ℝ ∞ f := hSmooth.comp (by fun_prop)
  let S := hfs.toSchwartzMap hfd
  have hS (ξ : ℂ) : S ξ = f ξ := rfl
  have hSR (u ξ : ℂ) (hu : ‖u‖ = 1) : S (u*ξ) = S ξ := by
    simp only [hS, f, ← mul_smul_comm, hR u _ hu]
  have hSE (ξ : ℂ) : S (-ξ) = S ξ := by
    simpa only [neg_one_mul] using hSR (-1) ξ (by norm_num)
  have hSReal (ξ : ℂ) : star (S ξ) = S ξ := hReal (c • ξ)
  let G : 𝓢(ℂ,ℂ) := 𝓕⁻ S
  have hG (z : ℂ) : G z = (𝓕 S : 𝓢(ℂ,ℂ)) (-z) :=
    planarWitnessSchwartzFourierInv_eval S z
  let g : 𝓢(ℂ,ℝ) := SchwartzMap.postcompCLM Complex.reCLM G
  have hg (z : ℂ) : g z = (G z).re := rfl
  have hGReal (z : ℂ) : (g z : ℂ) = G z := by
    apply Complex.ext
    · rw [Complex.ofReal_re, hg]
    · rw [Complex.ofReal_im, hG, planarWitnessSchwartzFourier_real S hSE hSReal]
  refine ⟨g, ?_, ?_⟩
  · funext ξ
    symm
    let w : ℂ := c⁻¹ • ξ
    have hw : c • w = ξ := by unfold w; rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    have hfour : (𝓕 G : 𝓢(ℂ,ℂ)) = S :=
      (FourierTransform.fourier_fourierInv_eq (E := 𝓢(ℂ,ℂ)) S)
    have he : (𝓕 G : 𝓢(ℂ,ℂ)) w = F ξ := by
      rw [hfour, hS]
      change F (c • w) = _
      rw [hw]
    have hvol : (𝓕 G : 𝓢(ℂ,ℂ)) w = ∫ z, radialWitnessFourierPhase ξ z * G z := by
      rw [SchwartzMap.fourier_coe, fourier_eq_planarWitnessPhase]
      exact congrArg (fun a => ∫ z, radialWitnessFourierPhase a z * G z) hw
    rw [← he, hvol, planarWitnessFourier,
      planarWitnessPositiveTaper_integral volume g.continuous.measurable g.integrable
        (radialWitnessFourierPhase_continuous ξ).measurable
        (fun z => (radialWitnessFourierPhase_norm ξ z).le)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      change radialWitnessFourierPhase ξ z * G z = g z • radialWitnessFourierPhase ξ z
      rw [Complex.real_smul, hGReal, mul_comm]
  · intro u z hu
    simp only [hg, hG, ← mul_neg, planarWitnessSchwartzFourier_rotate S hSR u (-z) hu]

/-- A rotation-invariant smooth compact Fourier spectrum of a signed planar
measure determines a real radial Schwartz density. -/
theorem planarWitnessFourier_schwartz_density (σ : SignedMeasure ℂ)
    (hR : ∀ u ξ : ℂ, ‖u‖ = 1 → planarWitnessFourier σ (u*ξ) = planarWitnessFourier σ ξ)
    (hSmooth : ContDiff ℝ ∞ (planarWitnessFourier σ)) (hSupport : HasCompactSupport (planarWitnessFourier σ)) :
    ∃ g : 𝓢(ℂ,ℝ), σ = (volume : Measure ℂ).withDensityᵥ g ∧
      ∀ u z : ℂ, ‖u‖ = 1 → g (u*z) = g z := by
  have hReal (ξ : ℂ) : star (planarWitnessFourier σ ξ) = planarWitnessFourier σ ξ := by
    rw [← planarWitnessFourier_neg]
    simpa only [neg_one_mul] using hR (-1) ξ (by norm_num)
  obtain ⟨g, hg, hRg⟩ :=
    exists_planarWitnessFourier_schwartz_density (planarWitnessFourier σ) hR hReal hSmooth hSupport
  exact ⟨g, planarWitnessFourier_injective hg.symm, hRg⟩

/-- Lebesgue measure on the nonnegative entropy variable. -/
noncomputable def smoothWitnessHalfLineVolume : Measure ℝ≥0 :=
  ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).map Real.toNNReal

private theorem radialWitness_lintegral_quadratic (f : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * f (r^2/4)) =
      2 * ∫⁻ y in Ioi (0 : ℝ), f y := by
  let q (r : ℝ) := r^2/4
  have hDer (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt q (r/2) (Ioi 0) r := by
    have h := ((hasDerivAt_id r).pow 2).div_const 4
    convert h.hasDerivWithinAt using 1 <;> norm_num [id] <;> ring
  have hInj : InjOn q (Ioi 0) := by
    intro x hx y hy h
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    change x^2/4 = y^2/4 at h
    nlinarith
  have hImage : q '' Ioi 0 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr' : 0 < r := hr
      change 0 < r^2/4
      positivity
    · intro hy
      have hy' : 0 < y := hy
      refine ⟨2*Real.sqrt y, ?_, ?_⟩
      · change 0 < 2*Real.sqrt y
        positivity
      · change (2*Real.sqrt y)^2/4 = y
        nlinarith [Real.sq_sqrt hy'.le]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hDer hInj f
  rw [hImage] at h
  rw [h, ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  change ENNReal.ofReal r * f (r^2/4) = 2 * (ENNReal.ofReal |r/2| * f (r^2/4))
  rw [← mul_assoc, abs_of_pos (by positivity : 0 < r/2),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf

/-- Polar Lebesgue measure projects to four pi times half-line Lebesgue measure
under the paper's squared-radius coordinate. -/
theorem radialWitnessProjection_map_volume :
    (volume : Measure ℂ).map radialWitnessProjection =
      ENNReal.ofReal (4*Real.pi) • smoothWitnessHalfLineVolume := by
  have hF (f : ℝ≥0 → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ z : ℂ, f (radialWitnessProjection z)) =
        ENNReal.ofReal (4*Real.pi) * ∫⁻ y, f y ∂smoothWitnessHalfLineVolume := by
    change (∫⁻ z : ℂ, (f ∘ radialWitnessProjection) z) = _
    rw [← Complex.lintegral_comp_polarCoord_symm (f ∘ radialWitnessProjection)]
    change (∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 *
      f (radialWitnessProjection (Complex.polarCoord.symm p))) = _
    have hQ (p : ℝ × ℝ) : radialWitnessProjection (Complex.polarCoord.symm p) =
        Real.toNNReal (p.1^2/4) := by
      apply Subtype.ext
      change ‖Complex.polarCoord.symm p‖^2/4 = (Real.toNNReal (p.1^2/4) : ℝ)
      rw [Complex.norm_polarCoord_symm, sq_abs, Real.coe_toNNReal _ (by positivity)]
    simp_rw [hQ]
    rw [Complex.polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    rw [show Real.pi - -Real.pi = 2*Real.pi by ring]
    calc
      (∫⁻ r in Ioi (0 : ℝ), (ENNReal.ofReal r * f (Real.toNNReal (r^2/4))) *
          ENNReal.ofReal (2*Real.pi)) =
          ENNReal.ofReal (2*Real.pi) * ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal r * f (Real.toNNReal (r^2/4)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun _ => mul_comm _ _
      _ = _ := by
        rw [radialWitness_lintegral_quadratic (fun y => f (Real.toNNReal y)), ← mul_assoc, smoothWitnessHalfLineVolume,
          lintegral_map hf continuous_real_toNNReal.measurable, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*Real.pi)]
        ring_nf
  ext A hA
  rw [MeasureTheory.Measure.smul_apply, smul_eq_mul]
  have he := hF (indicator A (fun _ => 1)) (measurable_const.indicator hA)
  rw [← lintegral_map (measurable_const.indicator hA) radialWitnessProjection_continuous.measurable,
    lintegral_indicator hA, lintegral_indicator hA, lintegral_const, lintegral_const,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, one_mul, one_mul] at he
  exact he

private theorem planarWitness_projection_density_eq (g : 𝓢(ℂ,ℝ))
    (hR : ∀ u z : ℂ, ‖u‖ = 1 → g (u*z) = g z) (z : ℂ) :
    g ((2*Real.sqrt (radialWitnessProjection z : ℝ) : ℝ) : ℂ) = g z := by
  have hn : 2*Real.sqrt (radialWitnessProjection z : ℝ) = ‖z‖ := by
    change 2*Real.sqrt (‖z‖^2/4) = ‖z‖
    rw [show ‖z‖^2/4 = (‖z‖/2)^2 by ring, Real.sqrt_sq (by positivity)]
    ring
  rw [hn]
  by_cases hz : z = 0
  · simp [hz]
  have hden : (↑‖z‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr hz
  have hu : ‖z / (↑‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]
  simpa only [div_mul_cancel₀ z hden] using (hR _ (↑‖z‖ : ℂ) hu).symm

/-- A radial real Schwartz density projects to an actual half-line density
whose pullback to the plane is Schwartz. -/
theorem planarWitness_radialDensity_project (g : 𝓢(ℂ,ℝ))
    (hR : ∀ u z : ℂ, ‖u‖ = 1 → g (u*z) = g z) :
    ∃ d : ℝ≥0 → ℝ, Continuous d ∧ Integrable d smoothWitnessHalfLineVolume ∧
      ((volume : Measure ℂ).withDensityᵥ g).map radialWitnessProjection =
        smoothWitnessHalfLineVolume.withDensityᵥ d ∧
      ∃ G : 𝓢(ℂ,ℝ), ∀ z, d (radialWitnessProjection z) = G z := by
  let c := 4*Real.pi
  have hc : 0 < c := by unfold c; positivity
  let d (y : ℝ≥0) := c * g ((2*Real.sqrt (y : ℝ) : ℝ) : ℂ)
  have hcd : Continuous d := by unfold d; fun_prop
  have hd (z : ℂ) : d (radialWitnessProjection z) = c * g z := by
    simp only [d, planarWitness_projection_density_eq g hR]
  have hm := radialWitnessProjection_continuous.measurable
  have hInt : Integrable d ((volume : Measure ℂ).map radialWitnessProjection) := by
    apply (integrable_map_measure hcd.measurable.aestronglyMeasurable hm.aemeasurable).mpr
    exact (g.integrable.const_mul c).congr (Filter.Eventually.of_forall fun z => (hd z).symm)
  have hInt' : Integrable d smoothWitnessHalfLineVolume := by
    rw [radialWitnessProjection_map_volume,
      integrable_smul_measure (by exact ne_of_gt (ENNReal.ofReal_pos.mpr hc)) ENNReal.ofReal_ne_top] at hInt
    exact hInt
  refine ⟨d, hcd, hInt', ?_, c • g, ?_⟩
  · ext A hA
    rw [VectorMeasure.map_apply _ hm hA, withDensityᵥ_apply g.integrable (hm hA),
      withDensityᵥ_apply hInt' hA]
    have h := MeasureTheory.setIntegral_map (μ := (volume : Measure ℂ)) hA
      hcd.measurable.aestronglyMeasurable hm.aemeasurable
    rw [radialWitnessProjection_map_volume, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal hc.le, smul_eq_mul] at h
    simp_rw [hd, integral_const_mul] at h
    exact mul_left_cancel₀ hc.ne' h.symm
  · intro z
    exact hd z

private theorem planarWitnessRadialMeasure_rotate (p : ℂ → ℝ) (hp : Measurable p)
    (hp0 : ∀ z, 0 ≤ p z) (hR : ∀ u z : ℂ, ‖u‖ = 1 → p (u*z) = p z)
    (u : ℂ) (hu : ‖u‖ = 1) (f : ℂ → ℂ) :
    (∫ z, f z ∂(volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (p z))) =
      ∫ z, f (u*z) ∂(volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (p z)) := by
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp0 _)]
  let e := planarWitnessRotation u hu
  let F (z : ℂ) := p z • f z
  change (∫ z, F z) = ∫ z, p z • f (u*z)
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
    change p (u*z) • f (u*z) = p z • f (u*z)
    rw [hR u z hu])

theorem planarWitnessFrequencyBump_taper_fourier_radial (σ : SignedMeasure ℂ) (ε : ℝ)
    (hR : ∀ u ξ : ℂ, ‖u‖ = 1 → planarWitnessFourier σ (u*ξ) = planarWitnessFourier σ ξ)
    (u ξ : ℂ) (hu : ‖u‖ = 1) :
    planarWitnessFourier
        (planarWitnessTaper σ (planarWitnessCosineTaper planarWitnessFrequencyMeasure ε)) (u*ξ) =
      planarWitnessFourier
        (planarWitnessTaper σ (planarWitnessCosineTaper planarWitnessFrequencyMeasure ε)) ξ := by
  rw [planarWitnessCosineTaper_fourier, planarWitnessCosineTaper_fourier]
  unfold planarWitnessFrequencyMeasure
  rw [planarWitnessRadialMeasure_rotate _ planarWitnessFrequencyBump_contDiff.continuous.measurable
    planarWitnessFrequencyBump_nonneg planarWitnessFrequencyBump_rotate u hu]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    simp only [← mul_smul_comm, ← mul_add, ← mul_sub, hR u _ hu]

theorem planarWitnessBandKernel_fourier_radial (u ξ : ℂ) (hu : ‖u‖ = 1) :
    (∫ z, radialWitnessFourierPhase (u*ξ) z ∂planarWitnessBandKernel) =
      ∫ z, radialWitnessFourierPhase ξ z ∂planarWitnessBandKernel := by
  unfold planarWitnessBandKernel
  rw [planarWitnessRadialMeasure_rotate _ planarWitnessBandKernelDensity.continuous.measurable
    planarWitnessBandKernelDensity_nonneg planarWitnessBandKernelDensity_rotate u hu]
  exact integral_congr_ae (Filter.Eventually.of_forall (planarWitnessFourierPhase_rotate u ξ · hu))

theorem planarWitnessBandKernel_fourier_contDiff :
    ContDiff ℝ ∞ (fun ξ : ℂ => ∫ z, radialWitnessFourierPhase ξ z ∂planarWitnessBandKernel) := by
  let D : 𝓢(ℂ,ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM planarWitnessBandKernelDensity
  let c := 2*Real.pi
  have hc : c ≠ 0 := ne_of_gt (by unfold c; positivity)
  have h (ξ : ℂ) :
      (∫ z, radialWitnessFourierPhase ξ z ∂planarWitnessBandKernel) =
        (𝓕 D : 𝓢(ℂ,ℂ)) (c⁻¹ • ξ) := by
    rw [SchwartzMap.fourier_coe, fourier_eq_planarWitnessPhase]
    change _ = ∫ z, radialWitnessFourierPhase (c • (c⁻¹ • ξ)) z * D z
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul, planarWitnessBandKernel,
      integral_withDensity_eq_integral_toReal_smul
        planarWitnessBandKernelDensity.continuous.measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      change (ENNReal.ofReal (planarWitnessBandKernelDensity z)).toReal •
        radialWitnessFourierPhase ξ z = radialWitnessFourierPhase ξ z * D z
      rw [ENNReal.toReal_ofReal (planarWitnessBandKernelDensity_nonneg z), Complex.real_smul]
      change _ = radialWitnessFourierPhase ξ z * (planarWitnessBandKernelDensity z : ℂ)
      exact mul_comm _ _
  simp_rw [h]
  have hF : ContDiff ℝ ∞ (𝓕 D : 𝓢(ℂ,ℂ)) := (𝓕 D : 𝓢(ℂ,ℂ)).smooth ⊤
  exact hF.comp (by fun_prop)

private theorem radialWitnessNormPoint (z : ℂ) (θ : ℝ) :
    Complex.exp ((θ : ℂ)*Complex.I)*z =
      radialWitnessPoint (radialWitnessProjection z, θ + z.arg) := by
  have h : (2*Real.sqrt (radialWitnessProjection z : ℝ)) = ‖z‖ := by
    change 2*Real.sqrt (‖z‖^2/4) = ‖z‖
    rw [show ‖z‖^2/4 = (‖z‖/2)^2 by ring, Real.sqrt_sq (by positivity)]
    ring
  have hz : (↑‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) = z :=
    Complex.norm_mul_exp_arg_mul_I z
  unfold radialWitnessPoint
  rw [h, Complex.ofReal_add, add_mul, Complex.exp_add, mul_left_comm, hz]

set_option maxHeartbeats 700000 in
private theorem radialWitness_rotatedPhase_angle (ξ z : ℂ) :
    (∫ θ, radialWitnessFourierPhase ξ (Complex.exp ((θ : ℂ)*Complex.I)*z) ∂radialWitnessAngle) =
      (poissonBesselKernel (‖ξ‖^2) (radialWitnessProjection z) : ℂ) := by
  simp_rw [radialWitnessNormPoint]
  rw [radialWitnessAngle_integral,
    ← radialWitnessFourierPhase_angle, radialWitnessAngle_integral]
  apply congrArg (fun w : ℂ => (2*Real.pi)⁻¹ • w)
  let F (θ : ℝ) := radialWitnessFourierPhase ξ (radialWitnessPoint (radialWitnessProjection z,θ))
  change (∫ θ in (0 : ℝ)..(2*Real.pi), F (θ+z.arg)) = ∫ θ in (0 : ℝ)..(2*Real.pi), F θ
  apply period_two_pi_comp_add
  intro θ
  unfold F
  rw [radialWitnessPoint_phase, radialWitnessPoint_phase,
    show θ + (2*Real.pi) - ξ.arg = (θ-ξ.arg) + 2*Real.pi by ring, Real.cos_add_two_pi]

set_option maxHeartbeats 900000 in
/-- Rotationally invariant signed densities have the manuscript's Bessel
transform after projection to the squared-radius coordinate. -/
theorem planarWitness_radialDensity_project_fourier (g : 𝓢(ℂ,ℝ))
    (hR : ∀ u z : ℂ, ‖u‖ = 1 → g (u*z) = g z) (ξ : ℂ) :
    planarWitnessFourier ((volume : Measure ℂ).withDensityᵥ g) ξ =
      (poissonWitnessTransform (((volume : Measure ℂ).withDensityᵥ g).map radialWitnessProjection)
        (‖ξ‖^2) : ℂ) := by
  let μ : SignedMeasure ℂ := (volume : Measure ℂ).withDensityᵥ g
  let F (z : ℂ) (θ : ℝ) := g z • radialWitnessFourierPhase ξ (Complex.exp ((θ : ℂ)*Complex.I)*z)
  have hF : Integrable (Function.uncurry F) ((volume : Measure ℂ).prod radialWitnessAngle) := by
    have hi : Integrable (fun p : ℂ × ℝ => g p.1) ((volume : Measure ℂ).prod radialWitnessAngle) :=
      g.integrable.comp_fst radialWitnessAngle
    refine hi.norm.mono' ?_ (Filter.Eventually.of_forall fun p => by
      simp [F, Function.uncurry, radialWitnessFourierPhase_norm])
    apply Continuous.aestronglyMeasurable
    unfold F Function.uncurry radialWitnessFourierPhase
    fun_prop
  have hRot (θ : ℝ) : (∫ z, F z θ) = planarWitnessFourier μ ξ := by
    unfold planarWitnessFourier μ
    rw [planarWitnessPositiveTaper_integral volume g.continuous.measurable g.integrable
      (radialWitnessFourierPhase_continuous ξ).measurable
      (fun z => (radialWitnessFourierPhase_norm ξ z).le)]
    let u := Complex.exp ((θ : ℂ)*Complex.I)
    have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    let e := planarWitnessRotation u hu
    let f (z : ℂ) := g z • radialWitnessFourierPhase ξ z
    have h := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding f
    have hg (z : ℂ) : f (e z) = F z θ := by
      change g (u*z) • radialWitnessFourierPhase ξ (u*z) = g z • radialWitnessFourierPhase ξ (u*z)
      rw [hR u z hu]
    simp_rw [hg] at h
    exact h
  have he : planarWitnessFourier μ ξ =
      ∫ z, g z • (poissonBesselKernel (‖ξ‖^2) (radialWitnessProjection z) : ℂ) := by
    have hs := integral_integral_swap hF
    change (∫ z : ℂ, ∫ θ, F z θ ∂radialWitnessAngle) =
      ∫ θ, (∫ z : ℂ, F z θ) ∂radialWitnessAngle at hs
    simp_rw [hRot] at hs
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hs
    unfold F at hs
    simp_rw [integral_smul, radialWitness_rotatedPhase_angle] at hs
    exact hs.symm
  rw [he]
  let J (y : ℝ≥0) := (poissonBesselKernel (‖ξ‖^2) y : ℂ)
  have hJm : Measurable J := by
    apply Complex.continuous_ofReal.measurable.comp
    let f (y : ℝ≥0) (θ : ℝ) := Real.cos (2*Real.sqrt (‖ξ‖^2*(y : ℝ))*Real.cos θ)
    have hf : Continuous (fun p : ℝ≥0 × ℝ => f p.1 p.2) := by unfold f; fun_prop
    have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ)) (f := f) hf
      (isCompact_Icc (a := (0 : ℝ)) (b := 2*Real.pi))
    convert (h.div_const (2*Real.pi)).measurable using 1
    funext y
    rw [poissonBesselKernel, intervalIntegral.integral_of_le (by positivity),
      integral_Icc_eq_integral_Ioc]
  have hJb (y : ℝ≥0) : ‖J y‖ ≤ 1 := by
    change ‖(poissonBesselKernel (‖ξ‖^2) y : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, poissonBesselKernel, abs_div,
      abs_of_pos (show 0 < 2*Real.pi by positivity)]
    apply (div_le_one (by positivity)).mpr
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun θ => Real.cos (2*Real.sqrt (‖ξ‖^2*(y : ℝ))*Real.cos θ))
      (a := 0) (b := 2*Real.pi) (C := 1) (fun θ _ => Real.abs_cos_le_one _)
    rwa [Real.norm_eq_abs, sub_zero, abs_of_pos (show 0 < 2*Real.pi by positivity), one_mul] at h
  have hJint : μ.Integrable (J ∘ radialWitnessProjection) :=
    signedPlanar_integrable_bounded μ (hJm.comp radialWitnessProjection_continuous.measurable)
      (fun z => hJb _)
  have hEq : (poissonWitnessTransform (μ.map radialWitnessProjection) (‖ξ‖^2) : ℂ) =
      ∫ᵛ y, J y ∂<•(μ.map radialWitnessProjection) := by
    -- Use the original signed transform, finite Jordan parts and integral of a real cast.
    let ν : SignedMeasure ℝ≥0 := μ.map radialWitnessProjection
    change (poissonWitnessTransform ν (‖ξ‖^2) : ℂ) = ∫ᵛ y, J y ∂<•ν
    conv_rhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition ν]
    change (poissonWitnessTransform ν (‖ξ‖^2) : ℂ) =
      ∫ᵛ y, J y ∂<•(ν.toJordanDecomposition.posPart.toSignedMeasure -
        ν.toJordanDecomposition.negPart.toSignedMeasure)
    rw [VectorMeasure.integral_sub_vectorMeasure, VectorMeasure.integral_toSignedMeasure,
      VectorMeasure.integral_toSignedMeasure]
    · unfold J poissonWitnessTransform
      rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_sub]
    all_goals
      rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
      exact (integrable_const (1 : ℝ)).mono' hJm.aestronglyMeasurable (Filter.Eventually.of_forall hJb)
  rw [hEq, VectorMeasure.integral_map radialWitnessProjection_continuous.measurable hJm.aestronglyMeasurable hJint]
  exact (planarWitnessPositiveTaper_integral volume g.continuous.measurable g.integrable
    (hJm.comp radialWitnessProjection_continuous.measurable) (fun z => hJb _)).symm

private noncomputable def planarWitnessSmallScale (n : ℕ) : ℝ := ((n : ℝ)+2)⁻¹

private theorem planarWitnessSmallScale_pos (n : ℕ) : 0 < planarWitnessSmallScale n := by
  unfold planarWitnessSmallScale
  positivity

private theorem planarWitnessSmallScale_tendsto : Tendsto planarWitnessSmallScale atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop (R := ℝ)))

private theorem planarWitnessFourier_annulus_compact (σ : SignedMeasure ℂ) {b B : ℝ}
    (h : tsupport (planarWitnessFourier σ) ⊆ {x | ‖x‖ ∈ Icc b B}) :
    HasCompactSupport (planarWitnessFourier σ) := by
  apply (isCompact_closedBall (0 : ℂ) B).of_isClosed_subset isClosed_closure
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using (h hz).2

/-- Band-limited planar mollification with the exact variation, moment, and
pairing controls, allowing nonradial input. Rotation invariance is preserved
whenever the input has it. -/
theorem exists_planarFourierWitness_near (σ : SignedMeasure ℂ) {b : ℝ} (hb : 1 < b)
    (hgap : ∀ ξ : ℂ, ‖ξ‖ ≤ b → planarWitnessFourier σ ξ = 0)
    {P : Prop} {M : ℝ}
    (hM : P → Integrable (fun z : ℂ => ‖z‖^2) σ.totalVariation ∧
      (∫ z, ‖z‖^2 ∂σ.totalVariation) < M)
    {f : ℂ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    {η : ℝ} (hη : 0 < η) :
    ∃ τ : SignedMeasure ℂ, ∃ b' B : ℝ, 1 < b' ∧ b' < B ∧
      ((∀ u ξ : ℂ, ‖u‖ = 1 → planarWitnessFourier σ (u*ξ) = planarWitnessFourier σ ξ) →
        (∀ u ξ : ℂ, ‖u‖ = 1 → planarWitnessFourier τ (u*ξ) = planarWitnessFourier τ ξ)) ∧
      ContDiff ℝ ∞ (planarWitnessFourier τ) ∧
      (∀ ξ : ℂ, ‖ξ‖ ≤ b' → planarWitnessFourier τ ξ = 0) ∧
      (∀ ξ : ℂ, B < ‖ξ‖ → planarWitnessFourier τ ξ = 0) ∧
      τ.totalVariation univ ≤ σ.totalVariation univ ∧
      (P → Integrable (fun z : ℂ => ‖z‖^2) τ.totalVariation ∧
        (∫ z, ‖z‖^2 ∂τ.totalVariation) < M) ∧
      |(∫ᵛ z, f z ∂<•τ) - (∫ᵛ z, f z ∂<•σ)| < η := by
  classical
  let e := planarWitnessSmallScale
  have he : Tendsto e atTop (𝓝 0) := planarWitnessSmallScale_tendsto
  have hpos := planarWitnessSmallScale_pos
  have hη2 : 0 < η/2 := by positivity
  have hclose := (planarWitnessCosineTaper_pairing_tendsto σ planarWitnessFrequencyMeasure
    he hf hC).eventually (Metric.ball_mem_nhds _ hη2)
  obtain ⟨n, hn, hne⟩ := (hclose.and (he.eventually_lt_const (by linarith : 0 < b-1))).exists
  let ε := e n
  let ψ := planarWitnessCosineTaper planarWitnessFrequencyMeasure ε
  let S := planarWitnessTaper σ ψ
  have hε : 0 < ε := hpos n
  have hgapS := planarWitnessCosineTaper_fourier_gap σ planarWitnessFrequencyMeasure hε.le
    planarWitnessFrequencyMeasure_ae_unit hgap
  have hSm := planarWitnessFrequencyBump_taper_fourier_contDiff σ hε.ne'
  have hSle : S.totalVariation ≤ σ.totalVariation :=
    planarWitnessTaper_variation_le σ (planarWitnessCosineTaper_continuous _ _).measurable
      (planarWitnessCosineTaper_norm _ _)
  have hSi : Integrable (fun z : ℂ => ‖z‖^2) S.totalVariation :=
    planarWitnessFrequencyBump_taper_allMoments σ hε 2
  let m := ∫ z, ‖z‖^2 ∂S.totalVariation
  let M' := if P then M else m+1
  have hstrict : m < M' := by
    by_cases hp : P
    · rw [show M' = M from ite_eq_left hp]
      obtain ⟨hi, hl⟩ := hM hp
      exact (integral_mono_measure hSle (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi).trans_lt hl
    · simp [M', hp]
  let K := planarWitnessBandKernel
  let K₂ := ∫ z, ‖z‖^2 ∂K
  let V := S.totalVariation.real univ
  have hlim : Tendsto (fun k => m + (e k)^2 * K₂ * V) atTop (𝓝 m) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero] using
      tendsto_const_nhds.add (((he.pow 2).mul_const K₂).mul_const V)
  have hδclose := (planarWitnessConvolution_scaled_pairing_tendsto S K he hf hC).eventually
    (Metric.ball_mem_nhds _ hη2)
  obtain ⟨k, hk, hkb⟩ := (hδclose.and (hlim.eventually_lt_const hstrict)).exists
  let δ := e k
  let κ := planarWitnessScaleKernel K δ
  let τ := planarWitnessConvolution S κ
  let L := b-ε
  let U := max (4*Real.pi/δ) (L+1)
  have hδ : 0 < δ := hpos k
  have hL : 1 < L := by dsimp only [L, ε]; linarith
  have hU : L < U := (lt_add_one L).trans_le (le_max_right _ _)
  have hband (ξ : ℂ) (hξ : U < ‖ξ‖) :
      (∫ z, radialWitnessFourierPhase ξ z ∂κ) = 0 :=
    planarWitnessBandKernel_scaled_fourier_zero hδ ((le_max_left _ _).trans_lt hξ)
  have hrad (hR : ∀ u ξ : ℂ, ‖u‖ = 1 → planarWitnessFourier σ (u*ξ) = planarWitnessFourier σ ξ)
      (u ξ : ℂ) (hu : ‖u‖ = 1) :
      planarWitnessFourier τ (u*ξ) = planarWitnessFourier τ ξ := by
    have hSr := planarWitnessFrequencyBump_taper_fourier_radial σ ε hR
    unfold τ
    rw [planarWitnessConvolution_fourier, planarWitnessConvolution_fourier, hSr _ _ hu]
    unfold κ K
    simp only [planarWitnessScaleKernel_fourier, ← mul_smul_comm,
      planarWitnessBandKernel_fourier_radial u _ hu]
    rfl
  have hsd : ContDiff ℝ ∞ (planarWitnessFourier τ) := by
    have H : planarWitnessFourier τ = fun ξ => planarWitnessFourier S ξ *
        ∫ z, radialWitnessFourierPhase (δ • ξ) z ∂planarWitnessBandKernel := by
      funext ξ
      rw [show planarWitnessFourier τ ξ = _ from planarWitnessConvolution_fourier S κ ξ]
      exact congrArg (planarWitnessFourier S ξ * ·) (planarWitnessScaleKernel_fourier K δ ξ)
    rw [H]
    exact hSm.mul (planarWitnessBandKernel_fourier_contDiff.comp (by fun_prop))
  refine ⟨τ, L, U, hL, hU, hrad, hsd, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ hξ
    exact (planarWitnessConvolution_fourier S κ ξ).trans (by rw [hgapS ξ hξ, zero_mul])
  · intro ξ hξ
    exact (planarWitnessConvolution_fourier S κ ξ).trans (by rw [hband ξ hξ, mul_zero])
  · exact (planarWitnessConvolution_mass_le S κ).trans (hSle _)
  · intro hp
    have hl := planarWitnessConvolution_scaled_secondMoment_le S K δ hSi
      planarWitnessBandKernel_secondMoment planarWitnessBandKernel_centered
    obtain ⟨hκcenter,hκmoment,_⟩ := planarWitnessScaleKernel_moments K δ
      planarWitnessBandKernel_secondMoment planarWitnessBandKernel_centered
    have hi := (planarWitnessConvolution_secondMoment_le S κ hSi hκmoment hκcenter).1
    exact ⟨hi, hl.trans_lt (show m + δ^2 * K₂ * V < M from (ite_eq_left hp : M' = M) ▸ hkb)⟩
  · change dist (∫ᵛ z, f z ∂<•S) (∫ᵛ z, f z ∂<•σ) < η/2 at hn
    change dist (∫ᵛ z, f z ∂<•τ) (∫ᵛ z, f z ∂<•S) < η/2 at hk
    rw [← Real.dist_eq]
    exact (dist_triangle (∫ᵛ z, f z ∂<•τ) (∫ᵛ z, f z ∂<•S) _).trans_lt (by linarith)

/-- On the plane, band-limited radial mollification retains the strict
variation bound and any imposed strict second-moment bound, and approaches
the input in a prescribed bounded continuous pairing. -/
theorem exists_planarSmoothWitness_near (σ : SignedMeasure ℂ) {b : ℝ} (hb : 1 < b)
    (hgap : ∀ ξ : ℂ, ‖ξ‖ ≤ b → planarWitnessFourier σ ξ = 0)
    (hR : ∀ u ξ : ℂ, ‖u‖ = 1 → planarWitnessFourier σ (u*ξ) = planarWitnessFourier σ ξ)
    {P : Prop} {M : ℝ}
    (hM : P → Integrable (fun z : ℂ => ‖z‖^2) σ.totalVariation ∧
      (∫ z, ‖z‖^2 ∂σ.totalVariation) < M)
    {f : ℂ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    {η : ℝ} (hη : 0 < η) :
    ∃ τ : SignedMeasure ℂ, ∃ g : 𝓢(ℂ,ℝ), ∃ b' B : ℝ,
      1 < b' ∧ b' < B ∧ τ = (volume : Measure ℂ).withDensityᵥ g ∧
      (∀ u z : ℂ, ‖u‖ = 1 → g (u*z) = g z) ∧
      ContDiff ℝ ∞ (planarWitnessFourier τ) ∧
      (∀ ξ : ℂ, ‖ξ‖ ≤ b' → planarWitnessFourier τ ξ = 0) ∧
      (∀ ξ : ℂ, B < ‖ξ‖ → planarWitnessFourier τ ξ = 0) ∧
      τ.totalVariation univ ≤ σ.totalVariation univ ∧
      (P → (∫ z, ‖z‖^2 ∂τ.totalVariation) < M) ∧
      |(∫ᵛ z, f z ∂<•τ) - (∫ᵛ z, f z ∂<•σ)| < η := by
  obtain ⟨τ, L, U, hL, hU, hrot, hsd, hlow, hhigh, hnorm, hm', hd⟩ :=
    exists_planarFourierWitness_near σ hb hgap hM hf hC hη
  have hc : HasCompactSupport (planarWitnessFourier τ) := by
    apply planarWitnessFourier_annulus_compact (b := L) (B := U) τ
    apply closure_minimal _ (isClosed_Icc.preimage continuous_norm)
    intro ξ hξ
    exact ⟨le_of_not_gt (fun h => hξ (hlow ξ h.le)),
      le_of_not_gt (fun h => hξ (hhigh ξ h))⟩
  obtain ⟨g, hg, hRg⟩ := planarWitnessFourier_schwartz_density τ (hrot hR) hsd hc
  exact ⟨τ, g, L, U, hL, hU, hg, hRg, hsd, hlow, hhigh, hnorm, fun hp => (hm' hp).2, hd⟩

private theorem signedWitness_pairing_vector (σ : SignedMeasure ℝ≥0)
    {f : ℝ≥0 → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) :
    smoothWitnessPairing σ f = ∫ᵛ y, f y ∂<•σ := by
  let p := σ.toJordanDecomposition.posPart
  let q := σ.toJordanDecomposition.negPart
  conv_rhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition σ]
  change _ = ∫ᵛ y, f y ∂<•(p.toSignedMeasure - q.toSignedMeasure)
  rw [VectorMeasure.integral_sub_vectorMeasure, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]
  · rfl
  all_goals
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact (integrable_const C).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hC)

private theorem radialWitnessLift_pairing_vector (σ : SignedMeasure ℝ≥0)
    {f : ℝ≥0 → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) :
    (∫ᵛ z, f (radialWitnessProjection z) ∂<•radialWitnessLift σ) = smoothWitnessPairing σ f := by
  let μ := radialWitnessLift σ
  let p := μ.toJordanDecomposition.posPart
  let q := μ.toJordanDecomposition.negPart
  change (∫ᵛ z, f (radialWitnessProjection z) ∂<•μ) = _
  conv_lhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition μ]
  change (∫ᵛ z, f (radialWitnessProjection z) ∂<•(p.toSignedMeasure - q.toSignedMeasure)) = _
  rw [VectorMeasure.integral_sub_vectorMeasure, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]
  · exact radialWitnessLift_pairing σ hf
  all_goals
    exact signedPlanar_integrable_bounded _ (hf.comp radialWitnessProjection_continuous.measurable)
      (fun z => hC _)

private theorem radialWitnessProjection_variation_le (σ : SignedMeasure ℂ) :
    (SignedMeasure.totalVariation (σ.map radialWitnessProjection)) ≤ σ.totalVariation.map radialWitnessProjection := by
  simp only [SignedMeasure.totalVariation_eq_variation]
  exact VectorMeasure.variation_map_le

private theorem radialWitnessLift_integrable_secondMoment (σ : SignedMeasure ℝ≥0)
    (h : Integrable (fun y : ℝ≥0 => (y : ℝ)) σ.totalVariation) :
    Integrable (fun z : ℂ => ‖z‖^2) (radialWitnessLift σ).totalVariation := by
  rw [← radialWitnessLift_variation_projection σ] at h
  have hi := (integrable_map_measure NNReal.continuous_coe.aestronglyMeasurable
    radialWitnessProjection_continuous.measurable.aemeasurable).mp h
  refine (hi.const_mul 4).congr (Filter.Eventually.of_forall fun z => ?_)
  change 4*(‖z‖^2/4) = ‖z‖^2
  ring

/-- The projection of a planar Schwartz density has every integer moment
with respect to its Jordan variation. -/
theorem planarWitnessRadialDensity_projection_moments (g : 𝓢(ℂ,ℝ)) (m : ℕ) :
    Integrable (fun y : ℝ≥0 => (y : ℝ)^m)
      (SignedMeasure.totalVariation (((volume : Measure ℂ).withDensityᵥ g).map radialWitnessProjection)) := by
  let S : SignedMeasure ℂ := (volume : Measure ℂ).withDensityᵥ g
  have hP : Continuous (fun y : ℝ≥0 => (y : ℝ)^m) := NNReal.continuous_coe.pow _
  apply Integrable.mono_measure _ (radialWitnessProjection_variation_le S)
  apply (integrable_map_measure hP.aestronglyMeasurable
    radialWitnessProjection_continuous.measurable.aemeasurable).mpr
  change Integrable (fun z : ℂ => (‖z‖^2/4)^m) S.totalVariation
  rw [show S.totalVariation = (volume : Measure ℂ).withDensity (fun z => ‖g z‖ₑ) by
    rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ g.integrable]]
  rw [integrable_withDensity_iff_integrable_smul' g.continuous.measurable.eNorm
    (Filter.Eventually.of_forall fun _ => by simp)]
  simp only [toReal_eNorm, smul_eq_mul, div_pow, ← pow_mul]
  convert (g.integrable_pow_mul volume (2*m)).div_const (4^m) using 1
  funext z
  ring

private theorem radialWitnessProjection_budget (σ : SignedMeasure ℂ)
    (h : Integrable (fun z : ℂ => ‖z‖^2) σ.totalVariation) :
    (∫ y : ℝ≥0, (y : ℝ) ∂(SignedMeasure.totalVariation (σ.map radialWitnessProjection))) ≤
      (∫ z, ‖z‖^2 ∂σ.totalVariation)/4 := by
  have hi : Integrable (fun y : ℝ≥0 => (y : ℝ)) (σ.totalVariation.map radialWitnessProjection) := by
    apply (integrable_map_measure NNReal.continuous_coe.aestronglyMeasurable
      radialWitnessProjection_continuous.measurable.aemeasurable).mpr
    exact h.div_const 4
  refine (integral_mono_measure (radialWitnessProjection_variation_le σ)
    (Filter.Eventually.of_forall fun y => y.coe_nonneg) hi).trans_eq ?_
  rw [integral_map radialWitnessProjection_continuous.measurable.aemeasurable
    NNReal.continuous_coe.aestronglyMeasurable]
  change (∫ z, ‖z‖^2/4 ∂σ.totalVariation) = _
  exact integral_div (4 : ℝ) _

private theorem planarWitnessRadialDensity_secondMoment (g : 𝓢(ℂ,ℝ)) :
    Integrable (fun z : ℂ => ‖z‖^2) (SignedMeasure.totalVariation ((volume : Measure ℂ).withDensityᵥ g)) := by
  rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ g.integrable,
    integrable_withDensity_iff_integrable_smul' g.continuous.measurable.eNorm
      (Filter.Eventually.of_forall fun _ => by simp)]
  simpa only [toReal_eNorm, smul_eq_mul, mul_comm] using g.integrable_pow_mul volume 2

private theorem radialWitnessProjection_pairing_vector (σ : SignedMeasure ℂ)
    {f : ℝ≥0 → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) :
    smoothWitnessPairing (σ.map radialWitnessProjection) f =
      ∫ᵛ z, f (radialWitnessProjection z) ∂<•σ := by
  rw [signedWitness_pairing_vector _ hf hC]
  exact VectorMeasure.integral_map radialWitnessProjection_continuous.measurable hf.aestronglyMeasurable
    (signedPlanar_integrable_bounded σ (hf.comp radialWitnessProjection_continuous.measurable)
      (fun z => hC _))

set_option maxHeartbeats 600000 in
private theorem planarWitnessRadialDensity_projection_spectrum (g : 𝓢(ℂ,ℝ))
    (hR : ∀ u z : ℂ, ‖u‖ = 1 → g (u*z) = g z) {b B : ℝ}
    (hb : 1 < b) (hB : b < B)
    (hSmooth : ContDiff ℝ ∞ (planarWitnessFourier ((volume : Measure ℂ).withDensityᵥ g)))
    (hgap : ∀ ξ : ℂ, ‖ξ‖ ≤ b → planarWitnessFourier ((volume : Measure ℂ).withDensityᵥ g) ξ = 0)
    (hband : ∀ ξ : ℂ, B < ‖ξ‖ → planarWitnessFourier ((volume : Measure ℂ).withDensityᵥ g) ξ = 0) :
    ContDiff ℝ ∞ (poissonWitnessTransform (((volume : Measure ℂ).withDensityᵥ g).map radialWitnessProjection)) ∧
    tsupport (poissonWitnessTransform (((volume : Measure ℂ).withDensityᵥ g).map radialWitnessProjection))
      ⊆ Icc (b^2) (B^2) := by
  let μ : SignedMeasure ℂ := (volume : Measure ℂ).withDensityᵥ g
  let F := poissonWitnessTransform (μ.map radialWitnessProjection)
  let H := planarWitnessFourier μ
  change ∀ ξ, ‖ξ‖ ≤ b → H ξ = 0 at hgap
  change ∀ ξ, B < ‖ξ‖ → H ξ = 0 at hband
  have hb0 : 0 < b := by linarith
  have hB0 : 0 < B := hb0.trans hB
  have h (t : ℝ) (ht : 0 ≤ t) : F t = (H ((Real.sqrt t : ℝ) : ℂ)).re := by
    have he := planarWitness_radialDensity_project_fourier g hR ((Real.sqrt t : ℝ) : ℂ)
    change H ((Real.sqrt t : ℝ) : ℂ) = (F (‖((Real.sqrt t : ℝ) : ℂ)‖^2) : ℂ) at he
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht] at he
    exact (congrArg Complex.re he).symm
  have hbelow (t : ℝ) (ht : t ≤ b^2) : F t = 0 := by
    by_cases hpos : 0 ≤ t
    · rw [h t hpos, hgap _ ?_, Complex.zero_re]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_iff).mpr ⟨hb0.le, ht⟩
    · have he (y : ℝ≥0) : poissonBesselKernel t y = poissonBesselKernel 0 y := by
        unfold poissonBesselKernel
        rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) y.coe_nonneg),
          zero_mul, Real.sqrt_zero]
      have hz : F t = F 0 := by unfold F poissonWitnessTransform; simp_rw [he]
      rw [hz, h 0 le_rfl, Real.sqrt_zero, Complex.ofReal_zero, hgap 0 (by simpa using hb0.le),
        Complex.zero_re]
  have habove (t : ℝ) (ht : B^2 < t) : F t = 0 := by
    have ht0 : 0 ≤ t := (sq_nonneg B).trans ht.le
    rw [h t ht0, hband _ ?_, Complex.zero_re]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.lt_sqrt hB0.le).mpr ht
  refine ⟨?_, closure_minimal ?_ isClosed_Icc⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : 0 < t
    · have hlocal : ContDiffAt ℝ ∞ (fun y : ℝ => (H ((Real.sqrt y : ℝ) : ℂ)).re) t :=
        Complex.reCLM.contDiff.contDiffAt.comp t
          (hSmooth.contDiffAt.comp t
            (Complex.ofRealCLM.contDiff.contDiffAt.comp t (Real.contDiffAt_sqrt ht.ne')))
      have he : ∀ᶠ y in 𝓝 t, 0 < y := Ioi_mem_nhds ht
      exact hlocal.congr_of_eventuallyEq (he.mono (fun y hy => h y hy.le))
    · have hl : t < b^2 := (le_of_not_gt ht).trans_lt (by positivity)
      have he : ∀ᶠ y in 𝓝 t, y < b^2 := Iio_mem_nhds hl
      exact contDiffAt_const.congr_of_eventuallyEq (he.mono (fun y hy => hbelow y hy.le))
  · intro t ht
    rw [Function.mem_support] at ht
    exact ⟨le_of_not_gt (fun hlt => ht (hbelow t hlt.le)),
      le_of_not_gt (fun hlt => ht (habove t hlt))⟩

set_option maxHeartbeats 600000 in
/-- The smooth witnesses of Lemma 2 are dense for every bounded continuous
pairing, with all four stated restrictions and a strict finite budget
whenever the original witness has one. -/
theorem exists_smoothSpectralWitness_near (σ : SignedMeasure ℝ≥0) {a : ℝ≥0∞} (ha : a ≠ 0)
    (hTV : σ.totalVariation.real univ ≤ 1)
    (hA : a ≠ ⊤ → Integrable (fun y : ℝ≥0 => (y : ℝ)) σ.totalVariation ∧
      (∫ y : ℝ≥0, (y : ℝ) ∂σ.totalVariation) ≤ a.toReal)
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, poissonWitnessTransform σ t = 0)
    {f : ℝ≥0 → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C)
    {η : ℝ} (hη : 0 < η) :
    ∃ τ : SignedMeasure ℝ≥0, ∃ b B : ℝ,
      1 < b ∧ b < B ∧ τ.totalVariation.real univ < 1 ∧
      (a ≠ ⊤ → (∫ y : ℝ≥0, (y : ℝ) ∂τ.totalVariation) < a.toReal) ∧
      (∀ m : ℝ, 1 ≤ m → Integrable (fun y : ℝ≥0 => (y : ℝ)^m) τ.totalVariation) ∧
      ContDiff ℝ ∞ (poissonWitnessTransform τ) ∧
      tsupport (poissonWitnessTransform τ) ⊆ Icc b B ∧
      (∃ d : ℝ≥0 → ℝ, Continuous d ∧ Integrable d smoothWitnessHalfLineVolume ∧
        τ = smoothWitnessHalfLineVolume.withDensityᵥ d ∧
        ∃ G : 𝓢(ℂ,ℝ), ∀ z, d (radialWitnessProjection z) = G z) ∧
      |smoothWitnessPairing τ f - smoothWitnessPairing σ f| < η := by
  have hη2 : 0 < η/2 := by positivity
  obtain ⟨s, l, hl, hTVs, hAs, hgs, hc⟩ := exists_strictSpectralWitness_near σ hTV hgap hf hC hη2
  have hl0 : 0 < l := by linarith
  have hl' : 1 < Real.sqrt l := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by simpa using hl)
  let S := radialWitnessLift s
  have hgs' (ξ : ℂ) (hξ : ‖ξ‖ ≤ Real.sqrt l) : planarWitnessFourier S ξ = 0 := by
    rw [planarWitnessFourier_radialWitnessLift, hgs _ ⟨sq_nonneg _, ?_⟩, Complex.ofReal_zero]
    exact (sq_le_sq₀ (norm_nonneg ξ) (Real.sqrt_nonneg _)).mpr hξ |>.trans_eq
      (Real.sq_sqrt hl0.le)
  have hSr (u ξ : ℂ) (hu : ‖u‖ = 1) :
      planarWitnessFourier S (u*ξ) = planarWitnessFourier S ξ := by
    simp only [S, planarWitnessFourier_radialWitnessLift, norm_mul, hu, one_mul]
  have hSb (ha' : a ≠ ⊤) :
      Integrable (fun z : ℂ => ‖z‖^2) S.totalVariation ∧
        (∫ z, ‖z‖^2 ∂S.totalVariation) < 4*a.toReal := by
    have ha0 : 0 < a.toReal := ENNReal.toReal_pos ha ha'
    obtain ⟨hi, hi'⟩ := hAs _ ha0 (hA ha').1 (hA ha').2
    exact ⟨radialWitnessLift_integrable_secondMoment s hi,
      (radialWitnessLift_secondMoment s).trans_lt (by linarith)⟩
  obtain ⟨T, g, r, R, hr, hR, hTg, hRg, hsm, hlg, hbg, hTVT, hTb, hnear⟩ :=
    exists_planarSmoothWitness_near S hl' hgs' hSr hSb
      (hf.comp radialWitnessProjection_continuous) (fun z => hC _) hη2
  let τ : SignedMeasure ℝ≥0 := T.map radialWitnessProjection
  have hspec :=
    planarWitnessRadialDensity_projection_spectrum g hRg hr hR
      (hTg ▸ hsm) (hTg ▸ hlg) (hTg ▸ hbg)
  rw [← hTg] at hspec
  refine ⟨τ, r^2, R^2, by nlinarith, by nlinarith, ?_, ?_, ?_, hspec.1, hspec.2, ?_, ?_⟩
  · have hle := radialWitnessProjection_variation_le T univ
    rw [Measure.map_apply radialWitnessProjection_continuous.measurable MeasurableSet.univ,
      preimage_univ, ← radialWitnessLift_totalVariation] at hle
    apply lt_of_le_of_lt _ hTVs
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    calc
      τ.totalVariation univ ≤ T.totalVariation univ := by
        exact (radialWitnessProjection_variation_le T univ).trans_eq
          (by rw [Measure.map_apply radialWitnessProjection_continuous.measurable MeasurableSet.univ, preimage_univ])
      _ ≤ _ := hTVT.trans_eq (radialWitnessLift_totalVariation s)
  · intro ha'
    have hi : Integrable (fun z : ℂ => ‖z‖^2) T.totalVariation := by
      rw [hTg]
      exact planarWitnessRadialDensity_secondMoment g
    exact (radialWitnessProjection_budget T hi).trans_lt ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
      (by simpa only [mul_comm a.toReal] using hTb ha'))
  · intro m hm
    let n := ⌈m⌉₊
    have hi : Integrable (fun y : ℝ≥0 => (y : ℝ)^n) τ.totalVariation := by
      dsimp only [τ]
      rw [hTg]
      exact planarWitnessRadialDensity_projection_moments g n
    have hcp : Continuous (fun y : ℝ≥0 => (y : ℝ)^m) :=
      NNReal.continuous_coe.rpow_const (fun _ => Or.inr (by linarith))
    apply ((integrable_const (1 : ℝ)).add hi).mono' hcp.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun y => by
      have hp : 0 ≤ (y : ℝ)^m := Real.rpow_nonneg y.coe_nonneg _
      change ‖(y : ℝ)^m‖ ≤ 1+(y : ℝ)^n
      rw [Real.norm_of_nonneg hp]
      by_cases hy : (y : ℝ) ≤ 1
      · exact (Real.rpow_le_one y.coe_nonneg hy (by linarith)).trans
          (le_add_of_nonneg_right (by positivity))
      · rw [← Real.rpow_natCast]
        exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hy) (Nat.le_ceil m)).trans
          (le_add_of_nonneg_left zero_le_one)
  · dsimp only [τ]
    rw [hTg]
    exact planarWitness_radialDensity_project g hRg
  · change |(∫ᵛ z, f (radialWitnessProjection z) ∂<•T) -
      (∫ᵛ z, f (radialWitnessProjection z) ∂<•radialWitnessLift s)| < η/2 at hnear
    rw [radialWitnessLift_pairing_vector s hf.measurable hC,
      ← radialWitnessProjection_pairing_vector T hf.measurable hC] at hnear
    exact (abs_sub_le (smoothWitnessPairing τ f) (smoothWitnessPairing s f) (smoothWitnessPairing σ f)).trans_lt
      (by linarith)

/-- The signed laws contributing to the dual supremum, using no moment
restriction at the infinite budget. -/
def IsSpectralWitnessAtBudget (a : ℝ≥0∞) (σ : SignedMeasure ℝ≥0) : Prop :=
  σ.totalVariation.real univ ≤ 1 ∧
  (a ≠ ⊤ → Integrable (fun y : ℝ≥0 => (y : ℝ)) σ.totalVariation ∧
    (∫ y : ℝ≥0, (y : ℝ) ∂σ.totalVariation) ≤ a.toReal) ∧
  ∀ t ∈ Icc (0 : ℝ) 1, poissonWitnessTransform σ t = 0

/-- A witness satisfying the four restrictions of the smooth-witness lemma. -/
def IsSmoothSpectralWitnessAtBudget (a : ℝ≥0∞) (σ : SignedMeasure ℝ≥0) : Prop :=
  σ.totalVariation.real univ < 1 ∧
  (a ≠ ⊤ → (∫ y : ℝ≥0, (y : ℝ) ∂σ.totalVariation) < a.toReal) ∧
  (∀ m : ℝ, 1 ≤ m → Integrable (fun y : ℝ≥0 => (y : ℝ)^m) σ.totalVariation) ∧
  ContDiff ℝ ∞ (poissonWitnessTransform σ) ∧
  (∃ b B : ℝ, 1 < b ∧ b < B ∧ tsupport (poissonWitnessTransform σ) ⊆ Icc b B) ∧
  ∃ d : ℝ≥0 → ℝ, Continuous d ∧ Integrable d smoothWitnessHalfLineVolume ∧
    σ = smoothWitnessHalfLineVolume.withDensityᵥ d ∧
    ∃ G : 𝓢(ℂ,ℝ), ∀ z, d (radialWitnessProjection z) = G z

private theorem IsSmoothSpectralWitnessAtBudget.isSpectralWitnessAtBudget
    {a : ℝ≥0∞} {σ : SignedMeasure ℝ≥0} (h : IsSmoothSpectralWitnessAtBudget a σ) :
    IsSpectralWitnessAtBudget a σ := by
  obtain ⟨hTV, ha, hm, -, ⟨b, B, hb, -, hs⟩, -⟩ := h
  refine ⟨hTV.le, fun h => ⟨?_, (ha h).le⟩, ?_⟩
  · simpa only [Real.rpow_one] using hm 1 le_rfl
  · intro t ht
    by_contra hz
    have ht' : t ∈ tsupport (poissonWitnessTransform σ) := subset_closure hz
    exact (not_le_of_gt (ht.2.trans_lt hb)) (hs ht').1

private theorem exists_smoothSpectralWitnessAtBudget_near {a : ℝ≥0∞} (ha : a ≠ 0)
    {σ : SignedMeasure ℝ≥0} (hσ : IsSpectralWitnessAtBudget a σ)
    {f : ℝ≥0 → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C)
    {η : ℝ} (hη : 0 < η) :
    ∃ τ : SignedMeasure ℝ≥0, IsSmoothSpectralWitnessAtBudget a τ ∧
      |smoothWitnessPairing τ f - smoothWitnessPairing σ f| < η := by
  obtain ⟨τ, b, B, hb, hB, hTV, hA, hm, hsm, hs, hd, hnear⟩ :=
    exists_smoothSpectralWitness_near σ ha hσ.1 hσ.2.1 hσ.2.2 hf hC hη
  exact ⟨τ, ⟨hTV, hA, hm, hsm, ⟨b, B, hb, hB, hs⟩, hd⟩, hnear⟩

/-- Lemma 2. The exact signed spectral dual supremum is unchanged by imposing
the strict budgets, all positive moments from order one, and the smooth
compact spectral and Schwartz density restrictions. -/
theorem spectralWitness_sSup_eq_smooth {a : ℝ≥0∞} (ha : a ≠ 0)
    {f : ℝ≥0 → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) :
    sSup {v : ℝ | ∃ σ : SignedMeasure ℝ≥0, IsSpectralWitnessAtBudget a σ ∧
      v = smoothWitnessPairing σ f} =
      sSup {v : ℝ | ∃ σ : SignedMeasure ℝ≥0, IsSmoothSpectralWitnessAtBudget a σ ∧
        v = smoothWitnessPairing σ f} := by
  let A := {v : ℝ | ∃ σ : SignedMeasure ℝ≥0, IsSpectralWitnessAtBudget a σ ∧
      v = smoothWitnessPairing σ f}
  let S := {v : ℝ | ∃ σ : SignedMeasure ℝ≥0, IsSmoothSpectralWitnessAtBudget a σ ∧
        v = smoothWitnessPairing σ f}
  change sSup A = sSup S
  have hsub : S ⊆ A := by
    rintro v ⟨σ, hσ, rfl⟩
    exact ⟨σ, hσ.isSpectralWitnessAtBudget, rfl⟩
  have h0 : IsSpectralWitnessAtBudget a 0 := by
    simp [IsSpectralWitnessAtBudget, SignedMeasure.totalVariation_zero, poissonWitnessTransform,
      SignedMeasure.toJordanDecomposition_zero]
  have hA : A.Nonempty := ⟨_, 0, h0, rfl⟩
  have hS : S.Nonempty := by
    obtain ⟨σ, hσ, -⟩ := exists_smoothSpectralWitnessAtBudget_near ha h0 hf hC zero_lt_one
    exact ⟨_, σ, hσ, rfl⟩
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
  have hbounded : BddAbove A := by
    refine ⟨C, ?_⟩
    rintro v ⟨σ, hσ, rfl⟩
    let p := σ.toJordanDecomposition.posPart
    let q := σ.toJordanDecomposition.negPart
    have hp : ‖∫ y, f y ∂p‖ ≤ C * p.real univ :=
      norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hC)
    have hq : ‖∫ y, f y ∂q‖ ≤ C * q.real univ :=
      norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hC)
    have he : p.real univ + q.real univ = σ.totalVariation.real univ :=
      (measureReal_add_apply (μ₁ := p) (μ₂ := q) (s := univ)).symm
    change (∫ y, f y ∂p) - (∫ y, f y ∂q) ≤ C
    calc
      _ ≤ ‖(∫ y, f y ∂p) - (∫ y, f y ∂q)‖ := le_abs_self _
      _ ≤ C * p.real univ + C * q.real univ := (norm_sub_le _ _).trans (add_le_add hp hq)
      _ = C * σ.totalVariation.real univ := by rw [← mul_add, he]
      _ ≤ C := mul_le_of_le_one_right hC0 hσ.1
  refine le_antisymm (csSup_le hA ?_) (csSup_le hS fun _ hv => le_csSup hbounded (hsub hv))
  rintro v ⟨σ, hσ, rfl⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨τ, hτ, hclose⟩ := exists_smoothSpectralWitnessAtBudget_near ha hσ hf hC hε
  have hτle : smoothWitnessPairing τ f ≤ sSup S :=
    le_csSup (hbounded.mono hsub) ⟨τ, hτ, rfl⟩
  have hh := (abs_lt.mp hclose).1
  linarith

run_cmd do
  for declaration in #[``smoothWitnessPairing, ``spectralWitnessDilation, ``spectralWitnessDilation_totalVariation,
      ``spectralWitnessDilation_pairing, ``spectralWitnessDilation_transform, ``spectralWitnessDilation_gap,
      ``spectralWitnessDilation_moment, ``spectralWitnessDilation_mass, ``spectralWitnessDilation_firstMoment,
      ``spectralWitnessDilation_integrable_firstMoment, ``spectralWitnessDilation_pairing_tendsto,
      ``exists_strictSpectralWitness_near, ``radialWitnessProjection, ``radialWitnessPoint,
      ``radialWitnessAngle, ``radialWitnessLiftMeasure, ``radialWitnessLiftMeasure_projection,
      ``radialWitnessLift, ``radialWitnessLift_projection, ``radialWitnessLift_variation_projection,
      ``radialWitnessLift_totalVariation, ``radialWitnessLift_secondMoment, ``radialWitnessLift_pairing,
      ``radialWitnessFourierPhase, ``radialWitnessLift_fourier,
      ``planarWitnessConvolutionMeasure, ``planarWitnessConvolution, ``planarWitnessConvolution_variation_le,
      ``planarWitnessConvolution_mass_le, ``planarWitnessConvolution_secondMoment_le,
      ``planarWitnessFourier, ``planarWitnessFourier_radialWitnessLift,
      ``planarWitnessConvolution_fourier, ``planarWitnessConvolution_fourier_support,
      ``planarWitnessScaleKernel, ``planarWitnessScaleKernel_moments,
      ``planarWitnessConvolution_scaled_secondMoment_le, ``planarWitnessConvolution_scaled_pairing_tendsto,
      ``planarWitnessTaper, ``planarWitnessTaper_variation, ``planarWitnessTaper_variation_le,
      ``planarWitnessTaper_allMoments, ``planarWitnessTaper_integral,
      ``planarWitnessCosineTaper, ``planarWitnessCosineTaper_fourier, ``planarWitnessCosineTaper_fourier_gap,
      ``planarWitnessFrequencyBump, ``planarWitnessFrequencyBump_nonneg, ``planarWitnessFrequencyBump_contDiff,
      ``planarWitnessFrequencyBump_hasCompactSupport, ``planarWitnessFrequencyBump_integral,
      ``planarWitnessFrequencyMeasure, ``planarWitnessFrequencyMeasure_ae_unit,
      ``planarWitnessFrequencyBump_taper_allMoments,
      ``planarWitnessFrequencyBump_taper_fourier_contDiff, ``planarWitnessCosineTaper_pairing_tendsto,
      ``planarWitnessBandKernelDensity, ``planarWitnessBandKernelDensity_nonneg,
      ``planarWitnessBandKernelDensity_rotate, ``planarWitnessBandKernelDensity_integral,
      ``planarWitnessBandKernel, ``planarWitnessBandKernel_secondMoment, ``planarWitnessBandKernel_centered,
      ``planarWitnessBandKernel_fourier_zero,
      ``planarWitnessFourier_injective, ``planarWitnessScaleKernel_fourier,
      ``planarWitnessBandKernel_scaled_fourier_zero, ``planarWitnessFourier_schwartz_density, ``exists_planarWitnessFourier_schwartz_density,
      ``planarWitnessRadialDensity_projection_moments, ``smoothWitnessHalfLineVolume,
      ``radialWitnessProjection_map_volume, ``planarWitness_radialDensity_project,
      ``planarWitnessFrequencyBump_taper_fourier_radial, ``planarWitnessBandKernel_fourier_radial,
      ``planarWitnessBandKernel_fourier_contDiff, ``planarWitness_radialDensity_project_fourier,
      ``exists_planarSmoothWitness_near, ``exists_smoothSpectralWitness_near,
      ``IsSpectralWitnessAtBudget, ``IsSmoothSpectralWitnessAtBudget, ``spectralWitness_sSup_eq_smooth] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
