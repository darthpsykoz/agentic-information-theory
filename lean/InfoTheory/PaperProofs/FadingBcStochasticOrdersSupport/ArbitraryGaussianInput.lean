import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.CoherentInformation
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The unit-noise real two-dimensional model for arbitrary complex inputs. -/

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private instance : IsProbabilityMeasure circularNoise := by
  unfold circularNoise
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- The actual signal and circular noisy observation at a nonnegative squared gain. -/
noncomputable def complexGainJoint (ν : Measure ℂ) (s : ℝ) : Measure (ℂ × ℂ) :=
  (ν.prod circularNoise).map (fun p => (p.1, (Real.sqrt s : ℂ) * p.1 + p.2))

/-- The mutual information in nats of the actual complex Gaussian observation. -/
noncomputable def complexGainInformation (ν : Measure ℂ) (s : ℝ) : ℝ≥0∞ :=
  jointInformation (complexGainJoint ν s)

/-- The actual mutual information vanishes at zero gain. -/
theorem complexGainInformation_zero (ν : Measure ℂ) [IsProbabilityMeasure ν] :
    complexGainInformation ν 0 = 0 := by
  have hJ : complexGainJoint ν 0 = ν.prod circularNoise := by
    unfold complexGainJoint
    convert Measure.map_id (μ := ν.prod circularNoise) using 2
    funext p
    simp
  rw [complexGainInformation, hJ, jointInformation, Measure.fst_prod, Measure.snd_prod, klDiv_self]

private theorem jointInformation_map_equivs {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (J : Measure (A × B)) [IsFiniteMeasure J] (f : A ≃ᵐ C) (g : B ≃ᵐ D) :
    jointInformation (J.map (f.prodCongr g)) = jointInformation J := by
  have hfst : (J.map (f.prodCongr g)).fst = J.fst.map f := by
    unfold Measure.fst
    rw [Measure.map_map measurable_fst (f.prodCongr g).measurable,
      Measure.map_map f.measurable measurable_fst]
    rfl
  have hsnd : (J.map (f.prodCongr g)).snd = J.snd.map g := by
    unfold Measure.snd
    rw [Measure.map_map measurable_snd (f.prodCongr g).measurable,
      Measure.map_map g.measurable measurable_snd]
    rfl
  have hp := Measure.map_prod_map J.fst J.snd f.measurable g.measurable
  rw [jointInformation, jointInformation, hfst, hsnd, hp]
  exact flash_klDiv_map_equiv _ _ (f.prodCongr g)

/-- The squared Euclidean norm in real coordinates, as opposed to the
product type's sup norm. -/
def realVectorPower (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

/-- The real two-dimensional unit-noise channel used in the vector I–MMSE theorem. -/
noncomputable def realVectorGainJoint (ν : Measure (ℝ × ℝ)) (t : ℝ) :
    Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (ν.prod ((gaussianReal 0 1).prod (gaussianReal 0 1))).map
    (fun p => (p.1, (Real.sqrt t * p.1.1 + p.2.1, Real.sqrt t * p.1.2 + p.2.2)))

/-- The real and imaginary parts after multiplying the observation by square root two. -/
noncomputable def scaledRealParts : ℂ ≃ᵐ ℝ × ℝ :=
  Complex.measurableEquivRealProd.trans
    ((MeasurableEquiv.mulLeft₀ (Real.sqrt 2) (Real.sqrt_pos.2 (by norm_num)).ne').prodCongr
      (MeasurableEquiv.mulLeft₀ (Real.sqrt 2) (Real.sqrt_pos.2 (by norm_num)).ne'))

private theorem scaledRealParts_apply (z : ℂ) :
    scaledRealParts z = (Real.sqrt 2 * z.re, Real.sqrt 2 * z.im) := rfl

private theorem circularNoise_scaledRealParts :
    circularNoise.map scaledRealParts = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let E := Complex.measurableEquivRealProd
  let c : ℝ := Real.sqrt 2
  let f : ℝ × ℝ → ℝ × ℝ := Prod.map (c * ·) (c * ·)
  have hf : Measurable f := by dsimp [f]; fun_prop
  change circularNoise.map (f ∘ E) = _
  rw [← Measure.map_map hf E.measurable, show circularNoise.map E = _ from circularNoise_map_parts,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  have hscale : halfNormal.map (c * ·) = gaussianReal 0 1 := by
    rw [halfNormal, gaussianReal_map_const_mul, mul_zero]
    congr 1
    exact NNReal.eq (by dsimp [c]; rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num)
  rw [hscale]

/-- Output scaling by square root two makes both noise coordinates standard
normal. The unit-noise real squared gain is exactly twice the complex one. -/
theorem complexGainJoint_map_realVector (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 ≤ s) :
    (complexGainJoint ν s).map
        (Complex.measurableEquivRealProd.prodCongr scaledRealParts) =
      realVectorGainJoint (ν.map Complex.measurableEquivRealProd) (2*s) := by
  let E := Complex.measurableEquivRealProd
  let F := E.prodCongr scaledRealParts
  have hp := Measure.map_prod_map ν circularNoise E.measurable scaledRealParts.measurable
  rw [circularNoise_scaledRealParts] at hp
  change (complexGainJoint ν s).map F = _
  unfold complexGainJoint realVectorGainJoint
  rw [Measure.map_map F.measurable (by fun_prop), hp,
    Measure.map_map (by fun_prop) (E.measurable.prodMap scaledRealParts.measurable)]
  congr 1
  funext p
  change (E p.1, scaledRealParts ((Real.sqrt s : ℂ) * p.1 + p.2)) =
    (E p.1, Real.sqrt (2*s) * p.1.re + Real.sqrt 2 * p.2.re,
      Real.sqrt (2*s) * p.1.im + Real.sqrt 2 * p.2.im)
  rw [scaledRealParts_apply, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2) s]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  constructor <;> ring

/-- Exact information equivalence with the physically rescaled real-vector channel. -/
theorem complexGainInformation_eq_realVector (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 ≤ s) :
    complexGainInformation ν s =
      jointInformation (realVectorGainJoint (ν.map Complex.measurableEquivRealProd) (2*s)) := by
  have hJ : IsFiniteMeasure (complexGainJoint ν s) := by
    unfold complexGainJoint
    infer_instance
  rw [← complexGainJoint_map_realVector ν hs,
    jointInformation_map_equivs (complexGainJoint ν s) _ _]
  rfl

/-- The real coordinate representation preserves the physical input power. -/
theorem realVectorPower_map_parts (ν : Measure ℂ) :
    (∫ x, realVectorPower x ∂ν.map Complex.measurableEquivRealProd) = ∫ z, ‖z‖ ^ 2 ∂ν := by
  rw [integral_map Complex.measurableEquivRealProd.measurable.aemeasurable (by
    exact (show Measurable realVectorPower by unfold realVectorPower; fun_prop).aestronglyMeasurable)]
  apply integral_congr_ae
  exact .of_forall fun z => by
    change z.re^2 + z.im^2 = ‖z‖^2
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring

theorem integrable_realVectorPower_map_parts (ν : Measure ℂ)
    (hν : Integrable (fun z => ‖z‖ ^ 2) ν) :
    Integrable realVectorPower (ν.map Complex.measurableEquivRealProd) := by
  apply (integrable_map_measure
    (show Measurable realVectorPower from by unfold realVectorPower; fun_prop).aestronglyMeasurable
    Complex.measurableEquivRealProd.measurable.aemeasurable).2
  convert hν using 1
  funext z
  change z.re^2 + z.im^2 = ‖z‖^2
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem fixedGain_diag_joint (ν : Measure ℂ) [IsProbabilityMeasure ν] (s : ℝ) :
    fixedGainJointKernel (ν.map (fun x => (x,x))) (Real.sqrt s : ℂ) =
      complexGainJoint ν s := by
  have hd : Measurable (fun x : ℂ => (x,x)) := by fun_prop
  have hp := Measure.map_prod_map ν circularNoise hd (measurable_id : Measurable (id : ℂ → ℂ))
  rw [Measure.map_id] at hp
  rw [fixedGainJointKernel_apply, hp, Measure.map_map (by fun_prop) (hd.prodMap measurable_id)]
  rfl

/-- Coherent information for an arbitrary input is the mean of the physical
squared-gain information profile. -/
theorem fadingInputInformation_eq_lintegral (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : Measurable (complexGainInformation ν)) :
    fadingAuxiliaryInformation μ (ν.map (fun x => (x,x))) =
      ∫⁻ s, complexGainInformation ν s ∂μ.map (fun h => ‖h‖ ^ 2) := by
  let : IsProbabilityMeasure (ν.map (fun x => (x,x))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [fadingAuxiliaryInformation_eq_lintegral, lintegral_map hm (by fun_prop)]
  apply lintegral_congr
  intro h
  rw [fixedGainJointInformation_eq_modulus, complexGainInformation, ← fixedGain_diag_joint ν,
    Real.sqrt_sq (norm_nonneg h)]

end InfoTheory.PaperProofs.FadingBcStochasticOrders
