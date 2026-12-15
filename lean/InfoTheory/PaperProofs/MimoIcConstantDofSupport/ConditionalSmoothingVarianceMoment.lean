import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothingVariance

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
variable {Γ : Type*} [MeasurableSpace Γ] {n : ℕ}

/-- Each standard Gaussian vector coordinate has an integrable square. -/
theorem varianceGaussian_coordinate_sq_integrable (v : ℝ≥0) (i : Fin n) :
    Integrable (fun z : Fin n → ℝ => (z i)^2) (vectorGaussian (0 : Fin n → ℝ) v) := by
  have h : Integrable (fun z : ℝ => z^2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  apply (integrable_map_measure (g := fun z : ℝ => z^2) (by fun_prop)
    (measurable_pi_apply i).aemeasurable).mp
  unfold vectorGaussian
  rw [Measure.pi_map_eval]
  simpa using h

/-- Finite input coordinate second moments imply finite smoothed-output
coordinate second moments, for arbitrary conditioning spaces and inputs. -/
theorem varianceJoint_coordinate_sq_integrable (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (i : Fin n) (hR : Integrable (fun p => (p.2 i)^2) R) :
    Integrable (fun p => (p.2 i)^2) (varianceSmoothedJoint R v) := by
  let G := vectorGaussian (0 : Fin n → ℝ) v
  let f : ((Γ × (Fin n → ℝ)) × (Fin n → ℝ)) → Γ × (Fin n → ℝ) :=
    fun z => (z.1.1,z.1.2+z.2)
  have hf : Measurable f := by unfold f; fun_prop
  apply (integrable_map_measure (g := fun p : Γ × (Fin n → ℝ) => (p.2 i)^2)
    (by fun_prop) hf.aemeasurable).mpr
  change Integrable (fun z : ((Γ × (Fin n → ℝ)) × (Fin n → ℝ)) =>
    (z.1.2 i + z.2 i)^2) (R.prod G)
  have ha := (hR.comp_fst G).const_mul 2
  have hb := ((varianceGaussian_coordinate_sq_integrable v i).comp_snd R).const_mul 2
  have hc := ha.add hb
  apply hc.mono' (by fun_prop)
  filter_upwards [] with z
  change |(z.1.2 i + z.2 i)^2| ≤ 2*(z.1.2 i)^2 + 2*(z.2 i)^2
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (z.1.2 i - z.2 i)]

/-- Every conditional smoothed law has finite coordinate second moments for
almost every conditioning value. -/
theorem varianceConditional_coordinate_sq_ae (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (hR : ∀ i, Integrable (fun p => (p.2 i)^2) R) :
    ∀ᵐ γ ∂R.fst, ∀ i, Integrable (fun y : Fin n → ℝ => (y i)^2) (varianceSmoothedConditional R v γ) := by
  have hfst : (varianceSmoothedJoint R v).fst = R.fst := by
    rw [varianceSmoothedJoint_eq_compProd, Measure.fst_compProd]
  have hm (i : Fin n) : ∀ᵐ γ ∂R.fst,
      Integrable (fun y : Fin n → ℝ => (y i)^2) ((varianceSmoothedJoint R v).condKernel γ) := by
    have h := (varianceJoint_coordinate_sq_integrable R v i (hR i)).condKernel_ae
    rwa [hfst] at h
  filter_upwards [ae_all_iff.mpr hm, varianceSmoothedJoint_condKernel R v] with γ hγ heq i
  rw [← heq]
  exact hγ i

/-- The real-valued Gaussian-mixture density. -/
def varianceConditionalRealDensity (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (γ : Γ) (y : Fin n → ℝ) : ℝ := (varianceSmoothedDensity R v γ y).toReal

/-- The conditional density is integrable and satisfies AJN's finite
`∫ g log(1+g)` condition for every conditioning value. -/
theorem varianceConditional_ajn_integrable (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (hv : v ≠ 0) (γ : Γ) :
    Integrable (varianceConditionalRealDensity R v γ) volume ∧
      Integrable (fun y => varianceConditionalRealDensity R v γ y *
        Real.log (1 + varianceConditionalRealDensity R v γ y)) volume := by
  let f := varianceSmoothedDensity R v γ
  let g := varianceConditionalRealDensity R v γ
  let b : ℝ≥0∞ := ENNReal.ofReal (((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹)^n)
  have hf : Measurable f := varianceSmoothedDensity_measurable R v γ
  have hbound (y) : f y ≤ b := varianceSmoothedDensity_le R v γ y
  have hfin : ∫⁻ y, f y ∂volume = 1 := by
    have h := congrArg (fun μ : Measure (Fin n → ℝ) => μ Set.univ)
      (varianceSmoothedConditional_eq_withDensity R v hv γ)
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h.symm
  have hi : Integrable g volume := by
    unfold g varianceConditionalRealDensity
    exact integrable_toReal_of_lintegral_ne_top hf.aemeasurable (by rw [hfin]; exact ENNReal.one_ne_top)
  have hgle (y) : g y ≤ b.toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound y)
  have hg0 (y) : 0 ≤ g y := ENNReal.toReal_nonneg
  have hlog0 (y) : 0 ≤ Real.log (1+g y) := Real.log_nonneg (by linarith [hg0 y])
  have hlogle (y) : Real.log (1+g y) ≤ Real.log (1+b.toReal) :=
    Real.log_le_log (by linarith [hg0 y]) (by linarith [hgle y])
  refine ⟨hi, ?_⟩
  apply (hi.mul_const (Real.log (1+b.toReal))).mono'
  · have hg : Measurable g := hf.ennreal_toReal
    exact (hg.mul ((measurable_const.add hg).log)).aestronglyMeasurable
  · filter_upwards [] with y
    change |g y * Real.log (1+g y)| ≤ g y * Real.log (1+b.toReal)
    rw [abs_of_nonneg (mul_nonneg (hg0 y) (hlog0 y))]
    exact mul_le_mul_of_nonneg_left (hlogle y) (hg0 y)

open Lean in
run_cmd do
  for decl in #[``varianceGaussian_coordinate_sq_integrable, ``varianceJoint_coordinate_sq_integrable,
      ``varianceConditional_coordinate_sq_ae, ``varianceConditional_ajn_integrable] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
