import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothingDensity
import Mathlib.Probability.Kernel.Disintegration.Integral

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {Γ : Type*} [MeasurableSpace Γ] {n : ℕ}

/-- Each standard Gaussian vector coordinate has an integrable square. -/
theorem vectorGaussian_coordinate_sq_integrable (i : Fin n) :
    Integrable (fun z : Fin n → ℝ => (z i)^2) (vectorGaussian (0 : Fin n → ℝ) 1) := by
  have h : Integrable (fun z : ℝ => z^2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  apply (integrable_map_measure (g := fun z : ℝ => z^2) (by fun_prop)
    (measurable_pi_apply i).aemeasurable).mp
  unfold vectorGaussian
  rw [Measure.pi_map_eval]
  simpa using h

/-- Finite input coordinate second moments imply finite smoothed-output
coordinate second moments, for arbitrary conditioning spaces and inputs. -/
theorem smoothedJoint_coordinate_sq_integrable (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (i : Fin n) (hR : Integrable (fun p => (p.2 i)^2) R) :
    Integrable (fun p => (p.2 i)^2) (smoothedJoint R) := by
  let G := vectorGaussian (0 : Fin n → ℝ) 1
  let f : ((Γ × (Fin n → ℝ)) × (Fin n → ℝ)) → Γ × (Fin n → ℝ) :=
    fun z => (z.1.1,z.1.2+z.2)
  have hf : Measurable f := by unfold f; fun_prop
  apply (integrable_map_measure (g := fun p : Γ × (Fin n → ℝ) => (p.2 i)^2)
    (by fun_prop) hf.aemeasurable).mpr
  change Integrable (fun z : ((Γ × (Fin n → ℝ)) × (Fin n → ℝ)) =>
    (z.1.2 i + z.2 i)^2) (R.prod G)
  have ha := (hR.comp_fst G).const_mul 2
  have hb := ((vectorGaussian_coordinate_sq_integrable i).comp_snd R).const_mul 2
  have hc := ha.add hb
  apply hc.mono' (by fun_prop)
  filter_upwards [] with z
  change |(z.1.2 i + z.2 i)^2| ≤ 2*(z.1.2 i)^2 + 2*(z.2 i)^2
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (z.1.2 i - z.2 i)]

/-- Every conditional smoothed law has finite coordinate second moments for
almost every conditioning value. -/
theorem smoothedConditional_coordinate_sq_ae (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (hR : ∀ i, Integrable (fun p => (p.2 i)^2) R) :
    ∀ᵐ γ ∂R.fst, ∀ i, Integrable (fun y : Fin n → ℝ => (y i)^2) (smoothedConditional R γ) := by
  have hfst : (smoothedJoint R).fst = R.fst := by
    rw [smoothedJoint_eq_compProd, Measure.fst_compProd]
  have hm (i : Fin n) : ∀ᵐ γ ∂R.fst,
      Integrable (fun y : Fin n → ℝ => (y i)^2) ((smoothedJoint R).condKernel γ) := by
    have h := (smoothedJoint_coordinate_sq_integrable R i (hR i)).condKernel_ae
    rwa [hfst] at h
  filter_upwards [ae_all_iff.mpr hm, smoothedJoint_condKernel R] with γ hγ heq i
  rw [← heq]
  exact hγ i

open Lean in
run_cmd do
  for decl in #[``vectorGaussian_coordinate_sq_integrable, ``smoothedJoint_coordinate_sq_integrable,
      ``smoothedConditional_coordinate_sq_ae] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
