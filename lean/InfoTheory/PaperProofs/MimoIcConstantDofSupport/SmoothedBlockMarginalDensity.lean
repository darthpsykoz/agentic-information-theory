import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedMarginalDensity
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockPowerEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedBlockKL

/-! Bounded marginal densities for smoothed real-vector blocks. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 800000

theorem smoothedBlock_marginal_real_density {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}
    (R : Measure (Γ × (Fin n → Fin r → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (hv : v ≠ 0) :
    ∃ g : (Fin n → Fin r → ℝ) → ℝ,
      Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x, g x ≤ ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹)^(n*r)) ∧
      (smoothedBlockJoint R v).snd =
        (Measure.pi (fun _ : Fin n => (volume : Measure (Fin r → ℝ)))).withDensity
          (fun x => ENNReal.ofReal (g x)) := by
  let e := blockUnflatten n r
  let Rflat := R.map (Prod.map id e.symm)
  have hmap : Measurable (Prod.map id e.symm : Γ × (Fin n → Fin r → ℝ) → Γ × (Fin (n*r) → ℝ)) :=
    measurable_id.prodMap e.symm.measurable
  haveI : IsProbabilityMeasure Rflat := (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).mpr inferInstance
  obtain ⟨g,hg,hg0,hgb,hgμ⟩ := varianceSmoothedMarginal_real_density Rflat v hv
  let μ := (varianceSmoothedJoint Rflat v).snd
  have hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (g x)) := hgμ
  have hsnd : (smoothedBlockJoint R v).snd = μ.map e := by
    rw [smoothedBlockJoint_unflatten, Measure.snd,
      Measure.map_map measurable_snd (measurable_id.prodMap e.measurable),
      show μ = (varianceSmoothedJoint Rflat v).snd from rfl, Measure.snd,
      Measure.map_map e.measurable measurable_snd]
    rfl
  refine ⟨g ∘ e.symm,hg.comp e.symm.measurable,fun x => hg0 _,fun x => hgb _,?_⟩
  rw [hsnd, map_density_equiv volume μ g hg hμ e, blockUnflatten_volume]
  rfl

open Lean in
run_cmd do
  for decl in #[``smoothedBlock_marginal_real_density] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
