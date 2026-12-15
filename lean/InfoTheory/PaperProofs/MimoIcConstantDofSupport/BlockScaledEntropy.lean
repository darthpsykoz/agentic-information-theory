import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalScaledEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockFlatten

/-! Change of coordinates and scaled entropy bounds for time blocks. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped ENNReal NNReal ProbabilityTheory

theorem canonicalDensityEntropy_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (η μ : Measure X) [SigmaFinite η] [IsFiniteMeasure μ] (e : X ≃ᵐ Y) :
    canonicalDensityEntropy (η.map e) (μ.map e) = canonicalDensityEntropy η μ := by
  let f := fun y => ((μ.map e).rnDeriv (η.map e) y).toReal *
    Real.log (((μ.map e).rnDeriv (η.map e) y).toReal)
  have hrn := e.measurableEmbedding.rnDeriv_map μ η
  unfold canonicalDensityEntropy
  congr 1
  calc
    _ = ∫ x, f (e x) ∂η := by
      symm
      exact (MeasurePreserving.mk e.measurable rfl).integral_comp e.measurableEmbedding f
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hrn] with x hx
      simp only [f,hx]

open Lean in
run_cmd do
  for decl in #[``canonicalDensityEntropy_map_equiv] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
