import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossNoiseUsers
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCrossLaw

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator

def mimoPackCrossInputs {K M : ℕ} (j : Fin K) (x : Fin K → Fin M → ℂ) :
    Fin (mimoCrossPackedCount K M j) → ℂ := fun q =>
  let p := (Fintype.equivFin ({i : Fin K // i ≠ j} × Fin M)).symm q
  x p.1 p.2

theorem mimoCrossPackedMap_apply {K M N : ℕ} (H : ConstantMimoChannel K M N)
    (j : Fin K) (x : Fin K → Fin M → ℂ) :
    mimoCrossPackedMap H j (mimoPackCrossInputs j x) =
      mimoOutputReal (∑ i : {i : Fin K // i ≠ j}, mimoChannelLinear H j i (x i)) := by
  simp [mimoCrossPackedMap, mimoPackCrossInputs]

theorem mimoCrossUserNoise_pack {K M : ℕ} (j : Fin K) (z : Fin K → TinNoiseIndex K M → ℝ) :
    (fun b => (mimoCrossUserNoiseQuadratures j z (b,false) : ℂ) +
      (mimoCrossUserNoiseQuadratures j z (b,true) : ℂ)*Complex.I) =
    mimoPackCrossInputs j (fun i b => (z i (i,b,false) : ℂ) + (z i (i,b,true) : ℂ)*Complex.I) := by
  funext b
  rfl

/-- The cross term in the Gaussian split is the realification of the
physical sum of the independently smoothed user inputs. -/
theorem mimoCrossPackedMap_noisy {K M N : ℕ} (H : ConstantMimoChannel K M N)
    (j : Fin K) (x : Fin K → Fin M → ℂ) (z : Fin K → TinNoiseIndex K M → ℝ) (δ : ℝ) :
    mimoCrossPackedMap H j (mimoPackCrossInputs j x) +
      δ • mimoCrossPackedMap H j (fun b => (mimoCrossUserNoiseQuadratures j z (b,false) : ℂ) +
        (mimoCrossUserNoiseQuadratures j z (b,true) : ℂ)*Complex.I) =
    mimoOutputReal (∑ i : {i : Fin K // i ≠ j}, mimoChannelLinear H j i
      (x i + δ • (fun b => (z i (i,b,false) : ℂ) + (z i (i,b,true) : ℂ)*Complex.I))) := by
  rw [mimoCrossUserNoise_pack, ← map_smul, ← map_add]
  convert mimoCrossPackedMap_apply H j (fun i => x i + δ • (fun b =>
    (z i (i,b,false) : ℂ) + (z i (i,b,true) : ℂ)*Complex.I)) using 1
  congr 1

open Lean in
run_cmd do
  for decl in #[``mimoCrossPackedMap_apply, ``mimoCrossUserNoise_pack, ``mimoCrossPackedMap_noisy] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
