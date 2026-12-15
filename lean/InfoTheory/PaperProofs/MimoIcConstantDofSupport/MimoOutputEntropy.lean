import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoSmoothedEntropyUpper
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoOutputCleanLaw

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

/-- Differential entropy of the actual operational receiver's real
quadratures, under the independent uniform message and Gaussian noise law. -/
def mimoReceiverOutputEntropy {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) : ℝ :=
  canonicalDensityEntropy (Measure.pi (fun _ : Fin n =>
    (volume : Measure (Fin (mimoQuadratureCount N) → ℝ))))
    ((mimoMessageObservation code H j).snd.map (fun y t => mimoOutputReal (y t)))

/-- Uniform receiver-output entropy bound; the additive constant depends
on the channel and receiver, but not on the code, power, or block length. -/
theorem mimoReceiverOutputEntropy_le {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) {P : ℝ} (hP : 1 ≤ P)
    (hcode : code.RespectsPower P) :
    mimoReceiverOutputEntropy code H j ≤
      (n : ℝ) * ((N : ℝ) * Real.log P + (N : ℝ) * Real.log (2*Real.pi) +
        mimoReceiverGain H j + (mimoQuadratureCount N : ℝ)/2) := by
  unfold mimoReceiverOutputEntropy
  rw [mimoReceiver_real_law_eq_smoothed]
  exact mimoSmoothedReceiver_entropy_upper code H j hP hcode

open Lean in
run_cmd do
  for decl in #[``mimoReceiverOutputEntropy_le] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
