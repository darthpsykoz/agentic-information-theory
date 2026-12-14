import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Cascade
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.SmallBall
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.FixedThreshold
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Screening

/-! Paper proofs for the sparse-regression adaptive screening threshold. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"
