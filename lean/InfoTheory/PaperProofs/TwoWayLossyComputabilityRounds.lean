import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.Duality
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.LikelihoodSplit
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.ZeroRepair

/-! Paper proofs for two-way lossy computability and round complexity. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"
