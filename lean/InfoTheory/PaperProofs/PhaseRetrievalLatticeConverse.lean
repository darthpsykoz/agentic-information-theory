import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.BetaTail
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealConverse
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.LatticeGram
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.DyadicAmplitude

/-! # Phase retrieval lattice converse

The scalar Beta projection bound and finite-dimensional sign and phase estimates.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"
