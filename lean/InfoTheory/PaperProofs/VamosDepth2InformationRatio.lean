import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.MultiPageCopy
import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.PortEntropy
import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.TwoPure
import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.TwoCoupled
import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.ThreeThree
import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.ThreeFour

/-! Rank-based Vámos port constraints and exact dual bounds for the four coupled copy LPs. -/

namespace InfoTheory.PaperProofs.VamosDepth2InformationRatio

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.VamosDepth2InformationRatio
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : ℕ := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.VamosDepth2InformationRatio
