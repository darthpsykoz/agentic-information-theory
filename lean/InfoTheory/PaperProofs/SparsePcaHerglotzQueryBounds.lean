import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.PolynomialOrbit
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.ScanLimit

/-! Formal proofs for Gaussian sparse-PCA scans and the Herglotz orbit bound. -/

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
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

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
