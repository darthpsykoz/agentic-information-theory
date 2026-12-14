import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.ExactSizeCoupling
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.QuadricHull
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.SecantRestriction
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.Waterhouse

/-! The Schur square and quadratic hull for the rational normal curve and a chord. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let resultNamespace : Name := `InfoTheory.PaperProofs.NonGrsMdsSchurClassification
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : ℕ := 0
  for (name, info) in env.constants.toList do
    if resultNamespace.isPrefixOf name && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."
