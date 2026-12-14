import InfoTheory.PaperProofs.MismatchMultiletterLMSupport.Drift

/-! Kernel-checked steps in the mismatch-capacity converse and its drift certificates. -/

namespace InfoTheory.PaperProofs.MismatchMultiletterLM

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ownNamespace : Name := `InfoTheory.PaperProofs.MismatchMultiletterLM
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if ownNamespace.isPrefixOf (Lean.privateToUserName name) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no declarations."
  logInfo m!"Axiom guard passed for {checked} declarations."

end InfoTheory.PaperProofs.MismatchMultiletterLM
