import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.CubeCounting
import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.RepresentativeObstruction

/-! Formal results for the sample compression and side information manuscript. -/

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ns : Name := `InfoTheory.PaperProofs.SampleCompressionSideBits
  let env ← getEnv
  let mut count := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      count := count + 1
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on nonstandard axiom {dep}"
  unless count > 0 do
    throwError "The sample compression axiom guard found no public theorems"
