import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.GaussianExponentialDual

/-! # Optical-intensity peak plateau

The Gaussian moment calculations and the derivative cancellation in the piecewise
Gaussian–exponential dual objective are in unit-noise coordinates.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"
