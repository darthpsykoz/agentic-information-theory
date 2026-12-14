import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Shells
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Parity
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.SliceMoment
import Lean

/-! The lattice quantizer slice and spherical-cap estimates. -/

namespace InfoTheory.PaperProofs.LatticeQuantizerSliceCap

run_cmd do
  for result in #[``radialQuadratic_integral, ``shellBase_deriv, ``shellBase_strictMonoOn,
      ``shellBase_strictAntiOn, ``capShellDeficit_cutoff, ``capShellDeficit_exact, ``capShellDeficit_anti,
      ``capShell_strictMonoOn, ``capShell_strictAntiOn, ``capShell_two_roots,
      ``parity_two_candidate, ``parity_zero_infDist, ``parity_two_candidate_expected,
      ``slice_secondMoment_of_two_crossings] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.LatticeQuantizerSliceCap
