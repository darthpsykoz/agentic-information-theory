import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Damping
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Bell
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Boundary
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.PetzForms
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Odds
import Lean

/-! Checks for the product boundaries of quantum strong data processing. -/

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

run_cmd do
  for result in #[``dampAdjoint_apply, ``dampAdjoint_squared_of_zero_entry,
      ``dampAdjoint_centered_variance_gap, ``bellPair_entries, ``bellPair_partialTrace,
      ``localHalfDepolarization_bellPair, ``depolarizedBellPair_partialTrace,
      ``bellEntropyGap_strict,
      ``bell_input_entropy_gap, ``bell_output_entropy_gap, ``sldCoherenceRatio_limit,
      ``sldBoundaryRatio_strict, ``sldBoundaryRatio_tendsto_one, ``sldCoherenceRatio_numeric,
      ``wy_twoCopy_boundary_strict, ``petzForms_hermitian_split, ``binaryCurvature_deriv,
      ``scalarRepetition_binaryCurvature] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
