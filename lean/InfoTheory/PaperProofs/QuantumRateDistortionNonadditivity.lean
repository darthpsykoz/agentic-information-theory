import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.AmplitudeDamping
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.BiasThreshold
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.AmplitudeCurvature
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.TwoCopyWitness

/-! Verified components of quantum rate–distortion nonadditivity. -/

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

run_cmd do
  for result in #[``amplitudeDamping_fidelity, ``amplitudeDamping_output,
      ``amplitudeDamping_at_distortion, ``biasFunction_strictMono, ``exists_biasThreshold,
      ``log_scaled_bounds, ``log_two_certificate, ``dampingCurve_hasDerivAt,
      ``dampingSlope_hasDerivAt, ``dampingCurvatureNumerator_strictMono,
      ``dampingCurvatureNumerator_zero, ``twoCopy_amplitudeDamping_witness,
      ``twoCopy_amplitudeDamping_rate_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
