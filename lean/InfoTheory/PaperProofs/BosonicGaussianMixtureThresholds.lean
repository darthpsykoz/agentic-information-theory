import InfoTheory.PaperProofs.BosonicGaussianMixtureThresholdsSupport.ChannelComparison
import InfoTheory.PaperProofs.BosonicGaussianMixtureThresholdsSupport.LoewnerMargin
import InfoTheory.PaperProofs.BosonicGaussianMixtureThresholdsSupport.Midpoint
import InfoTheory.PaperProofs.BosonicGaussianMixtureThresholdsSupport.Thresholds

/-! Exact results and a corrected midpoint example for bosonic Gaussian mixtures. -/

namespace InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds

/-- The counterexample's noise x = 1/3 at gain G = 2 lies strictly
inside the critical band. -/
theorem sameSpectrumExample_in_critical_band :
    amplifierThreshold 1 < (1 / 3 : ℝ) ∧ (1 / 3 : ℝ) < 1 / 2 := by
  have h : Real.sqrt 33 < 6 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  constructor
  · unfold amplifierThreshold
    norm_num
    linarith
  · norm_num

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds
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

end InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds
