import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossInterferenceSplit

set_option maxHeartbeats 1600000
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators

theorem mimoSmoothedCrossLaw_project {K M N L n : ℕ} (u w : ℕ → ℕ)
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (w t.val) → Fin N → ℂ)
    (j : Fin K) (δ : ℝ) :
    (mimoSmoothedCrossLaw code H j δ).map
      (fun y => ((), fun t q => realFrame (Φ j t) (mimoOutputComplex (y q)))) =
      physicalCrossOutputLaw u w (fun j i => mimoChannelLinear H j i) Φ j (δ^2) (mimoCodeUserLaw code) := by
  unfold mimoSmoothedCrossLaw physicalCrossOutputLaw
  rw [Measure.map_map (by unfold realFrame mimoOutputComplex; fun_prop)
    (by unfold mimoPackCrossInputs; fun_prop)]
  congr 1
  funext x
  dsimp only [Function.comp_apply]
  congr 1
  funext t q
  rw [mimoCrossPackedMap_apply, mimoOutputComplex_real]

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``mimoSmoothedCrossLaw_project).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "mimoSmoothedCrossLaw_project depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
