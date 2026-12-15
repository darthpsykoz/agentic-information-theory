import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoPhysicalInputProduct
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoIndependentShift
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.CodeInputEnergy

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators

def mimoCodeUserLaw {K M N n : ℕ} (code : ConstantMimoCode K M N n) (i : Fin K) :
    Measure (Fin n → Fin M → ℂ) :=
  codeInputLaw code i (Measure.uniformOfFinset (Finset.univ : Finset (Fin (code.messages i))))

instance mimoCodeUserLaw_probability {K M N n : ℕ} (code : ConstantMimoCode K M N n) (i : Fin K) :
    IsProbabilityMeasure (mimoCodeUserLaw code i) := by unfold mimoCodeUserLaw; infer_instance

theorem mimoInterferenceLaw_eq_codeInputs {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) :
    mimoInterferenceLaw code H j = (Measure.pi (mimoCodeUserLaw code)).map
      (fun x t => mimoCrossPackedMap H j (mimoPackCrossInputs j (fun i => x i t))) := by
  have h := congrArg Measure.snd (mimoMessage_interference_independent code H j)
  rw [Measure.snd, Measure.map_map measurable_snd (measurable_of_finite _), Measure.snd_prod] at h
  have hp : (mimoMessageProduct code).map (fun w i => code.encode i (w i)) =
      Measure.pi (mimoCodeUserLaw code) := by
    unfold mimoMessageProduct mimoCodeUserLaw codeInputLaw
    rw [Measure.pi_map_pi (fun i => (measurable_of_finite _).aemeasurable)]
  rw [← hp, Measure.map_map (by unfold mimoPackCrossInputs mimoCrossPackedMap mimoOutputReal; fun_prop)
    (measurable_of_finite _)]
  rw [← h]
  congr 1
  funext w t
  dsimp only [Function.comp_apply, Prod.snd]
  rw [mimoCrossPackedMap_apply]
  rfl

open Lean in
run_cmd do
  for decl in #[``mimoCodeUserLaw_probability, ``mimoInterferenceLaw_eq_codeInputs] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
