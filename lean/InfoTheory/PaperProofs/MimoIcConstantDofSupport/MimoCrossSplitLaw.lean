import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoUserNoiseTranspose

set_option maxHeartbeats 1600000

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator

def mimoSmoothedCrossLaw {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ) :
    Measure (Fin n → Fin (mimoQuadratureCount N) → ℝ) :=
  (Measure.pi (fun i => physicalNoisyInputLaw i (δ^2) (mimoCodeUserLaw code i))).map
    (fun x t => mimoCrossPackedMap H j (mimoPackCrossInputs j (fun i => x i t)))

theorem mimoSmoothedCrossLaw_eq_draw {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (δ : ℝ) (hδ : 0 ≤ δ) :
    mimoSmoothedCrossLaw code H j δ =
      ((Measure.pi (mimoCodeUserLaw code)).prod
        (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin K => tinNoiseLaw K M)).map
      (fun z t => mimoCrossPackedMap H j (mimoPackCrossInputs j (fun i => z.1 i t)) +
        δ • mimoCrossPackedMap H j (fun b => (mimoCrossUserNoiseQuadratures j (z.2 t) (b,false) : ℂ) +
          (mimoCrossUserNoiseQuadratures j (z.2 t) (b,true) : ℂ)*Complex.I)) := by
  let X := Measure.pi (mimoCodeUserLaw code)
  let W := Measure.pi (fun _ : Fin K => Measure.pi fun _ : Fin n => tinNoiseLaw K M)
  let tr : (Fin K → Fin n → TinNoiseIndex K M → ℝ) → (Fin n → Fin K → TinNoiseIndex K M → ℝ) :=
    fun z t i => z i t
  have ht : Measurable tr := by unfold tr; fun_prop
  have hp := Measure.map_prod_map X W measurable_id ht
  rw [Measure.map_id, mimoUserNoise_transpose] at hp
  unfold mimoSmoothedCrossLaw
  rw [physicalNoisyInputLaw_pi δ hδ, Measure.map_map (by unfold mimoPackCrossInputs; fun_prop) (by fun_prop),
    hp, Measure.map_map (by unfold mimoPackCrossInputs mimoCrossUserNoiseQuadratures; fun_prop) (measurable_id.prodMap ht)]
  congr 1
  funext z t
  dsimp [Function.comp_def, Prod.map, tr]
  rw [mimoCrossPackedMap_apply]
  exact (mimoCrossPackedMap_noisy H j (fun i => z.1 i t) (fun i => z.2 i t) δ).symm

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``mimoSmoothedCrossLaw_eq_draw).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "mimoSmoothedCrossLaw_eq_draw depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
