import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoDirectOperational
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentShiftBlock

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators

def mimoNoisyInterferenceLaw {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) : Measure (Fin n → Fin (mimoQuadratureCount N) → ℝ) :=
  ((mimoInterferenceLaw code H j).prod (Measure.pi fun _ : Fin n =>
    Measure.pi fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 (1/2))).map (fun z => z.1+z.2)

def mimoMessageDirectShift {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (w : Fin (code.messages j)) :
    Fin n → Fin (mimoQuadratureCount N) → ℝ := fun t => mimoDirectRealMap H j (code.encode j w t)

theorem mimoMessage_interference_independent {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K) :
    (mimoMessageProduct code).map (fun w => (w j, mimoInterferenceMap code H j (fun i => w i))) =
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin (code.messages j)))).prod
        (mimoInterferenceLaw code H j) := by
  have h := congrArg (fun μ => μ.map (Prod.map Prod.fst id))
    (mimoMessage_signal_interference_independent code H j)
  rw [Measure.map_map (by fun_prop) (measurable_of_finite _)] at h
  have hp := Measure.map_prod_map (mimoUserInputJoint code j) (mimoInterferenceLaw code H j)
    measurable_fst measurable_id
  rw [Measure.map_id] at hp
  have hu : (mimoUserInputJoint code j).map Prod.fst =
      Measure.uniformOfFinset (Finset.univ : Finset (Fin (code.messages j))) := by
    unfold mimoUserInputJoint
    rw [Measure.map_map measurable_fst (measurable_of_finite _)]
    exact Measure.map_id
  rw [hu] at hp
  exact h.trans hp.symm

/-- The message/output law is an independent interference-plus-noise block,
translated by the designated user's codeword. -/
theorem mimoMessageObservation_real_eq_independentShift {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K) :
    (mimoMessageObservation code H j).map (Prod.map id (fun y t => mimoOutputReal (y t))) =
      blockIndependentShift (Measure.uniformOfFinset (Finset.univ : Finset (Fin (code.messages j))))
        (mimoNoisyInterferenceLaw code H j) (mimoMessageDirectShift code H j) := by
  let U := Measure.uniformOfFinset (Finset.univ : Finset (Fin (code.messages j)))
  let I := mimoInterferenceLaw code H j
  let Q : Measure (Fin n → Fin (mimoQuadratureCount N) → ℝ) := Measure.pi fun _ : Fin n =>
    Measure.pi fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 (1/2)
  let c : (∀ i, Fin (code.messages i)) → _ := fun w => (w j, mimoInterferenceMap code H j (fun i => w i))
  let b : (Fin n → TinNoiseIndex K N → ℝ) → _ := fun z t => mimoReceiverQuadratures j (z t)
  have hc : Measurable c := measurable_of_finite _
  have hb : Measurable b := by unfold b mimoReceiverQuadratures; fun_prop
  have hp := Measure.map_prod_map (mimoMessageProduct code)
    (Measure.pi fun _ : Fin n => tinNoiseLaw K N) hc hb
  rw [mimoMessage_interference_independent, mimoReceiverQuadratures_block_law j] at hp
  have hprod : U.prod ((I.prod Q).map (fun z => z.1+z.2)) =
      ((U.prod I).prod Q).map (fun z => (z.1.1,z.1.2+z.2)) := by
    have h := Measure.map_prod_map U (I.prod Q) measurable_id (show Measurable (fun z : _ × _ => z.1+z.2) by fun_prop)
    rw [Measure.map_id] at h
    rw [h, ← Measure.prodAssoc_prod, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  unfold blockIndependentShift mimoNoisyInterferenceLaw
  change _ = (U.prod ((I.prod Q).map (fun z => z.1+z.2))).map _
  rw [hprod, Measure.map_map (by unfold mimoMessageDirectShift; fun_prop) (by fun_prop), hp,
    Measure.map_map (by fun_prop) (hc.prodMap hb), mimoMessageObservation_eq_product_noise,
    Measure.map_map (by unfold mimoOutputReal; fun_prop) (by unfold complexReceiveBlock coherentMean; fun_prop)]
  congr 1
  funext z
  dsimp [Function.comp_def, Prod.map, c, b, mimoMessageDirectShift]
  congr 1
  funext t
  rw [mimoReceiver_real_mean_noise, mimoCleanReceiver_split]
  simp only [Pi.add_apply, mimoMessageDirectShift]
  abel

open Lean in
run_cmd do
  for decl in #[``mimoMessage_interference_independent, ``mimoMessageObservation_real_eq_independentShift] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
