import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoOutputCleanLaw
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoDirectInterferenceDPI

set_option maxHeartbeats 1600000
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator

theorem mimoCleanReceiver_split {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K)
    (w : ∀ i, Fin (code.messages i)) (t : Fin n) :
    mimoCleanReceiver code H j w t = mimoDirectRealMap H j (code.encode j (w j) t) +
      mimoInterferenceMap code H j (fun i => w i) t := by
  have he (f : Fin K → (Fin N → ℂ)) : ∑ i, f i = f j + ∑ i : {i : Fin K // i ≠ j}, f i.val := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Finset.sum_subtype _ (p := fun i => i ≠ j) (by simp)]
  unfold mimoCleanReceiver mimoInterferenceMap mimoDirectRealMap
  rw [he]
  change mimoOutputRealLinear _ = _
  rw [map_add]
  rfl

theorem mimoMessageObservation_real_eq_directInterfered {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K) :
    (mimoMessageObservation code H j).map (Prod.map id (fun y t => mimoOutputReal (y t))) =
      directInterferedObservation (mimoUserInputJoint code j) (mimoDirectRealMap H j)
        (mimoInterferenceLaw code H j) := by
  let R := mimoUserInputJoint code j
  let I := mimoInterferenceLaw code H j
  let Q : Measure (Fin n → Fin (mimoQuadratureCount N) → ℝ) :=
    Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 (1/2)
  let c : (∀ i, Fin (code.messages i)) → _ := fun w => ((w j,code.encode j (w j)),
    mimoInterferenceMap code H j (fun i => w i))
  let b : (Fin n → TinNoiseIndex K N → ℝ) → _ := fun z t => mimoReceiverQuadratures j (z t)
  have hc : Measurable c := measurable_of_finite _
  have hb : Measurable b := by unfold b mimoReceiverQuadratures; fun_prop
  have hb_law : (Measure.pi fun _ : Fin n => tinNoiseLaw K N).map b = Q :=
    mimoReceiverQuadratures_block_law j
  have hp := Measure.map_prod_map (mimoMessageProduct code)
    (Measure.pi fun _ : Fin n => tinNoiseLaw K N) hc hb
  rw [mimoMessage_signal_interference_independent, hb_law] at hp
  have hassoc : ((R.prod I).prod Q).map (fun z => ((z.1.1,z.2),z.1.2)) = (R.prod Q).prod I := by
    have h := Measure.map_prod_map R (I.prod Q) measurable_id measurable_swap
    rw [Measure.map_id, Measure.prod_swap] at h
    calc
      _ = ((((R.prod I).prod Q).map MeasurableEquiv.prodAssoc).map
          (Prod.map id Prod.swap)).map MeasurableEquiv.prodAssoc.symm := by
            rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
            rfl
      _ = _ := by
        rw [Measure.prodAssoc_prod, ← h, ← Measure.prodAssoc_prod,
          Measure.map_map (by fun_prop) (by fun_prop), MeasurableEquiv.symm_comp_self, Measure.map_id]
  unfold directInterferedObservation independentPostprocessJoint directRealObservation
  have hpost : (((R.prod Q).map (fun z => (z.1.1, fun t => mimoDirectRealMap H j (z.1.2 t) + z.2 t))).prod I).map
      (fun z => (z.1.1,z.1.2+z.2)) = ((R.prod I).prod Q).map
        (fun z => (z.1.1.1, fun t => mimoDirectRealMap H j (z.1.1.2 t) + z.2 t + z.1.2 t)) := by
    have h := Measure.map_prod_map (R.prod Q) I
      (show Measurable (fun z : (Fin (code.messages j) × (Fin n → Fin M → ℂ)) ×
        (Fin n → Fin (mimoQuadratureCount N) → ℝ) =>
          (z.1.1, fun t => mimoDirectRealMap H j (z.1.2 t) + z.2 t)) by fun_prop) measurable_id
    rw [Measure.map_id] at h
    rw [h, Measure.map_map (by fun_prop) (by fun_prop), ← hassoc,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hpost, hp, Measure.map_map (by fun_prop) (hc.prodMap hb),
    mimoMessageObservation_eq_product_noise, Measure.map_map (by unfold mimoOutputReal; fun_prop)
      (by unfold complexReceiveBlock coherentMean; fun_prop)]
  congr 1
  funext z
  dsimp [Function.comp_def, Prod.map, c, b]
  congr 1
  funext t
  rw [mimoReceiver_real_mean_noise, mimoCleanReceiver_split]
  abel

/-- Operational direct-side data processing for every block length. -/
theorem mimoMessageObservation_information_le_smoothed {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K)
    (δ : ℝ)
    (hpsd : (0 : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ) ≤
      1 - (δ • physicalNoiseMatrix (mimoDirectRealMap H j)) *
        (δ • physicalNoiseMatrix (mimoDirectRealMap H j))ᵀ) :
    jointMutualInformation (mimoMessageObservation code H j) ≤
      jointMutualInformation (directSmoothedInputJoint (mimoUserInputJoint code j) j δ) := by
  let D := directInterferedObservation (mimoUserInputJoint code j) (mimoDirectRealMap H j)
    (mimoInterferenceLaw code H j)
  haveI : IsProbabilityMeasure D := independentPostprocessJoint_probability _ _ _ (by fun_prop)
  have hr : D.map (Prod.map id (fun y t => mimoOutputComplex (y t))) = mimoMessageObservation code H j := by
    dsimp only [D]
    rw [← mimoMessageObservation_real_eq_directInterfered, Measure.map_map
      (by unfold mimoOutputComplex; fun_prop) (by unfold mimoOutputReal; fun_prop)]
    have hf : (Prod.map (id : Fin (code.messages j) → Fin (code.messages j))
        (fun (y : Fin n → Fin (mimoQuadratureCount N) → ℝ) t => mimoOutputComplex (y t))) ∘
        (Prod.map id (fun (y : Fin n → Fin N → ℂ) t => mimoOutputReal (y t))) = id := by
      funext z
      simp [Function.comp_def, Prod.map, mimoOutputComplex_real]
    rw [hf, Measure.map_id]
  calc
    _ = jointMutualInformation (D.map (Prod.map id (fun y t => mimoOutputComplex (y t)))) := by rw [hr]
    _ ≤ jointMutualInformation D := jointMutualInformation_map_le D measurable_id (by unfold mimoOutputComplex; fun_prop)
    _ ≤ _ := directInterferedObservation_information_le _ j _ δ hpsd _

open Lean in
run_cmd do
  for decl in #[``mimoCleanReceiver_split, ``mimoMessageObservation_real_eq_directInterfered, ``mimoMessageObservation_information_le_smoothed] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
