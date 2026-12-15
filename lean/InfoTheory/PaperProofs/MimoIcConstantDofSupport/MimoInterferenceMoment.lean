import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoIndependentShift

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators

def mimoInterferenceJoint {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) :
    Measure (Unit × (Fin n → Fin (mimoQuadratureCount N) → ℝ)) :=
  (mimoInterferenceLaw code H j).map (fun x => ((),x))

instance mimoInterferenceJoint_probability {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) : IsProbabilityMeasure (mimoInterferenceJoint code H j) := by
  unfold mimoInterferenceJoint
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem mimoInterferenceJoint_moments {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (t : Fin n) (q : Fin (mimoQuadratureCount N)) :
    Integrable (fun z => (z.2 t q)^2) (mimoInterferenceJoint code H j) := by
  unfold mimoInterferenceJoint mimoInterferenceLaw
  rw [Measure.map_map (by fun_prop) (measurable_of_finite _)]
  apply (integrable_map_measure (by fun_prop) (measurable_of_finite _).aemeasurable).2
  exact Integrable.of_finite

theorem mimoNoisyInterferenceLaw_eq_smoothed {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K) :
    mimoNoisyInterferenceLaw code H j = (smoothedBlockJoint (mimoInterferenceJoint code H j) (1/2)).snd := by
  unfold mimoNoisyInterferenceLaw smoothedBlockJoint mimoInterferenceJoint Measure.snd
  have h := Measure.map_prod_map (mimoInterferenceLaw code H j)
    (Measure.pi fun _ : Fin n => vectorGaussian (0 : Fin (mimoQuadratureCount N) → ℝ) (1/2))
    (show Measurable (fun x : Fin n → Fin (mimoQuadratureCount N) → ℝ => ((),x)) by fun_prop) measurable_id
  rw [Measure.map_id] at h
  rw [h, Measure.map_map measurable_snd (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

def mimoMessageCleanJoint {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) :
    Measure (Fin (code.messages j) × (Fin n → Fin (mimoQuadratureCount N) → ℝ)) :=
  (mimoMessageProduct code).map (fun w => (w j, mimoCleanReceiver code H j w))

instance mimoMessageCleanJoint_probability {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) : IsProbabilityMeasure (mimoMessageCleanJoint code H j) := by
  unfold mimoMessageCleanJoint
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance

theorem mimoMessageCleanJoint_moments {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (t : Fin n) (q : Fin (mimoQuadratureCount N)) :
    Integrable (fun z => (z.2 t q)^2) (mimoMessageCleanJoint code H j) := by
  unfold mimoMessageCleanJoint
  apply (integrable_map_measure (by fun_prop) (measurable_of_finite _).aemeasurable).2
  exact Integrable.of_finite

theorem mimoMessageObservation_real_eq_smoothed {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K) :
    (mimoMessageObservation code H j).map (Prod.map id (fun y t => mimoOutputReal (y t))) =
      smoothedBlockJoint (mimoMessageCleanJoint code H j) (1/2) := by
  let a : (∀ i, Fin (code.messages i)) → _ := fun w => (w j,mimoCleanReceiver code H j w)
  let b : (Fin n → TinNoiseIndex K N → ℝ) → _ := fun z t => mimoReceiverQuadratures j (z t)
  have ha : Measurable a := measurable_of_finite _
  have hb : Measurable b := by unfold b mimoReceiverQuadratures; fun_prop
  have hp := Measure.map_prod_map (mimoMessageProduct code)
    (Measure.pi fun _ : Fin n => tinNoiseLaw K N) ha hb
  rw [mimoReceiverQuadratures_block_law j] at hp
  unfold smoothedBlockJoint mimoMessageCleanJoint
  change _ = (((mimoMessageProduct code).map a).prod
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 (1/2))).map _
  rw [hp, Measure.map_map (by fun_prop) (ha.prodMap hb), mimoMessageObservation_eq_product_noise,
    Measure.map_map (by unfold mimoOutputReal; fun_prop) (by unfold complexReceiveBlock coherentMean; fun_prop)]
  congr 1
  funext z
  dsimp [Function.comp_def, Prod.map, a, b]
  congr 1
  funext t
  exact mimoReceiver_real_mean_noise code H j z.1 z.2 t

open Lean in
run_cmd do
  for decl in #[``mimoInterferenceJoint_probability, ``mimoInterferenceJoint_moments,
      ``mimoNoisyInterferenceLaw_eq_smoothed, ``mimoMessageCleanJoint_probability,
      ``mimoMessageCleanJoint_moments, ``mimoMessageObservation_real_eq_smoothed] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
