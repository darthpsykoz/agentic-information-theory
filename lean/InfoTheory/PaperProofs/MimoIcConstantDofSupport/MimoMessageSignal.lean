import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoOutputQuadratures

set_option maxHeartbeats 1600000

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators

def mimoChannelLinear {K M N : ℕ} (H : ConstantMimoChannel K M N) (j i : Fin K) :
    (Fin M → ℂ) →ₗ[ℂ] (Fin N → ℂ) := Matrix.toLin' (Matrix.of (fun b a => H (j,i,b,a)))

def mimoDirectRealMap {K M N : ℕ} (H : ConstantMimoChannel K M N) (j : Fin K) :
    (Fin M → ℂ) →ₗ[ℝ] (Fin (mimoQuadratureCount N) → ℝ) :=
  mimoOutputRealLinear.comp ((mimoChannelLinear H j j).restrictScalars ℝ)

def mimoUserInputJoint {K M N n : ℕ} (code : ConstantMimoCode K M N n) (j : Fin K) :
    Measure (Fin (code.messages j) × (Fin n → Fin M → ℂ)) :=
  (Measure.uniformOfFinset (Finset.univ : Finset (Fin (code.messages j)))).map
    (fun w => (w,code.encode j w))

instance mimoUserInputJoint_probability {K M N n : ℕ} (code : ConstantMimoCode K M N n) (j : Fin K) :
    IsProbabilityMeasure (mimoUserInputJoint code j) := by
  unfold mimoUserInputJoint
  apply (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
  infer_instance

def mimoOtherMessageLaw {K M N n : ℕ} (code : ConstantMimoCode K M N n) (j : Fin K) :
    Measure (∀ i : {i : Fin K // i ≠ j}, Fin (code.messages i)) :=
  Measure.pi (fun i : {i : Fin K // i ≠ j} => Measure.uniformOfFinset
    (Finset.univ : Finset (Fin (code.messages i))))

instance mimoOtherMessageLaw_probability {K M N n : ℕ} (code : ConstantMimoCode K M N n) (j : Fin K) :
    IsProbabilityMeasure (mimoOtherMessageLaw code j) := by unfold mimoOtherMessageLaw; infer_instance

def mimoInterferenceMap {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K)
    (w : ∀ i : {i : Fin K // i ≠ j}, Fin (code.messages i)) : Fin n → Fin (mimoQuadratureCount N) → ℝ :=
  fun t => mimoOutputReal (∑ i : {i : Fin K // i ≠ j}, mimoChannelLinear H j i (code.encode i (w i) t))

def mimoInterferenceLaw {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) : Measure (Fin n → Fin (mimoQuadratureCount N) → ℝ) :=
  (mimoOtherMessageLaw code j).map (mimoInterferenceMap code H j)

instance mimoInterferenceLaw_probability {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) : IsProbabilityMeasure (mimoInterferenceLaw code H j) := by
  unfold mimoInterferenceLaw
  apply (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr
  infer_instance

/-- Designated user's message/codeword pair is independent of interference
from all other independently sampled messages. -/
theorem mimoMessage_signal_interference_independent {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K) :
    (mimoMessageProduct code).map (fun w => ((w j,code.encode j (w j)),
      mimoInterferenceMap code H j (fun i => w i))) =
      (mimoUserInputJoint code j).prod (mimoInterferenceLaw code H j) := by
  let W := ∀ i : {i : Fin K // i ≠ j}, Fin (code.messages i)
  let J := Fin (code.messages j)
  let split : (∀ i, Fin (code.messages i)) → W × J := fun w => (fun i => w i,w j)
  let f : W → Fin n → Fin (mimoQuadratureCount N) → ℝ := mimoInterferenceMap code H j
  let g : J → J × (Fin n → Fin M → ℂ) := fun w => (w,code.encode j w)
  have hf : Measurable f := measurable_of_finite _
  have hg : Measurable g := measurable_of_finite _
  have hsplit : (mimoMessageProduct code).map split = (mimoOtherMessageLaw code j).prod
      (Measure.uniformOfFinset (Finset.univ : Finset J)) := mimoMessageProduct_split code j
  have h := Measure.map_prod_map (mimoOtherMessageLaw code j)
    (Measure.uniformOfFinset (Finset.univ : Finset J)) hf hg
  rw [← hsplit, Measure.map_map (hf.prodMap hg) (by fun_prop)] at h
  have hs := congrArg (fun μ => μ.map Prod.swap) h
  rw [Measure.prod_swap, Measure.map_map measurable_swap (by fun_prop)] at hs
  exact hs.symm

open Lean in
run_cmd do
  for decl in #[``mimoUserInputJoint_probability, ``mimoOtherMessageLaw_probability,
      ``mimoInterferenceLaw_probability, ``mimoMessage_signal_interference_independent] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
