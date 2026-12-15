import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentShift
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectedTin
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoFano

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal

/-- The message/output law obtained by postprocessing a message/input pair
with independent noise. -/
def independentPostprocessJoint {J S Z Y : Type*}
    [MeasurableSpace J] [MeasurableSpace S] [MeasurableSpace Z] [MeasurableSpace Y]
    (R : Measure (J × S)) (ν : Measure Z) (f : Z → S → Y) : Measure (J × Y) :=
  (R.prod ν).map (fun z => (z.1.1, f z.2 z.1.2))

theorem independentPostprocessJoint_probability {J S Z Y : Type*}
    [MeasurableSpace J] [MeasurableSpace S] [MeasurableSpace Z] [MeasurableSpace Y]
    (R : Measure (J × S)) [IsProbabilityMeasure R] (ν : Measure Z) [IsProbabilityMeasure ν]
    (f : Z → S → Y) (hf : Measurable (fun z : Z × S => f z.1 z.2)) :
    IsProbabilityMeasure (independentPostprocessJoint R ν f) := by
  unfold independentPostprocessJoint
  apply (Measure.isProbabilityMeasure_map_iff ?_).mpr inferInstance
  exact ((measurable_fst.comp measurable_fst).prodMk
    (hf.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).aemeasurable

/-- Independent postprocessing of the input cannot increase message
information, without finiteness assumptions on mutual information. -/
theorem independentPostprocessJoint_information_le {J S Z Y : Type*}
    [MeasurableSpace J] [MeasurableSpace S] [MeasurableSpace Z] [MeasurableSpace Y]
    (R : Measure (J × S)) [IsProbabilityMeasure R] (ν : Measure Z) [IsProbabilityMeasure ν]
    (f : Z → S → Y) (hf : Measurable (fun z : Z × S => f z.1 z.2)) :
    jointMutualInformation (independentPostprocessJoint R ν f) ≤ jointMutualInformation R := by
  let Q := independentShiftJoint R ν f
  haveI : IsProbabilityMeasure Q := independentShiftJoint_probability R ν f hf
  have hmap : Q.map (Prod.map id Prod.snd) = independentPostprocessJoint R ν f := by
    unfold Q independentShiftJoint independentPostprocessJoint
    rw [Measure.map_map (measurable_id.prodMap measurable_snd) (by fun_prop)]
    rfl
  rw [← hmap]
  exact (jointMutualInformation_map_le Q measurable_id measurable_snd).trans
    (independentShiftJoint_information_le R ν f hf)

/-- The operational direct-side bound follows as soon as the actual observation
law is represented by independent postprocessing of the smoothed input law. -/
theorem mimo_direct_information_of_postprocess {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K)
    {S Z : Type*} [MeasurableSpace S] [MeasurableSpace Z]
    (R : Measure (Fin (code.messages j) × S)) [IsProbabilityMeasure R]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (f : Z → S → (Fin n → Fin N → ℂ))
    (hf : Measurable (fun z : Z × S => f z.1 z.2))
    (hrep : mimoMessageObservation code H j = independentPostprocessJoint R ν f) :
    jointMutualInformation (mimoMessageObservation code H j) ≤ jointMutualInformation R := by
  rw [hrep]
  exact independentPostprocessJoint_information_le R ν f hf

open Lean in
run_cmd do
  for decl in #[``independentPostprocessJoint_probability, ``independentPostprocessJoint_information_le,
      ``mimo_direct_information_of_postprocess] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
