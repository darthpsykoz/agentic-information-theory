import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AuxiliaryOutput

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.MimoIcConstantDof

variable {J Y X Z : Type*} [MeasurableSpace J] [MeasurableSpace Y]
  [MeasurableSpace X] [MeasurableSpace Z]

/-- Attach an independent input and form the shifted observation. -/
noncomputable def independentShiftJoint (R : Measure (J × Y)) (μ : Measure X)
    (s : X → Y → Z) : Measure (J × X × Z) :=
  (R.prod μ).map (fun t => (t.1.1, t.2, s t.2 t.1.2))

private theorem independentShift_map_measurable (s : X → Y → Z)
    (hs : Measurable (fun t : X × Y => s t.1 t.2)) :
    Measurable (fun t : (J × Y) × X => (t.1.1, t.2, s t.2 t.1.2)) := by
  exact (measurable_fst.comp measurable_fst).prodMk
    (measurable_snd.prodMk (hs.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))

/-- The independent shift construction preserves total mass. -/
theorem independentShiftJoint_probability (R : Measure (J × Y)) [IsProbabilityMeasure R]
    (μ : Measure X) [IsProbabilityMeasure μ] (s : X → Y → Z)
    (hs : Measurable (fun t : X × Y => s t.1 t.2)) :
    IsProbabilityMeasure (independentShiftJoint R μ s) :=
  (Measure.isProbabilityMeasure_map_iff (independentShift_map_measurable s hs).aemeasurable).mpr inferInstance

/-- The input is independent of the reference variable. -/
theorem independentShiftJoint_map_input (R : Measure (J × Y)) [IsProbabilityMeasure R]
    (μ : Measure X) [IsProbabilityMeasure μ] (s : X → Y → Z)
    (hs : Measurable (fun t : X × Y => s t.1 t.2)) :
    (independentShiftJoint R μ s).map (fun t => (t.1, t.2.1)) = (R.map Prod.fst).prod μ := by
  rw [independentShiftJoint, Measure.map_map (by fun_prop) (independentShift_map_measurable s hs)]
  change (R.prod μ).map (Prod.map Prod.fst id) = _
  rw [← Measure.map_prod_map R μ measurable_fst measurable_id, Measure.map_id]

/-- Independent randomization and deterministic postprocessing cannot increase mutual information. -/
theorem independentShiftJoint_information_le (R : Measure (J × Y)) [IsProbabilityMeasure R]
    (μ : Measure X) [IsProbabilityMeasure μ] (s : X → Y → Z)
    (hs : Measurable (fun t : X × Y => s t.1 t.2)) :
    jointMutualInformation (independentShiftJoint R μ s) ≤ jointMutualInformation R := by
  let A := R.map Prod.fst
  let B := R.map Prod.snd
  let f : (J × Y) × X → J × X × Z := fun t => (t.1.1, t.2, s t.2 t.1.2)
  let g : Y × X → X × Z := fun t => (t.2, s t.2 t.1)
  have hf : Measurable f := independentShift_map_measurable s hs
  have hg : Measurable g := measurable_snd.prodMk (hs.comp (measurable_snd.prodMk measurable_fst))
  haveI : IsProbabilityMeasure A := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure B := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hfst : (independentShiftJoint R μ s).map Prod.fst = A := by
    rw [independentShiftJoint, Measure.map_map measurable_fst hf]
    change (R.prod μ).map (Prod.fst ∘ Prod.fst) = A
    rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : (independentShiftJoint R μ s).map Prod.snd = (B.prod μ).map g := by
    rw [independentShiftJoint, Measure.map_map measurable_snd hf]
    change (R.prod μ).map (g ∘ Prod.map Prod.snd id) = _
    rw [← Measure.map_map hg (measurable_snd.prodMap measurable_id),
      ← Measure.map_prod_map R μ measurable_snd measurable_id, Measure.map_id]
  have href : ((A.prod B).prod μ).map f = A.prod ((B.prod μ).map g) := by
    have hprod : (A.prod (B.prod μ)).map (Prod.map id g) =
        A.prod ((B.prod μ).map g) := by
      simpa using (Measure.map_prod_map A (B.prod μ) measurable_id hg).symm
    rw [← hprod, ← Measure.prodAssoc_prod, Measure.map_map (measurable_id.prodMap hg)
      MeasurableEquiv.prodAssoc.measurable]
    rfl
  have hdpi := klDiv_map_le (R.prod μ) ((A.prod B).prod μ) hf
  rw [href] at hdpi
  have hkl : klDiv (R.prod μ) ((A.prod B).prod μ) = klDiv R (A.prod B) := by
    rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left]
  rw [hkl] at hdpi
  change klDiv ((R.prod μ).map f) _ ≤ klDiv R (A.prod B)
  rw [hfst, hsnd]
  exact hdpi

open Lean in
run_cmd do
  for decl in #[``independentShiftJoint_probability, ``independentShiftJoint_map_input,
      ``independentShiftJoint_information_le] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
