import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DependentLayerChainSteps

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

/-- Reference entropy of a pair splits into the first marginal entropy and the
second conditional entropy. -/
theorem unconditional_reference_pair_chain {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (Qx : Measure X) (Qy : Measure Y) [IsProbabilityMeasure Qx] [IsProbabilityMeasure Qy]
    (cx : X → ℝ) (cy : Y → ℝ) (hcx : Measurable cx) (hcy : Measurable cy)
    (hix : Integrable (fun z : X × Y => cx z.1) P)
    (hiy : Integrable (fun z : X × Y => cy z.2) P)
    (hfinite : klDiv P (Qx.prod Qy) ≠ ⊤) :
    ((∫ z, cx z.1 + cy z.2 ∂P) - (klDiv P (Qx.prod Qy)).toReal) =
      ((∫ x, cx x ∂P.fst) - (klDiv P.fst Qx).toReal) +
        conditionalReferenceEntropy P Qy cy := by
  let R := unitReferenceJoint P
  have hR : R = P.map (fun z => ((),z)) := by
    dsimp [R,unitReferenceJoint]
    exact Measure.dirac_prod ()
  have hix' : Integrable (fun z : Unit × (X × Y) => cx z.2.1) R := by
    rw [hR]
    exact (integrable_map_measure (show AEStronglyMeasurable (fun z : Unit × (X × Y) => cx z.2.1) _ from
      (hcx.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable) (by fun_prop)).2 hix
  have hiy' : Integrable (fun z : Unit × (X × Y) => cy z.2.2) R := by
    rw [hR]
    exact (integrable_map_measure (show AEStronglyMeasurable (fun z : Unit × (X × Y) => cy z.2.2) _ from
      (hcy.comp (measurable_snd.comp measurable_snd)).aestronglyMeasurable) (by fun_prop)).2 hiy
  have hRkl : conditionalReferenceKL R (Qx.prod Qy) ≠ ⊤ := by
    dsimp [R]; rw [unitReferenceJoint_kl]; exact hfinite
  have hh := conditionalReferenceEntropy_pair_chain R Qx Qy cx cy hcx hcy hix' hiy' hRkl
  have hleft : conditionalReferenceEntropy R (Qx.prod Qy) (fun z => cx z.1 + cy z.2) =
      (∫ z, cx z.1 + cy z.2 ∂P) - (klDiv P (Qx.prod Qy)).toReal := by
    exact unitReferenceJoint_entropy P (Qx.prod Qy) _
  have hx : R.map (fun z => (z.1,z.2.1)) = unitReferenceJoint P.fst := by
    rw [hR,Measure.map_map (by fun_prop) (by fun_prop)]
    unfold unitReferenceJoint Measure.fst
    rw [Measure.dirac_prod, Measure.map_map (by fun_prop) measurable_fst]
    rfl
  have hy : R.map (MeasurableEquiv.prodAssoc.symm : Unit × (X × Y) ≃ᵐ (Unit × X) × Y) =
      P.map (Prod.map (fun x => ((),x)) id) := by
    rw [hR, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
  rw [hleft,hx,unitReferenceJoint_entropy,hy,conditionalReferenceEntropy_add_unit] at hh
  exact hh

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``unconditional_reference_pair_chain).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "unconditional_reference_pair_chain depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
