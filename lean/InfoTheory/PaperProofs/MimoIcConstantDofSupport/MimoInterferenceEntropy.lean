import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoIndependentShift
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoOutputEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedFlatBounds

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

instance mimoNoisyInterferenceLaw_probability {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) : IsProbabilityMeasure (mimoNoisyInterferenceLaw code H j) := by
  unfold mimoNoisyInterferenceLaw
  exact (Measure.isProbabilityMeasure_map_iff (show Measurable (fun z :
    (Fin n → Fin (mimoQuadratureCount N) → ℝ) × (Fin n → Fin (mimoQuadratureCount N) → ℝ) => z.1+z.2) by fun_prop).aemeasurable).mpr inferInstance

theorem mimoMessageObservation_information_eq_real {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K) :
    jointMutualInformation (mimoMessageObservation code H j) =
      jointMutualInformation ((mimoMessageObservation code H j).map
        (Prod.map id (fun y t => mimoOutputReal (y t)))) := by
  let P := mimoMessageObservation code H j
  let f : (Fin n → Fin N → ℂ) → (Fin n → Fin (mimoQuadratureCount N) → ℝ) := fun y t => mimoOutputReal (y t)
  let g : (Fin n → Fin (mimoQuadratureCount N) → ℝ) → (Fin n → Fin N → ℂ) := fun y t => mimoOutputComplex (y t)
  have hf : Measurable f := by unfold f mimoOutputReal; fun_prop
  have hg : Measurable g := by unfold g mimoOutputComplex; fun_prop
  haveI : IsProbabilityMeasure (P.map (Prod.map id f)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMap hf).aemeasurable).mpr inferInstance
  have h1 := jointMutualInformation_map_le P measurable_id hf
  have h2 := jointMutualInformation_map_le (P.map (Prod.map id f)) measurable_id hg
  have he : (P.map (Prod.map id f)).map (Prod.map id g) = P := by
    rw [Measure.map_map (measurable_id.prodMap hg) (measurable_id.prodMap hf)]
    have h : (Prod.map id g ∘ Prod.map id f : Fin (code.messages j) × (Fin n → Fin N → ℂ) → _) = id := by
      funext z
      cases z with | mk a x => simp [Prod.map,Function.comp_def,f,g,mimoOutputComplex_real]
    rw [h,Measure.map_id]
  rw [he] at h2
  exact le_antisymm h2 h1

theorem mimoMessageObservation_interference_entropy_of_finite {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K)
    (hν : ∀ i, Integrable (fun x => (x i)^2)
      ((mimoNoisyInterferenceLaw code H j).map (blockUnflatten n (mimoQuadratureCount N)).symm))
    (hT : ∀ i, Integrable (fun z => (z.2 i)^2)
      (((mimoMessageObservation code H j).map (Prod.map id (fun y t => mimoOutputReal (y t)))).map
        (Prod.map id (blockUnflatten n (mimoQuadratureCount N)).symm)))
    (hKν : klDiv ((mimoNoisyInterferenceLaw code H j).map (blockUnflatten n (mimoQuadratureCount N)).symm)
      (vectorGaussian (0 : Fin (n*mimoQuadratureCount N) → ℝ) 1) ≠ ⊤)
    (hKT : conditionalReferenceKL
      (((mimoMessageObservation code H j).map (Prod.map id (fun y t => mimoOutputReal (y t)))).map
        (Prod.map id (blockUnflatten n (mimoQuadratureCount N)).symm))
      (vectorGaussian (0 : Fin (n*mimoQuadratureCount N) → ℝ) 1) ≠ ⊤) :
    (jointMutualInformation (mimoMessageObservation code H j)).toReal =
      mimoReceiverOutputEntropy code H j -
      canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin (mimoQuadratureCount N) → ℝ))))
        (mimoNoisyInterferenceLaw code H j) := by
  let U := Measure.uniformOfFinset (Finset.univ : Finset (Fin (code.messages j)))
  let V := mimoNoisyInterferenceLaw code H j
  let b := mimoMessageDirectShift code H j
  let T := blockIndependentShift U V b
  have hb : Measurable b := measurable_of_finite _
  have he := mimoMessageObservation_real_eq_independentShift code H j
  have hh := blockIndependentShift_information_entropy U V b hb hν
    (by rw [← he]; exact hT) hKν (by rw [← he]; exact hKT)
  have hs : T.snd = (mimoMessageObservation code H j).snd.map (fun y t => mimoOutputReal (y t)) := by
    change (blockIndependentShift U V b).snd = _
    rw [← he, Measure.snd, Measure.map_map measurable_snd (measurable_id.prodMap (by unfold mimoOutputReal; fun_prop)),
      Measure.snd, Measure.map_map (by unfold mimoOutputReal; fun_prop) measurable_snd]
    rfl
  rw [mimoMessageObservation_information_eq_real,he]
  change (jointMutualInformation T).toReal = _
  rw [show mimoReceiverOutputEntropy code H j = canonicalDensityEntropy
    (Measure.pi (fun _ : Fin n => (volume : Measure (Fin (mimoQuadratureCount N) → ℝ)))) T.snd from by
      unfold mimoReceiverOutputEntropy; rw [hs]]
  exact hh

open Lean in
run_cmd do
  for decl in #[``mimoNoisyInterferenceLaw_probability, ``mimoMessageObservation_information_eq_real,
      ``mimoMessageObservation_interference_entropy_of_finite] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
