import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ShiftedAjnLayer
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalBlockChain

/-! Actual receiver blocks and their timewise factorization. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory
variable {k n r s : ℕ} {Γ Δ : Type*} [MeasurableSpace Γ] [MeasurableSpace Δ]

def receiverBlockJoint (R : Fin k → Measure (Γ × (Fin n → Fin r → ℝ)))
    (L : (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (b : (Fin k → Γ) → Fin n → Fin s → ℝ) (f : (Fin k → Γ) → Δ) :
    Measure (Δ × (Fin n → Fin s → ℝ)) :=
  (Measure.pi R).map (fun z => (f (fun i => (z i).1),
    fun t => L (fun i => (z i).2 t) + b (fun i => (z i).1) t))

def receiverPastCoarsen (t : Fin n)
    (L : (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (b : (Fin k → Γ) → Fin n → Fin s → ℝ) (f : (Fin k → Γ) → Δ)
    (z : Fin k → Γ × (Fin t.val → Fin r → ℝ)) : Δ × (Fin t.val → Fin s → ℝ) :=
  (f (fun i => (z i).1), fun p => L (fun i => (z i).2 p) +
    b (fun i => (z i).1) ⟨p.val, lt_trans p.isLt t.isLt⟩)

def receiverCurrentShift (t : Fin n) (b : (Fin k → Γ) → Fin n → Fin s → ℝ)
    (z : Fin k → Γ × (Fin t.val → Fin r → ℝ)) : Fin s → ℝ :=
  b (fun i => (z i).1) t

theorem receiverBlock_past_eq (R : Fin k → Measure (Γ × (Fin n → Fin r → ℝ)))
    [∀ i, IsProbabilityMeasure (R i)]
    (L : (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (b : (Fin k → Γ) → Fin n → Fin s → ℝ) (hb : Measurable b)
    (f : (Fin k → Γ) → Δ) (hf : Measurable f) (t : Fin n) :
    blockPastJoint (receiverBlockJoint R L b f) t =
      (conditionalTranslate (usersOutputJoint (fun i => blockPastJoint (R i) t) L)
        (receiverCurrentShift t b)).map (Prod.map (receiverPastCoarsen t L b f) id) := by
  let g : Γ × (Fin n → Fin r → ℝ) → (Γ × (Fin t.val → Fin r → ℝ)) × (Fin r → ℝ) :=
    fun z => ((z.1, fun p => z.2 ⟨p.val,lt_trans p.isLt t.isLt⟩),z.2 t)
  have hg : Measurable g := by fun_prop
  have hL : Measurable L := L.continuous_of_finiteDimensional.measurable
  have hb' : Measurable (receiverCurrentShift (r := r) t b) := by unfold receiverCurrentShift; fun_prop
  have hp : Measurable (receiverPastCoarsen t L b f) := by unfold receiverPastCoarsen; fun_prop
  have hout : Measurable (fun z : Fin k → Γ × (Fin n → Fin r → ℝ) =>
      (f (fun i => (z i).1), fun q => L (fun i => (z i).2 q) + b (fun i => (z i).1) q)) := by fun_prop
  unfold blockPastJoint receiverBlockJoint conditionalTranslate usersOutputJoint usersJoint
  rw [Measure.map_map (by fun_prop) hout,
    Measure.map_map (hp.prodMap measurable_id) (by fun_prop),
    Measure.map_map (by fun_prop) (measurable_id.prodMap hL),
    Measure.map_map (by fun_prop)
      (MeasurableEquiv.arrowProdEquivProdArrow _ _ _).measurable]
  have hpi : Measure.pi (fun i => (R i).map g) = (Measure.pi R).map (fun z i => g (z i)) :=
    (Measure.pi_map_pi (fun _ => hg.aemeasurable)).symm
  rw [hpi, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

open Lean in
run_cmd do
  for decl in #[``receiverBlock_past_eq] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
