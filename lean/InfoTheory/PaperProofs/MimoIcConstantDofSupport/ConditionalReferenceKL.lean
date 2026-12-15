import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AuxiliaryOutput
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Transport
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Conditional relative entropy against fixed reference measures. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal ProbabilityTheory

/-- Conditional KL cost relative to a fixed output reference, with extended values. -/
def conditionalReferenceKL {Γ X : Type*} [MeasurableSpace Γ] [MeasurableSpace X]
    (P : Measure (Γ × X)) (Q : Measure X) : ℝ≥0∞ := klDiv P (P.fst.prod Q)

/-- Coarsening the conditioning variable cannot increase the conditional
reference KL. No finiteness or absolute-continuity assumption is needed. -/
theorem conditionalReferenceKL_coarsen {Γ Δ X : Type*}
    [MeasurableSpace Γ] [MeasurableSpace Δ] [MeasurableSpace X]
    (P : Measure (Γ × X)) [IsProbabilityMeasure P]
    (Q : Measure X) [IsProbabilityMeasure Q] (f : Γ → Δ) (hf : Measurable f) :
    conditionalReferenceKL (P.map (Prod.map f id)) Q ≤ conditionalReferenceKL P Q := by
  have hmap : Measurable (Prod.map f id : Γ × X → Δ × X) := hf.prodMap measurable_id
  have hfst : (P.map (Prod.map f id)).fst = P.fst.map f := by
    rw [Measure.fst, Measure.map_map measurable_fst hmap, Measure.fst,
      Measure.map_map hf measurable_fst]
    rfl
  have hd := klDiv_map_le P (P.fst.prod Q) hmap
  rw [← Measure.map_prod_map P.fst Q hf measurable_id, Measure.map_id] at hd
  simpa [conditionalReferenceKL,hfst] using hd

/-- The conditional reference cost is the integral of the pointwise KL
cost of the regular conditional law, including infinite values. -/
theorem conditionalReferenceKL_eq_lintegral {Γ X : Type*}
    [MeasurableSpace Γ] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (P : Measure (Γ × X)) [IsProbabilityMeasure P] (Q : Measure X) [IsProbabilityMeasure Q] :
    conditionalReferenceKL P Q = ∫⁻ γ, klDiv (P.condKernel γ) Q ∂P.fst := by
  calc
    conditionalReferenceKL P Q = klDiv (P.fst ⊗ₘ P.condKernel) (P.fst ⊗ₘ Kernel.const Γ Q) := by
      rw [Measure.disintegrate, Measure.compProd_const]
      rfl
    _ = _ := by
      rw [GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral]
      simp

/-- Conditional KL obeys the chain rule for a product reference; both
terms are extended nonnegative reals and may be infinite. -/
theorem conditionalReferenceKL_pair_chain {Γ X Y : Type*}
    [MeasurableSpace Γ] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure (Γ × (X × Y))) [IsProbabilityMeasure P]
    (Qx : Measure X) (Qy : Measure Y) [IsProbabilityMeasure Qx] [IsProbabilityMeasure Qy] :
    conditionalReferenceKL P (Qx.prod Qy) =
      conditionalReferenceKL (P.map (fun z => (z.1,z.2.1))) Qx +
      conditionalReferenceKL (P.map (MeasurableEquiv.prodAssoc.symm : Γ × (X × Y) ≃ᵐ (Γ × X) × Y)) Qy := by
  let E : Γ × (X × Y) ≃ᵐ (Γ × X) × Y := MeasurableEquiv.prodAssoc.symm
  let J := P.map E
  haveI : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff E.measurable.aemeasurable).mpr inferInstance
  have hkl : klDiv J ((P.fst.prod (Qx.prod Qy)).map E) = klDiv P (P.fst.prod (Qx.prod Qy)) := by
    apply le_antisymm (klDiv_map_le _ _ E.measurable)
    have h := klDiv_map_le J ((P.fst.prod (Qx.prod Qy)).map E) E.symm.measurable
    rw [show J = P.map E from rfl, Measure.map_map E.symm.measurable E.measurable,
      Measure.map_map E.symm.measurable E.measurable, E.symm_comp_self, Measure.map_id, Measure.map_id] at h
    exact h
  have href : (P.fst.prod (Qx.prod Qy)).map E = (P.fst.prod Qx).prod Qy := by
    rw [← Measure.prodAssoc_prod, Measure.map_map E.measurable MeasurableEquiv.prodAssoc.measurable]
    simp [E]
  have hJ : J.fst = P.map (fun z => (z.1,z.2.1)) := by
    rw [show J = P.map E from rfl, Measure.fst, Measure.map_map measurable_fst E.measurable]
    rfl
  have hJfst : J.fst.fst = P.fst := by
    rw [hJ, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
    rfl
  have hc := klDiv_compProd_eq_add J.fst (P.fst.prod Qx) J.condKernel (Kernel.const (Γ × X) Qy)
  rw [Measure.disintegrate, Measure.compProd_const, Measure.compProd_const] at hc
  rw [href] at hkl
  change klDiv P (P.fst.prod (Qx.prod Qy)) =
    klDiv (P.map (fun z => (z.1,z.2.1))) ((P.map (fun z => (z.1,z.2.1))).fst.prod Qx) +
    klDiv J (J.fst.prod Qy)
  rw [← hJ, hJfst, ← hkl]
  exact hc

open Lean in
run_cmd do
  for decl in #[``conditionalReferenceKL_coarsen, ``conditionalReferenceKL_eq_lintegral,
      ``conditionalReferenceKL_pair_chain] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
