import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalDominatedKL
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
variable {Γ : Type*} [MeasurableSpace Γ] {n : ℕ}

def additiveJoint (R : Measure (Γ × (Fin n → ℝ))) (N : Measure (Fin n → ℝ)) :
    Measure (Γ × (Fin n → ℝ)) :=
  (R.prod N).map (fun z => (z.1.1, z.1.2 + z.2))

theorem additiveJoint_volume (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R] :
    additiveJoint R volume = R.fst.prod volume := by
  let f : ((Γ × (Fin n → ℝ)) × (Fin n → ℝ)) → Γ × (Fin n → ℝ) :=
    fun z => (z.1.1,z.1.2+z.2)
  have hf : Measurable f := by unfold f; fun_prop
  ext A hA
  rw [additiveJoint, Measure.map_apply hf hA, Measure.prod_apply (hf hA), Measure.prod_apply hA]
  rw [Measure.fst, lintegral_map (measurable_measure_prodMk_left hA) measurable_fst]
  apply lintegral_congr
  intro x
  have hm : MeasurableSet (Prod.mk x.1 ⁻¹' A) := measurable_prodMk_left hA
  have h := congrArg (fun μ : Measure (Fin n → ℝ) => μ (Prod.mk x.1 ⁻¹' A))
    (map_add_left_eq_self (volume : Measure (Fin n → ℝ)) x.2)
  rw [Measure.map_apply (by fun_prop) hm] at h
  exact h

theorem additiveJoint_le_volume (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (N : Measure (Fin n → ℝ)) (C : ℝ≥0∞) (hC : C ≠ ⊤) (hN : N ≤ C • volume) :
    additiveJoint R N ≤ C • (R.fst.prod volume) := by
  haveI : SFinite (C • (volume : Measure (Fin n → ℝ))) := inferInstance
  have hf : Measurable (fun z : (Γ × (Fin n → ℝ)) × (Fin n → ℝ) => (z.1.1,z.1.2+z.2)) := by fun_prop
  have hh := Measure.map_mono (Measure.prod_mono (le_refl R) hN) hf
  rw [Measure.prod_smul_right, Measure.map_smul _ hf.aemeasurable] at hh
  exact hh.trans_eq (congrArg (C • ·) (additiveJoint_volume R))

open Lean in
run_cmd do
  for decl in #[``additiveJoint_volume, ``additiveJoint_le_volume] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
