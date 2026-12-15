import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UsersSmoothedOutputKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedBlockKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UsersMapEquiv

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal
variable {Γ : Type*} [MeasurableSpace Γ] {k n r s : ℕ}

def blockOutputFlat (A : (Fin k → Fin n → Fin r → ℝ) →ₗ[ℝ] (Fin n → Fin s → ℝ)) :
    (Fin k → Fin (n*r) → ℝ) →ₗ[ℝ] (Fin (n*s) → ℝ) where
  toFun x := (blockUnflatten n s).symm (A (fun i => blockUnflatten n r (x i)))
  map_add' x y := by
    apply (blockUnflatten n s).injective
    ext t j
    simp only [blockUnflatten_apply, blockFlatten_apply, blockUnflatten_add, Pi.add_apply, Equiv.symm_apply_apply]
    change A ((fun i => blockUnflatten n r (x i)) + (fun i => blockUnflatten n r (y i))) t j = _
    rw [map_add]
    rfl
  map_smul' a x := by
    apply (blockUnflatten n s).injective
    ext t j
    have hs (z : Fin (n*r) → ℝ) : blockUnflatten n r (a • z) = a • blockUnflatten n r z := by
      ext t j
      simp [blockUnflatten_apply, smul_eq_mul]
    simp only [blockUnflatten_apply, blockFlatten_apply, hs, Pi.smul_apply, Equiv.symm_apply_apply]
    change A (a • (fun i => blockUnflatten n r (x i))) t j = _
    rw [map_smul]
    rfl

theorem blockOutputFlat_surjective
    (A : (Fin k → Fin n → Fin r → ℝ) →ₗ[ℝ] (Fin n → Fin s → ℝ))
    (hA : Function.Surjective A) : Function.Surjective (blockOutputFlat A) := by
  intro y
  obtain ⟨z,hz⟩ := hA (blockUnflatten n s y)
  refine ⟨fun i => (blockUnflatten n r).symm (z i), ?_⟩
  change (blockUnflatten n s).symm (A (fun i => blockUnflatten n r ((blockUnflatten n r).symm (z i)))) = y
  simp [hz]

theorem usersOutputJoint_map_output {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace Z] [Nonempty Z] (R : Fin k → Measure (Γ × X))
    [∀ i, IsProbabilityMeasure (R i)] (f : (Fin k → X) → Y) (hf : Measurable f)
    (g : Y → Z) (hg : Measurable g) :
    (usersOutputJoint R f).map (Prod.map id g) = usersOutputJoint R (g ∘ f) := by
  unfold usersOutputJoint
  rw [Measure.map_map (measurable_id.prodMap hg) (measurable_id.prodMap hf)]
  rfl

/-- Finite-power Gaussian-smoothed user blocks have finite output KL for every
surjective linear block output map. -/
theorem usersSmoothedBlockOutput_conditionalKL_ne_top
    (R : Fin k → Measure (Γ × (Fin n → Fin r → ℝ))) [∀ i, IsProbabilityMeasure (R i)]
    (v : ℝ≥0) (hv : v ≠ 0)
    (A : (Fin k → Fin n → Fin r → ℝ) →ₗ[ℝ] (Fin n → Fin s → ℝ))
    (hA : Function.Surjective A)
    (hR : ∀ i t j, Integrable (fun p => (p.2 t j)^2) (R i)) :
    conditionalReferenceKL (usersOutputJoint (fun i => smoothedBlockJoint (R i) v) A)
      (Measure.pi fun _ : Fin n => vectorGaussian (0 : Fin s → ℝ) 1) ≠ ⊤ := by
  let e := blockUnflatten n r
  let o := blockUnflatten n s
  let F : Fin k → Measure (Γ × (Fin (n*r) → ℝ)) := fun i => (R i).map (Prod.map id e.symm)
  have hFmeas : Measurable (Prod.map id e.symm : Γ × (Fin n → Fin r → ℝ) → Γ × (Fin (n*r) → ℝ)) :=
    measurable_id.prodMap e.symm.measurable
  haveI : ∀ i, IsProbabilityMeasure (F i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff hFmeas.aemeasurable).mpr inferInstance
  have hF (i : Fin k) (u : Fin (n*r)) : Integrable (fun p => (p.2 u)^2) (F i) := by
    apply (integrable_map_measure (g := fun p : Γ × (Fin (n*r) → ℝ) => (p.2 u)^2)
      (by fun_prop) hFmeas.aemeasurable).mpr
    simpa only [Function.comp_def, Prod.map_snd, e, blockFlatten_apply] using
      hR i (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
  let D := blockOutputFlat A
  have hD : Function.Surjective D := blockOutputFlat_surjective A hA
  have hk := usersSmoothedOutput_conditionalKL_ne_top F v hv D hD hF
  let S : Fin k → Measure (Γ × (Fin (n*r) → ℝ)) := fun i => varianceSmoothedJoint (F i) v
  have hS : (fun i => smoothedBlockJoint (R i) v) = fun i => (S i).map (Prod.map id e) := by
    funext i
    exact smoothedBlockJoint_unflatten (R i) v
  let P := usersOutputJoint S D
  have hDmeas : Measurable D := D.continuous_of_finiteDimensional.measurable
  haveI : IsProbabilityMeasure P := usersOutputJoint_probability S D hDmeas
  have houtput : usersOutputJoint (fun i => smoothedBlockJoint (R i) v) A =
      P.map (Prod.map id o) := by
    rw [hS, usersOutputJoint_map_inputs S e e.measurable A A.continuous_of_finiteDimensional.measurable,
      usersOutputJoint_map_output S D hDmeas o o.measurable]
    congr 1
    funext x
    change A (fun i => e (x i)) = o ((o.symm (A (fun i => e (x i)))))
    exact (o.apply_symm_apply _).symm
  rw [houtput, ← blockUnflatten_gaussian (n := n) (r := s) 1,
    conditionalReferenceKL_output_equiv]
  exact hk

open Lean in
run_cmd do
  for decl in #[``blockOutputFlat_surjective, ``usersOutputJoint_map_output,
      ``usersSmoothedBlockOutput_conditionalKL_ne_top] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
