import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UsersGaussianDomination

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
variable {Γ : Type*} [MeasurableSpace Γ] {k r s : ℕ}

theorem additiveJoint_fst (R : Measure (Γ × (Fin s → ℝ)))
    (N : Measure (Fin s → ℝ)) [IsProbabilityMeasure N] : (additiveJoint R N).fst = R.fst := by
  unfold Measure.fst additiveJoint
  rw [Measure.map_map measurable_fst (by fun_prop)]
  change Measure.map (Prod.fst ∘ Prod.fst) (R.prod N) = _
  rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

theorem usersSmoothedOutput_joint_bound (R : Fin k → Measure (Γ × (Fin r → ℝ)))
    [∀ i, IsProbabilityMeasure (R i)] (v : ℝ≥0) (hv : v ≠ 0)
    (L : (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ)) (hL : Function.Surjective L) :
    let P := usersOutputJoint (fun i => varianceSmoothedJoint (R i) v) L
    ∃ B : ℝ, 0 < B ∧ P ≤ (P.fst.prod volume).withDensity (fun _ => ENNReal.ofReal B) := by
  let G := vectorGaussian (0 : Fin r → ℝ) v
  let X := usersOutputJoint R L
  let N := (Measure.pi fun _ : Fin k => G).map L
  have hLmeas : Measurable L := L.continuous_of_finiteDimensional.measurable
  haveI : IsProbabilityMeasure X := usersOutputJoint_probability R L hLmeas
  haveI : IsProbabilityMeasure N := (Measure.isProbabilityMeasure_map_iff hLmeas.aemeasurable).mpr inferInstance
  obtain ⟨C,hC,hN⟩ := usersGaussian_map_le_volume v hv L hL
  let B := C.toReal + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hCB : C ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hC]
    exact ENNReal.ofReal_le_ofReal (by dsimp [B]; linarith)
  have hN' : N ≤ ENNReal.ofReal B • volume := by
    apply hN.trans
    intro A
    simp only [Measure.smul_apply, smul_eq_mul]
    gcongr
  have hbound := additiveJoint_le_volume X N (ENNReal.ofReal B) ENNReal.ofReal_ne_top hN'
  have hP : usersOutputJoint (fun i => varianceSmoothedJoint (R i) v) L = additiveJoint X N := by
    exact usersOutputJoint_additive R G L
  refine ⟨B,hB,?_⟩
  rw [hP, additiveJoint_fst]
  have hconst : (X.fst.prod (volume : Measure (Fin s → ℝ))).withDensity (fun _ => ENNReal.ofReal B) =
      ENNReal.ofReal B • (X.fst.prod volume) := by
    rw [show (fun _ : (Fin k → Γ) × (Fin s → ℝ) => ENNReal.ofReal B) =
      ENNReal.ofReal B • (1 : ((Fin k → Γ) × (Fin s → ℝ)) → ℝ≥0∞) by ext; simp]
    exact (withDensity_smul _ (f := fun _ : (Fin k → Γ) × (Fin s → ℝ) => (1 : ℝ≥0∞))
      measurable_const).trans (by change ENNReal.ofReal B • (X.fst.prod (volume : Measure (Fin s → ℝ))).withDensity 1 = _; rw [withDensity_one])
  rw [hconst]
  exact hbound

open Lean in
run_cmd do
  for decl in #[``additiveJoint_fst, ``usersSmoothedOutput_joint_bound] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
