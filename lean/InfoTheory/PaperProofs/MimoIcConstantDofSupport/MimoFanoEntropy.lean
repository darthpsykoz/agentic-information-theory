import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoOperationalEntropy

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-- The operational mutual information is finite, including zero-dimensional blocks. -/
theorem mimoMessageObservation_information_ne_top {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K) :
    jointMutualInformation (mimoMessageObservation code H j) ≠ ⊤ := by
  let T := (mimoMessageObservation code H j).map (Prod.map id (fun y t => mimoOutputReal (y t)))
  let Q := Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin (mimoQuadratureCount N) → ℝ) 1)
  have hme : Measurable (Prod.map id (fun y t => mimoOutputReal (y t)) :
      Fin (code.messages j) × (Fin n → Fin N → ℂ) →
      Fin (code.messages j) × (Fin n → Fin (mimoQuadratureCount N) → ℝ)) := by
    unfold mimoOutputReal; fun_prop
  haveI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hme.aemeasurable).mpr inferInstance
  have hv : (1/2 : ℝ≥0) ≠ 0 := by norm_num
  have hfin := smoothedBlockJoint_conditionalKL_ne_top (mimoMessageCleanJoint code H j) (1/2) hv
    (mimoMessageCleanJoint_moments code H j)
  have he : T = smoothedBlockJoint (mimoMessageCleanJoint code H j) (1/2) :=
    mimoMessageObservation_real_eq_smoothed code H j
  have hle := jointMutualInformation_le_klDiv_prod T Q
  change jointMutualInformation T ≤ conditionalReferenceKL T Q at hle
  rw [mimoMessageObservation_information_eq_real]
  intro ht
  have ht' : jointMutualInformation T = ⊤ := ht
  rw [he] at hle
  rw [he] at ht'
  exact hfin (top_le_iff.mp (ht' ▸ hle))

/-- Per-user operational Fano bound, with the output power estimate and the
actual independent interference-plus-noise entropy. -/
theorem mimo_fano_interference_entropy {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K)
    {P : ℝ} (hP : 1 ≤ P) (hcode : code.RespectsPower P) :
    (1 - code.averageError H) * Real.log (code.messages j) - Real.log 2 ≤
      (n : ℝ) * ((N : ℝ) * Real.log P + (N : ℝ) * Real.log (2*Real.pi) +
        mimoReceiverGain H j + (mimoQuadratureCount N : ℝ)/2) -
      canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin (mimoQuadratureCount N) → ℝ))))
        (mimoNoisyInterferenceLaw code H j) := by
  let x := (1 - code.averageError H) * Real.log (code.messages j) - Real.log 2
  have h := mimo_fano code H j
  have hfin := mimoMessageObservation_information_ne_top code H j
  have hf : x ≤ (jointMutualInformation (mimoMessageObservation code H j)).toReal := by
    by_cases hx : 0 ≤ x
    · have hh := ENNReal.toReal_mono hfin h
      simpa [x, ENNReal.toReal_ofReal hx] using hh
    · exact (le_of_not_ge hx).trans ENNReal.toReal_nonneg
  rw [mimoMessageObservation_interference_entropy] at hf
  exact hf.trans (sub_le_sub_right (mimoReceiverOutputEntropy_le code H j hP hcode) _)

open Lean in
run_cmd do
  for decl in #[``mimoMessageObservation_information_ne_top, ``mimo_fano_interference_entropy] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
