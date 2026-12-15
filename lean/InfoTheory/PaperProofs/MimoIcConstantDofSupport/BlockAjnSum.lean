import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockReceiver

/-! Summation of conditional per-time inequalities over finite blocks. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal NNReal ProbabilityTheory

/-- A uniform per-time conditional entropy inequality telescopes to the actual
block laws when each block has finite conditional reference KL. -/
theorem sum_conditional_block_layers {k j n r s : ℕ} {Γ Δ : Type*}
    [MeasurableSpace Γ] [MeasurableSpace Δ]
    (P : Fin k → Measure (Γ × (Fin n → Fin r → ℝ)))
    (T : Fin j → Measure (Δ × (Fin n → Fin s → ℝ)))
    [∀ i, IsProbabilityMeasure (P i)] [∀ j, IsProbabilityMeasure (T j)]
    (d : Fin k → ℝ) (c : Fin j → ℝ) (C : ℝ)
    (hPi : ∀ i t, Integrable (fun z => -Real.log (vectorGaussianPDF (0 : Fin r → ℝ) 1 (z.2 t))) (P i))
    (hTi : ∀ j t, Integrable (fun z => -Real.log (vectorGaussianPDF (0 : Fin s → ℝ) 1 (z.2 t))) (T j))
    (hPk : ∀ i, conditionalReferenceKL (P i) (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) 1)) ≠ ⊤)
    (hTk : ∀ j, conditionalReferenceKL (T j) (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin s → ℝ) 1)) ≠ ⊤)
    (hstep : ∀ t : Fin n,
      (∑ i, d i * conditionalReferenceEntropy (blockPastJoint (P i) t)
        (vectorGaussian (0 : Fin r → ℝ) 1) (fun x => -Real.log (vectorGaussianPDF (0 : Fin r → ℝ) 1 x))) ≤
      C + ∑ j, c j * conditionalReferenceEntropy (blockPastJoint (T j) t)
        (vectorGaussian (0 : Fin s → ℝ) 1) (fun x => -Real.log (vectorGaussianPDF (0 : Fin s → ℝ) 1 x))) :
    (∑ i, d i * conditionalReferenceEntropy (P i)
      (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) 1))
      (blockReferenceCost (fun x => -Real.log (vectorGaussianPDF (0 : Fin r → ℝ) 1 x)))) ≤
      (n : ℝ) * C + ∑ j, c j * conditionalReferenceEntropy (T j)
      (Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin s → ℝ) 1))
      (blockReferenceCost (fun x => -Real.log (vectorGaussianPDF (0 : Fin s → ℝ) 1 x))) := by
  have hmi : Measurable (fun x : Fin r → ℝ => -Real.log (vectorGaussianPDF (0 : Fin r → ℝ) 1 x)) := by
    unfold vectorGaussianPDF; fun_prop
  have hmo : Measurable (fun x : Fin s → ℝ => -Real.log (vectorGaussianPDF (0 : Fin s → ℝ) 1 x)) := by
    unfold vectorGaussianPDF; fun_prop
  simp_rw [fun i => conditional_block_chain n (P i) _ _ hmi (hPi i) (hPk i),
    fun j => conditional_block_chain n (T j) _ _ hmo (hTi j) (hTk j),
    Finset.mul_sum]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hstep t)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hh
  conv at hh =>
    lhs
    rw [Finset.sum_comm]
  conv at hh =>
    rhs
    arg 2
    rw [Finset.sum_comm]
  exact hh

open Lean in
run_cmd do
  for decl in #[``sum_conditional_block_layers] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
