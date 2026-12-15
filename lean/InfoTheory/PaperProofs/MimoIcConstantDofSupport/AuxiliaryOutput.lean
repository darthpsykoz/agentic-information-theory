import InfoTheory.PaperProofs.MimoIcConstantDofSupport.Quantization
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Auxiliary output laws for the upper bound in Lemma 5. -/

open MeasureTheory ProbabilityTheory InformationTheory

namespace InfoTheory.PaperProofs.MimoIcConstantDof

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem klDiv_swap_prod (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] :
    klDiv (μ.map Prod.swap) (ρ.prod μ.fst) = klDiv μ (μ.fst.prod ρ) := by
  apply le_antisymm
  · simpa only [Measure.prod_swap] using klDiv_map_le μ (μ.fst.prod ρ) measurable_swap
  · have h := klDiv_map_le (μ.map Prod.swap) (ρ.prod μ.fst) measurable_swap
    rw [Measure.prod_swap, Measure.map_map measurable_swap measurable_swap,
      show (Prod.swap ∘ Prod.swap : X × Y → X × Y) = id from rfl, Measure.map_id] at h
    exact h

variable [StandardBorelSpace X]

/-- The cost of replacing the true output marginal by an auxiliary law is
exactly their relative entropy. Disintegrating the swapped joint law only
requires a standard Borel input space. The identity includes infinite costs. -/
theorem jointMutualInformation_add_klDiv_output (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] :
    jointMutualInformation μ + klDiv (μ.map Prod.snd) ρ =
      klDiv μ ((μ.map Prod.fst).prod ρ) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ.fst
  have h := klDiv_compProd_eq_add (μ.map Prod.swap).fst ρ
    (μ.map Prod.swap).condKernel (Kernel.const Y μ.fst)
  rw [Measure.disintegrate, Measure.compProd_const, Measure.compProd_const,
    Measure.fst_map_swap, klDiv_swap_prod, klDiv_swap_prod, add_comm] at h
  exact h.symm

/-- Any auxiliary output probability gives an upper bound on mutual
information in nats without a separate absolute continuity assumption. -/
theorem jointMutualInformation_le_klDiv_prod (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] :
    jointMutualInformation μ ≤ klDiv μ ((μ.map Prod.fst).prod ρ) := by
  rw [← jointMutualInformation_add_klDiv_output μ ρ]
  exact le_self_add

run_cmd do
  for result in #[``klDiv_swap_prod, ``jointMutualInformation_add_klDiv_output,
      ``jointMutualInformation_le_klDiv_prod] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
