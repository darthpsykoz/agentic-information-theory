import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! Conditional KL and the marginal lower bound for entropic transport. -/

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

section ConditionalDivergence

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace.CountableOrCountablyGenerated A B]
  (κ η : Kernel A B) [IsMarkovKernel κ] [IsMarkovKernel η]

private noncomputable def divergenceIntegrand (p : A × B) : ℝ≥0∞ :=
  ENNReal.ofReal (klFun ((κ.rnDeriv η p.1 p.2).toReal))

omit [IsMarkovKernel κ] [IsMarkovKernel η] in
private theorem measurable_divergenceIntegrand : Measurable (divergenceIntegrand κ η) := by
  exact ENNReal.measurable_ofReal.comp (measurable_klFun.comp
    (ENNReal.measurable_toReal.comp (Kernel.measurable_rnDeriv κ η)))

private theorem conditional_kl_formula (x : A) :
    klDiv (κ x) (η x) = if κ x ≪ η x then
      ∫⁻ y, divergenceIntegrand κ η (x, y) ∂η x else ∞ := by
  classical
  rw [klDiv_eq_lintegral_klFun]
  split_ifs with h
  · apply lintegral_congr_ae
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)] with y hy
    simp only [divergenceIntegrand, hy]
  · rfl

private theorem measurable_conditional_kl : Measurable (fun x => klDiv (κ x) (η x)) := by
  classical
  simp_rw [conditional_kl_formula κ η]
  exact Measurable.ite (Kernel.measurableSet_absolutelyContinuous κ η)
    ((measurable_divergenceIntegrand κ η).lintegral_kernel_prod_right' (κ := η)) measurable_const

/-- KL divergence between two joint laws with a common first marginal
is the mean of the conditional divergences, including the infinite case. -/
theorem klDiv_common_marginal_eq_lintegral
    (μ : Measure A) [IsFiniteMeasure μ] :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  classical
  by_cases h : μ ⊗ₘ κ ≪ μ ⊗ₘ η
  · have hac := Measure.absolutelyContinuous_compProd_right_iff.mp h
    have hrn : (μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) =ᵐ[μ ⊗ₘ η]
        fun p => κ.rnDeriv η p.1 p.2 := by
      have hself := Measure.ae_eq_compProd_of_ae_eq_fst η
        (Measure.measurable_rnDeriv μ μ) measurable_const (Measure.rnDeriv_self μ)
      filter_upwards [ProbabilityTheory.rnDeriv_measure_compProd μ μ κ η, hself] with p hp hmp
      rw [hp, hmp, one_mul]
    rw [klDiv_eq_lintegral_klFun_of_ac h]
    calc
      _ = ∫⁻ p, divergenceIntegrand κ η p ∂μ ⊗ₘ η := by
        apply lintegral_congr_ae
        filter_upwards [hrn] with p hp
        simp only [divergenceIntegrand, hp]
      _ = ∫⁻ x, ∫⁻ y, divergenceIntegrand κ η (x, y) ∂η x ∂μ :=
        Measure.lintegral_compProd (μ := μ) (κ := η) (measurable_divergenceIntegrand κ η)
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [hac] with x hx
        rw [conditional_kl_formula κ η x, ite_eq_left hx]
  · rw [klDiv_eq_lintegral_klFun, ite_eq_right h]
    symm
    apply lintegral_eq_top_of_measure_eq_top_ne_zero (measurable_conditional_kl κ η).aemeasurable
    intro hzero
    apply h
    apply Measure.absolutelyContinuous_compProd_right_iff.mpr
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hzero
    change klDiv (κ x) (η x) = ∞
    rw [conditional_kl_formula κ η x, ite_eq_right hx]

end ConditionalDivergence

section TransportBound

variable {X Y M : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace M]

/-- The entropic transport infimum with the given two marginals and the
reference transition kernel. -/
noncomputable def transportCost (μ : Measure X) (ν : Measure Y) (q : Kernel X Y) : ℝ≥0∞ :=
  ⨅ π : {ρ : Measure (X × Y) // IsProbabilityMeasure ρ ∧ ρ.fst = μ ∧ ρ.snd = ν},
    klDiv π.val (μ ⊗ₘ q)

/-- Marginal data processing gives the pointwise lower bound for the
bridge cost. -/
theorem klDiv_le_transportCost (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    (q : Kernel X Y) [IsMarkovKernel q] :
    klDiv ν (q ∘ₘ μ) ≤ transportCost μ ν q := by
  apply le_iInf
  intro π
  let _ : IsProbabilityMeasure π.val := π.property.1
  have h := klDiv_map_le π.val (μ ⊗ₘ q) measurable_snd
  change klDiv π.val.snd (μ ⊗ₘ q).snd ≤ klDiv π.val (μ ⊗ₘ q) at h
  rwa [π.property.2.2, Measure.snd_compProd] at h

/-- The first inequality in the affine-bridge block converse. Here
`px` and `py` are the conditional null marginals given the message,
and the alternative uses the same conditional input and the kernel `q`. -/
theorem klDiv_le_mean_transportCost [MeasurableSpace.CountableOrCountablyGenerated M Y]
    (pm : Measure M) [IsProbabilityMeasure pm]
    (px : Kernel M X) (py : Kernel M Y) (q : Kernel X Y)
    [IsMarkovKernel px] [IsMarkovKernel py] [IsMarkovKernel q] :
    klDiv (pm ⊗ₘ py) (pm ⊗ₘ (q ∘ₖ px)) ≤ ∫⁻ m, transportCost (px m) (py m) q ∂pm := by
  rw [klDiv_common_marginal_eq_lintegral]
  refine lintegral_mono fun m => ?_
  rw [Kernel.comp_apply]
  exact klDiv_le_transportCost (px m) (py m) q

end TransportBound

run_cmd do
  for result in #[``klDiv_common_marginal_eq_lintegral, ``transportCost,
      ``klDiv_le_transportCost, ``klDiv_le_mean_transportCost] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
