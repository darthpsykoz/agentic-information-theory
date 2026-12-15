import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DigitSeparation
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LocalDimension

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- The scalar law embedded isometrically in one real coordinate. -/
def scalarVectorLaw (μ : Measure ℝ) : Measure (Fin 1 → ℝ) :=
  μ.map (fun x (_ : Fin 1) => x)

/-- CITED: Feng and Hu, *Dimension Theory of Iterated Function Systems*,
Communications on Pure and Applied Mathematics 62 (2009), Theorem 2.8,
Eq. (2.6), and Definition 2.9; author version arXiv:1002.2036v1.
This is its Bernoulli homothety specialization, with coinciding translations
allowed. Exact dimensionality is stated in the repository's real-vector model.
The source uses closed balls, whose limiting exponent is unchanged by replacing
them with open balls. This premise does not assert the value of the dimension. -/
def FengHuScalar (α : Type) [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nonempty α] : Prop :=
  ∀ (p : Measure α) [IsProbabilityMeasure p] (ρ : ℝ), ρ ∈ Ioo (0 : ℝ) 1 →
    ∀ digit : α → ℝ, ∃ β : ℝ,
      IsExactDimensional (scalarVectorLaw (digitLaw p ρ digit)) β

/-- The scalar coding series is a measurable map and pushes the i.i.d. law
forward to a probability measure. -/
theorem digitLaw_probability {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nonempty α] (p : Measure α) [IsProbabilityMeasure p]
    (ρ : ℝ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (digit : α → ℝ) :
    IsProbabilityMeasure (digitLaw p ρ digit) := by
  classical
  have hs (u : ℕ → α) : Summable (fun n : ℕ => ρ^n * digit (u n)) := by
    apply ((summable_geometric_of_lt_one hρ.1.le hρ.2).mul_right ‖digit‖).of_norm_bounded
    intro n
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hρ.1.le _)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm digit _) (pow_nonneg hρ.1.le _)
  have hm : Measurable (fun u : ℕ → α => ∑' n : ℕ, ρ^n * digit (u n)) := by
    refine measurable_of_tendsto_metrizable (f := fun n u => ∑ k ∈ Finset.range n, ρ^k * digit (u k)) ?_ ?_
    · intro n
      exact Finset.measurable_sum _ (fun k _ => measurable_const.mul ((measurable_of_finite digit).comp (measurable_pi_apply k)))
    · apply tendsto_pi_nhds.mpr
      intro u
      exact (hs u).hasSum.tendsto_sum_nat
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Remaining measure-theoretic bridge: for a probability on the line,
the common local dimension equals its lower Hausdorff dimension. This is a
separate explicit hypothesis, not part of the Feng–Hu 2.8 premise. -/
def ScalarExactHausdorffBridge : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (β : ℝ),
    IsExactDimensional (scalarVectorLaw μ) β → lowerHausdorffDim μ = ENNReal.ofReal β

theorem scalar_digit_exact_of_hausdorff {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nonempty α] (fenghu : FengHuScalar α)
    (bridge : ScalarExactHausdorffBridge) (p : Measure α) [IsProbabilityMeasure p]
    (ρ : ℝ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (digit : α → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hd : lowerHausdorffDim (digitLaw p ρ digit) = ENNReal.ofReal t) :
    IsExactDimensional (scalarVectorLaw (digitLaw p ρ digit)) t := by
  obtain ⟨β,hexact⟩ := fenghu p ρ hρ digit
  letI : IsProbabilityMeasure (digitLaw p ρ digit) := digitLaw_probability p ρ hρ digit
  have hm : Measurable (fun x : ℝ => fun _ : Fin 1 => x) := by fun_prop
  haveI : IsProbabilityMeasure (scalarVectorLaw (digitLaw p ρ digit)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hb : 0 ≤ β := exactDimension_nonneg hexact
  have hval : ENNReal.ofReal β = ENNReal.ofReal t := (bridge _ β hexact).symm.trans hd
  have heq : β = t := (ENNReal.ofReal_eq_ofReal_iff hb ht).mp hval
  simpa [← heq] using hexact

open Lean in
run_cmd do
  for decl in #[``digitLaw_probability, ``scalar_digit_exact_of_hausdorff] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
