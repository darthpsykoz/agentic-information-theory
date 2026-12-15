import InfoTheory.PaperProofs.MimoIcConstantDofSupport.VectorDigitLaw

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Filter
open scoped Classical

/-- A finite-alphabet contractive series has compact word range. -/
theorem digitSeries_compact_range {α : Type} [Fintype α] {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (digit : α → Fin n → ℝ) :
    IsCompact (Set.range (digitSeries ρ digit)) := by
  letI : TopologicalSpace α := ⊥
  letI : DiscreteTopology α := ⟨rfl⟩
  have hc : Continuous (digitSeries ρ digit) := by
    apply continuous_pi
    intro i
    unfold digitSeries
    refine continuous_tsum (u := fun q : ℕ => ρ^q * ‖digit‖) ?_ ?_ ?_
    · intro q
      exact continuous_const.mul ((continuous_of_discreteTopology : Continuous (fun a : α => digit a i)).comp (continuous_apply q))
    · exact (summable_geometric_of_lt_one hρ.1.le hρ.2).mul_right _
    · intro q w
      rw [norm_mul,Real.norm_of_nonneg (pow_nonneg hρ.1.le _)]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (digit (w q)) i).trans (norm_le_pi_norm digit _)) (pow_nonneg hρ.1.le _)
  exact isCompact_range hc

/-- The series law almost surely admits an actual alphabet-valued digit word. -/
theorem vectorDigitLaw_words_of_mem {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} (p : Measure α) [IsProbabilityMeasure p]
    (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (digit : α → Fin n → ℝ)
    (A : Finset (Fin n → ℝ)) (hA : ∀ z, digit z ∈ A) :
    ∀ᵐ x ∂vectorDigitLaw p ρ digit, ∃ w : ℕ → ↥A, x = digitSeries ρ Subtype.val w := by
  have hr := ae_map_mem_range (μ := Measure.infinitePi (fun _ : ℕ => p)) (digitSeries_compact_range ρ hρ digit).isClosed.measurableSet
    (vectorDigitSeries_measurable ρ hρ digit).aemeasurable
  change ∀ᵐ x ∂vectorDigitLaw p ρ digit, x ∈ Set.range (digitSeries ρ digit) at hr
  filter_upwards [hr] with x hx
  obtain ⟨w,rfl⟩ := hx
  exact ⟨fun q => ⟨digit (w q),hA (w q)⟩,rfl⟩


open Lean in
run_cmd do
  for decl in #[``digitSeries_compact_range, ``vectorDigitLaw_words_of_mem] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
