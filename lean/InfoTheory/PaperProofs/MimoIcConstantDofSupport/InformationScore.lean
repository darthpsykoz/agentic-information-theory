import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory InformationTheory Set
open scoped ENNReal

/-- The singular case of the information-score construction. -/
theorem exists_information_score_of_not_ac {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (r : ℝ) (h : ¬ P ≪ Q) :
    ∃ f : X → ℝ, Measurable f ∧ Integrable f P ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂Q) ≤ 1 ∧ r < ∫ x, f x ∂P := by
  classical
  have hh : ∃ s : Set X, Q s = 0 ∧ P s ≠ 0 := by
    by_contra hc
    apply h
    intro s hQ
    by_contra hP
    exact hc ⟨s,hQ,hP⟩
  obtain ⟨u,hu,hP⟩ := hh
  let s := toMeasurable Q u
  have hsm : MeasurableSet s := measurableSet_toMeasurable Q u
  have hQ : Q s = 0 := by simpa [s, hu] using measure_toMeasurable Q u
  have hsP : P s ≠ 0 := by
    intro hz
    have := measure_mono (subset_toMeasurable Q u) (μ := P)
    rw [hz] at this
    exact hP (nonpos_iff_eq_zero.mp this)
  have hpos : 0 < P.real s := ENNReal.toReal_pos hsP (measure_ne_top P s)
  let c : ℝ := (max r 0 + 1) / P.real s
  let f : X → ℝ := s.indicator (fun _ => c)
  refine ⟨f, measurable_const.indicator hsm, (integrable_const c).indicator hsm, ?_, ?_⟩
  · have hae : ∀ᵐ x ∂Q, x ∉ s := by
      apply ae_iff.mpr
      simpa using hQ
    have heq : (fun x => ENNReal.ofReal (Real.exp (f x))) =ᵐ[Q] fun _ => 1 := by
      filter_upwards [hae] with x hx
      simp [f, Set.indicator_of_notMem hx]
    rw [lintegral_congr_ae heq]
    simp
  · rw [show f = s.indicator (fun _ => c) from rfl, integral_indicator_const c hsm]
    simp only [smul_eq_mul]
    dsimp [c]
    have hr : r < max r 0 + 1 := by have := le_max_left r 0; linarith
    rwa [mul_div_cancel₀ _ (ne_of_gt hpos)]

open Lean in
run_cmd do
  for decl in #[``exists_information_score_of_not_ac] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
