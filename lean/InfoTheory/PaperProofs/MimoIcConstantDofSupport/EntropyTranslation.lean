import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReferenceDensity
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnLayer
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Function.L2Space

/-! Translation and centering of finite-dimensional continuous laws. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal

/-- Translating a law translates its Lebesgue Radon–Nikodym density. -/
theorem translated_rnDeriv {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    (c : Fin n → ℝ) :
    (fun x => ((μ.map (fun y => y + c)).rnDeriv volume (x + c)).toReal) =ᵐ[volume]
      (fun x => (μ.rnDeriv volume x).toReal) := by
  have h := (measurableEmbedding_addRight c).rnDeriv_map μ (volume : Measure (Fin n → ℝ))
  rw [map_add_right_eq_self (volume : Measure (Fin n → ℝ)) c] at h
  exact h.mono fun x hx => congrArg ENNReal.toReal hx

/-- Lebesgue differential entropy is invariant under translation. -/
theorem translated_density_entropy {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    (c : Fin n → ℝ) :
    (∫ x, ((μ.map (fun y => y + c)).rnDeriv volume x).toReal *
      Real.log (((μ.map (fun y => y + c)).rnDeriv volume x).toReal) ∂volume) =
    ∫ x, (μ.rnDeriv volume x).toReal * Real.log ((μ.rnDeriv volume x).toReal) ∂volume := by
  let f := fun x => ((μ.map (fun y => y + c)).rnDeriv volume x).toReal *
    Real.log (((μ.map (fun y => y + c)).rnDeriv volume x).toReal)
  calc
    _ = ∫ x, f (x+c) ∂volume := by
      symm
      exact (measurePreserving_add_right (volume : Measure (Fin n → ℝ)) c).integral_comp
        (measurableEmbedding_addRight c) f
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [translated_rnDeriv μ c] with x hx
      simp only [f,hx]

/-- Translating a density preserves AJN's logarithmic integrability condition. -/
theorem translated_ajn_integrable {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    (c : Fin n → ℝ)
    (h : Integrable (fun x => (μ.rnDeriv volume x).toReal *
      Real.log (1 + (μ.rnDeriv volume x).toReal)) volume) :
    Integrable (fun x => ((μ.map (fun y => y + c)).rnDeriv volume x).toReal *
      Real.log (1 + ((μ.map (fun y => y + c)).rnDeriv volume x).toReal)) volume := by
  let f := fun x => ((μ.map (fun y => y + c)).rnDeriv volume x).toReal *
    Real.log (1 + ((μ.map (fun y => y + c)).rnDeriv volume x).toReal)
  apply ((measurePreserving_add_right (volume : Measure (Fin n → ℝ)) c).integrable_comp_emb
    (measurableEmbedding_addRight c)).mp
  apply h.congr
  filter_upwards [translated_rnDeriv μ c] with x hx
  simp only [Function.comp_apply, f,hx]

/-- Translation preserves absolute continuity with respect to Lebesgue measure. -/
theorem translated_ac {n : ℕ} (μ : Measure (Fin n → ℝ))
    (h : μ ≪ volume) (c : Fin n → ℝ) : μ.map (fun x => x + c) ≪ volume := by
  have hh := (measurableEmbedding_addRight c).absolutelyContinuous_map h
  simpa only [map_add_right_eq_self] using hh

/-- Translating a probability with finite second moment preserves the moment. -/
theorem translated_second_moment {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (c : Fin n → ℝ) (h : Integrable (fun x => ‖x‖^2) μ) :
    Integrable (fun x => ‖x‖^2) (μ.map (fun x => x+c)) := by
  have h2 : MemLp (fun x : Fin n → ℝ => x) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 h
  have hs : MemLp (fun x : Fin n → ℝ => x+c) 2 μ := h2.add (memLp_const c)
  have hsq := (memLp_two_iff_integrable_sq_norm (by fun_prop)).1 hs
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).2 hsq

/-- Centering by the mean yields zero mean when the second moment is finite. -/
theorem centered_mean_zero {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (h : Integrable (fun x => ‖x‖^2) μ) :
    (∫ x, x ∂μ.map (fun y => y + -(∫ z, z ∂μ))) = 0 := by
  have h2 : MemLp (fun x : Fin n → ℝ => x) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 h
  have hi : Integrable (fun x : Fin n → ℝ => x) μ :=
    memLp_one_iff_integrable.mp (h2.mono_exponent (by norm_num))
  rw [integral_map (by fun_prop) (by fun_prop), integral_add hi (integrable_const _), integral_const]
  simp

/-- AJN admissibility is preserved by translation. -/
theorem ajn_admissible_translate {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (h : AjnAdmissible μ) (c : Fin n → ℝ) : AjnAdmissible (μ.map (fun x => x+c)) := by
  exact ⟨translated_ac μ h.1 c, translated_ajn_integrable μ c h.2.1,
    translated_second_moment μ c h.2.2⟩

/-- An admissible probability law can be centered without altering its entropy. -/
theorem ajn_center_law {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (h : AjnAdmissible μ) :
    let ν := μ.map (fun x => x + -(∫ z, z ∂μ))
    AjnCenteredAdmissible ν ∧ ajnDifferentialEntropy ν = ajnDifferentialEntropy μ := by
  dsimp only
  refine ⟨⟨ajn_admissible_translate μ h _, centered_mean_zero μ h.2.2⟩, ?_⟩
  unfold ajnDifferentialEntropy ajnDensity
  rw [translated_density_entropy]

/-- Linear images of products of translated laws are translated linear images. -/
theorem translated_pi_linear {k r s : ℕ}
    (μ : Fin k → Measure (Fin r → ℝ)) [∀ i, IsProbabilityMeasure (μ i)] (c : Fin k → Fin r → ℝ)
    (L : (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ)) (hL : Measurable L) :
    (Measure.pi (fun i => (μ i).map (fun x => x+c i))).map L =
      ((Measure.pi μ).map L).map (fun y => y + L c) := by
  have ht : Measurable (fun x : Fin k → Fin r → ℝ => x+c) := by fun_prop
  haveI (i : Fin k) : IsProbabilityMeasure ((μ i).map (fun x => x+c i)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable (fun x : Fin r → ℝ => x+c i)).aemeasurable).mpr inferInstance
  rw [← Measure.pi_map_pi (f := fun i x => x+c i) (fun i => (by fun_prop : Measurable (fun x : Fin r → ℝ => x+c i)).aemeasurable)]
  change ((Measure.pi μ).map (fun x => x+c)).map L = _
  rw [Measure.map_map hL ht, Measure.map_map (by fun_prop) hL]
  congr 1
  funext x
  exact L.map_add x c

open Lean in
run_cmd do
  for decl in #[``translated_rnDeriv, ``translated_density_entropy, ``translated_ajn_integrable, ``translated_ac, ``translated_second_moment, ``centered_mean_zero, ``ajn_admissible_translate, ``ajn_center_law, ``translated_pi_linear] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
