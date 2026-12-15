import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic

/-! A finite divergence bound from an integrable log-density majorant. -/

open MeasureTheory InformationTheory Filter Set Real
open scoped ENNReal

namespace InfoTheory.PaperProofs.MimoIcConstantDof

theorem klDiv_le_density_majorant {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (g : X → ℝ)
    (hg : Integrable g μ)
    (h : μ ≤ ν.withDensity (fun x => ENNReal.ofReal (exp (g x)))) :
    klDiv μ ν ≤ ENNReal.ofReal (∫ x, g x ∂μ) := by
  have hac : μ ≪ ν := (Measure.absolutelyContinuous_of_le h).trans
    (withDensity_absolutelyContinuous _ _)
  have hle : μ.rnDeriv ν ≤ᵐ[ν] fun x => ENNReal.ofReal (exp (g x)) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν)
      fun s hs _ => ?_
    apply (Measure.setLIntegral_rnDeriv_le s).trans
    simpa only [withDensity_apply _ hs] using h s
  have hreal : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ exp (g x) := by
    filter_upwards [hle] with x hx
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq
      (ENNReal.toReal_ofReal (exp_pos _).le)
  have hlog : llr μ ν ≤ᵐ[μ] g := by
    filter_upwards [hac.ae_le hreal, Measure.rnDeriv_pos hac,
      hac.ae_le (Measure.rnDeriv_ne_top μ ν)] with x hx hp ht
    exact (log_le_log (ENNReal.toReal_pos hp.ne' ht) hx).trans_eq (log_exp _)
  have hi : Integrable (llr μ ν) μ := by
    apply (integrable_klFun_rnDeriv_iff hac).mp
    have hm : Integrable (fun x => (μ.rnDeriv ν x).toReal * g x) ν :=
      (integrable_rnDeriv_smul_iff hac).mpr hg
    apply (hm.add (integrable_const 1)).mono' (measurable_klFun.comp (μ.measurable_rnDeriv ν).ennreal_toReal).aestronglyMeasurable
    filter_upwards [hreal] with x hx
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg), klFun_apply]
    simp only [Pi.add_apply]
    have hr := ENNReal.toReal_nonneg (a := μ.rnDeriv ν x)
    rcases hr.eq_or_lt with hz|hz
    · simp [← hz]
    · have hh := (log_le_log hz hx).trans_eq (log_exp _)
      linarith only [mul_le_mul_of_nonneg_left hh hr, hr]
  rw [klDiv_of_ac_of_integrable hac hi]
  simp only [probReal_univ, add_sub_cancel_right]
  exact ENNReal.ofReal_le_ofReal (integral_mono_ae hi hg hlog)


run_cmd do
  for result in #[``klDiv_le_density_majorant] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
