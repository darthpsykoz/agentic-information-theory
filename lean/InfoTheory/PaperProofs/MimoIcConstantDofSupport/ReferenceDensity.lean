import InfoTheory.PaperProofs.MimoIcConstantDofSupport.StandardGaussianChannel
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DensityMajorant
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Identification of a reference entropy with Lebesgue density entropy. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real
open scoped ENNReal

/-- A finite reference KL and integrable reference cost identify the density entropy. -/
theorem reference_density_entropy {X : Type*} [MeasurableSpace X]
    (η : Measure X) [SigmaFinite η] (g q : X → ℝ)
    (hg : Measurable g) (hq : Measurable q) (hg0 : ∀ x, 0 ≤ g x)
    (hq0 : ∀ x, 0 < q x)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ = η.withDensity (fun x => ENNReal.ofReal (g x)))
    (hν : ν = η.withDensity (fun x => ENNReal.ofReal (q x)))
    (hfinite : klDiv μ ν ≠ ⊤) (hcost : Integrable (fun x => - Real.log (q x)) μ) :
    Integrable (fun x => g x * Real.log (g x)) η ∧
    -(∫ x, g x * Real.log (g x) ∂η) =
      (∫ x, -Real.log (q x) ∂μ) - (klDiv μ ν).toReal := by
  have hμη : μ ≪ η := hμ ▸ withDensity_absolutelyContinuous η _
  have hην : η ≪ ν := by
    rw [hν]
    exact withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp hq).aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hq0 x)).ne')
  have hμν := hμη.trans hην
  have hgi : Integrable (llr μ ν) μ := (klDiv_ne_top_iff.mp hfinite).2
  have hr : llr μ ν =ᵐ[μ] fun x => Real.log (g x) - Real.log (q x) := by
    filter_upwards [hμη.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := η) hμν),
      hμη.ae_le (hμ ▸ Measure.rnDeriv_withDensity η (ENNReal.measurable_ofReal.comp hg)),
      hμη.ae_le (hν ▸ Measure.rnDeriv_withDensity η (ENNReal.measurable_ofReal.comp hq)),
      Measure.rnDeriv_pos hμη] with x hx hfx hqx hgpos
    change μ.rnDeriv ν x * ν.rnDeriv η x = μ.rnDeriv η x at hx
    rw [hfx,hqx] at hx
    have hgp : 0 < g x := by rw [hfx] at hgpos; simp only [Function.comp_apply, ENNReal.ofReal_pos] at hgpos; exact hgpos
    have ht := congrArg ENNReal.toReal hx
    simp only [Function.comp_apply] at ht
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg0 x), ENNReal.toReal_ofReal (hq0 x).le] at ht
    rw [llr, (eq_div_iff (hq0 x).ne').2 ht, Real.log_div hgp.ne' (hq0 x).ne']
  have hlog : Integrable (fun x => Real.log (g x)) μ := by
    have hh := (hgi.congr hr).sub hcost
    convert hh using 1 <;> ext x <;> simp only [Pi.sub_apply, Pi.neg_apply] <;> ring
  have hm : Integrable (fun x => g x * Real.log (g x)) η := by
    rw [hμ, integrable_withDensity_iff_integrable_smul' (show Measurable (fun x => ENNReal.ofReal (g x)) from ENNReal.measurable_ofReal.comp hg)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at hlog
    simpa [ENNReal.toReal_ofReal (hg0 _), smul_eq_mul] using hlog
  refine ⟨hm, ?_⟩
  have hkl := toReal_klDiv_of_measure_eq hμν (by simp)
  have hi : (∫ x, Real.log (g x) ∂μ) = ∫ x, g x * Real.log (g x) ∂η := by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul (show Measurable (fun x => ENNReal.ofReal (g x)) from ENNReal.measurable_ofReal.comp hg)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    simp [ENNReal.toReal_ofReal (hg0 _), smul_eq_mul]
  rw [integral_congr_ae hr] at hkl
  have hqlog : Integrable (fun x => Real.log (q x)) μ := by
    convert hcost.neg using 1 <;> ext x <;> simp
  rw [integral_sub hlog hqlog, hi] at hkl
  have hneg : (∫ x, -Real.log (q x) ∂μ) = -(∫ x, Real.log (q x) ∂μ) := integral_neg _
  linarith

/-- A bounded density has a quantitative reference KL bound in terms of cross-entropy. -/
theorem bounded_density_reference_kl {X : Type*} [MeasurableSpace X]
    (η : Measure X) [SigmaFinite η] (g q : X → ℝ)
    (hg : Measurable g) (hq : Measurable q) (hg0 : ∀ x, 0 ≤ g x)
    (hq0 : ∀ x, 0 < q x) (B : ℝ) (hB : 0 < B) (hbound : ∀ x, g x ≤ B)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ = η.withDensity (fun x => ENNReal.ofReal (g x)))
    (hν : ν = η.withDensity (fun x => ENNReal.ofReal (q x)))
    (hcost : Integrable (fun x => - Real.log (q x)) μ) :
    klDiv μ ν ≤ ENNReal.ofReal (Real.log B + ∫ x, - Real.log (q x) ∂μ) := by
  let c : X → ℝ := fun x => Real.log B + -Real.log (q x)
  have hc : Integrable c μ := (integrable_const _).add hcost
  have hcm : Measurable c := measurable_const.add hq.log.neg
  have hdom : μ ≤ ν.withDensity (fun x => ENNReal.ofReal (Real.exp (c x))) := by
    rw [hμ, hν, ← withDensity_mul η
      (show Measurable (fun x => ENNReal.ofReal (q x)) from ENNReal.measurable_ofReal.comp hq)
      (show Measurable (fun x => ENNReal.ofReal (Real.exp (c x))) from ENNReal.measurable_ofReal.comp hcm.exp)]
    apply withDensity_mono
    filter_upwards [] with x
    change ENNReal.ofReal (g x) ≤ ENNReal.ofReal (q x) * ENNReal.ofReal (Real.exp (c x))
    rw [← ENNReal.ofReal_mul (hq0 x).le]
    apply ENNReal.ofReal_le_ofReal
    dsimp [c]
    rw [← sub_eq_add_neg, Real.exp_sub, Real.exp_log hB, Real.exp_log (hq0 x)]
    have : q x * (B / q x) = B := by field_simp [(hq0 x).ne']
    rw [this]
    exact hbound x
  have h := klDiv_le_density_majorant μ ν c hc hdom
  have hi : (∫ x, c x ∂μ) = Real.log B + ∫ x, -Real.log (q x) ∂μ := by
    rw [integral_add (integrable_const _) hcost, integral_const]
    simp
  rwa [hi] at h

/-- The standard product Gaussian's negative log density is its quadratic cost. -/
theorem standard_vector_gaussian_log_density {n : ℕ} (x : Fin n → ℝ) :
    -Real.log (vectorGaussianPDF (0 : Fin n → ℝ) 1 x) =
      ∑ i, ((1/2 : ℝ) * Real.log (2 * Real.pi) + (x i)^2 / 2) := by
  have hscalar (t : ℝ) : -Real.log (gaussianPDFReal 0 1 t) =
      (1/2 : ℝ) * Real.log (2 * Real.pi) + t^2 / 2 := by
    rw [gaussianPDFReal_def, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
    norm_num
    ring
  unfold vectorGaussianPDF
  simp only [Pi.zero_apply]
  rw [Real.log_prod (fun i _ => (gaussianPDFReal_pos 0 1 (x i) (by norm_num)).ne')]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => hscalar (x i))

/-- Quadratic moments imply integrability of standard Gaussian cross-entropy. -/
theorem standard_vector_gaussian_cost_integrable {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (hmom : ∀ i, Integrable (fun x => (x i)^2) μ) :
    Integrable (fun x => -Real.log (vectorGaussianPDF (0 : Fin n → ℝ) 1 x)) μ := by
  simp_rw [standard_vector_gaussian_log_density]
  exact integrable_finsetSum _ (fun i _ => (integrable_const _).add ((hmom i).div_const _))

/-- Bounded Lebesgue density and finite second moments give finite Gaussian KL
and identify its reference entropy with differential entropy. -/
theorem bounded_density_gaussian_entropy {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (B : ℝ) (hB : 0 < B)
    (hbound : ∀ x, g x ≤ B) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (hmom : ∀ i, Integrable (fun x => (x i)^2) μ) :
    klDiv μ (vectorGaussian (0 : Fin n → ℝ) 1) ≠ ⊤ ∧
    Integrable (fun x => g x * Real.log (g x)) volume ∧
    -(∫ x, g x * Real.log (g x) ∂volume) =
      (∫ x, -Real.log (vectorGaussianPDF (0 : Fin n → ℝ) 1 x) ∂μ) -
        (klDiv μ (vectorGaussian (0 : Fin n → ℝ) 1)).toReal := by
  let q := vectorGaussianPDF (0 : Fin n → ℝ) 1
  have hq : Measurable q := by
    unfold q vectorGaussianPDF
    exact Finset.measurable_prod _ (fun i _ => (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i))
  have hq0 : ∀ x, 0 < q x := by
    intro x
    unfold q vectorGaussianPDF
    exact Finset.prod_pos (fun i _ => gaussianPDFReal_pos _ _ _ (by norm_num))
  have hcost : Integrable (fun x => -Real.log (q x)) μ := standard_vector_gaussian_cost_integrable μ hmom
  have hv : vectorGaussian (0 : Fin n → ℝ) 1 = volume.withDensity (fun x => ENNReal.ofReal (q x)) :=
    vectorGaussian_eq_withDensity _ (by norm_num)
  have hkl := bounded_density_reference_kl volume g q hg hq hg0 hq0 B hB hbound μ
    (vectorGaussian (0 : Fin n → ℝ) 1) hμ hv hcost
  have hfin : klDiv μ (vectorGaussian (0 : Fin n → ℝ) 1) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  exact ⟨hfin, reference_density_entropy volume g q hg hq hg0 hq0 μ _ hμ hv hfin hcost⟩

open Lean in
run_cmd do
  for decl in #[``reference_density_entropy, ``bounded_density_reference_kl, ``standard_vector_gaussian_log_density, ``standard_vector_gaussian_cost_integrable, ``bounded_density_gaussian_entropy] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
