import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReferenceDensity
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DependentGaussianEntropy

/-! Maximum entropy bounds from a scaled Gaussian reference. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped ENNReal NNReal ProbabilityTheory

/-- Negative log density of a variance-P standard-coordinate Gaussian. -/
theorem scaled_vector_gaussian_log_density {d : ℕ} (P : ℝ) (hP : 0 < P)
    (x : Fin d → ℝ) :
    -Real.log (vectorGaussianPDF (0 : Fin d → ℝ) (⟨P,hP.le⟩ : ℝ≥0) x) =
      ∑ i, ((1/2 : ℝ) * Real.log (2 * Real.pi * P) + (x i)^2 / (2*P)) := by
  have hscalar (t : ℝ) : -Real.log (gaussianPDFReal 0 (⟨P,hP.le⟩ : ℝ≥0) t) =
      (1/2 : ℝ) * Real.log (2 * Real.pi * P) + t^2 / (2*P) := by
    change -Real.log ((Real.sqrt (2 * Real.pi * P))⁻¹ * Real.exp (-(t-0)^2/(2*P))) = _
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
    simp only [NNReal.coe_mk, sub_zero]
    ring
  unfold vectorGaussianPDF
  simp only [Pi.zero_apply]
  have hp (i : Fin d) : gaussianPDFReal 0 (⟨P,hP.le⟩ : ℝ≥0) (x i) ≠ 0 :=
    (gaussianPDFReal_pos _ _ _ (ne_of_gt (show (0 : ℝ≥0) < (⟨P,hP.le⟩ : ℝ≥0) from hP))).ne'
  rw [Real.log_prod (fun i _ => hp i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => hscalar (x i))

/-- A bounded Lebesgue probability density with quadratic energy at most B P
has entropy at most `(d/2) log P` plus a constant depending on B and d. -/
theorem bounded_density_scaled_gaussian_entropy {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (g : (Fin d → ℝ) → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (b : ℝ) (hb : 0 < b) (hgb : ∀ x, g x ≤ b)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (P B : ℝ) (hP : 1 ≤ P) (hB : 0 ≤ B)
    (hmom : ∀ i, Integrable (fun x => (x i)^2) μ)
    (henergy : (∫ x, ∑ i, (x i)^2 ∂μ) ≤ B * P) :
    -(∫ x, g x * Real.log (g x) ∂volume) ≤
      ((d : ℝ)/2) * Real.log P + ((d : ℝ)/2) * Real.log (2*Real.pi) + B/2 := by
  have hP0 : 0 < P := by linarith
  let v : ℝ≥0 := (⟨P,hP0.le⟩ : ℝ≥0)
  let Q := vectorGaussian (0 : Fin d → ℝ) v
  let q := vectorGaussianPDF (0 : Fin d → ℝ) v
  have hq : Measurable q := by unfold q vectorGaussianPDF; fun_prop
  have hq0 (x : Fin d → ℝ) : 0 < q x := by
    unfold q vectorGaussianPDF
    exact Finset.prod_pos (fun i _ => gaussianPDFReal_pos _ _ _ (ne_of_gt (show (0 : ℝ≥0) < v from hP0)))
  have hQ : Q = volume.withDensity (fun x => ENNReal.ofReal (q x)) :=
    vectorGaussian_eq_withDensity _ (ne_of_gt (show (0 : ℝ≥0) < v from hP0))
  have hcost : Integrable (fun x => -Real.log (q x)) μ := by
    change Integrable (fun x => -Real.log (vectorGaussianPDF (0 : Fin d → ℝ) (⟨P,hP0.le⟩ : ℝ≥0) x)) μ
    simp_rw [scaled_vector_gaussian_log_density P hP0]
    exact integrable_finsetSum _ (fun i _ => (integrable_const _).add ((hmom i).div_const _))
  have hk := bounded_density_reference_kl volume g q hg hq hg0 hq0 b hb hgb μ Q hμ hQ hcost
  have hfin : klDiv μ Q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk
  have he := (reference_density_entropy volume g q hg hq hg0 hq0 μ Q hμ hQ hfin hcost).2
  rw [he]
  have hsquares : Integrable (fun x => ∑ i, (x i)^2) μ := integrable_finsetSum _ (fun i _ => hmom i)
  have hform : (∫ x, -Real.log (q x) ∂μ) =
      (d : ℝ) * ((1/2 : ℝ) * Real.log (2*Real.pi*P)) +
        (∫ x, ∑ i, (x i)^2 ∂μ) / (2*P) := by
    simp_rw [show ∀ x, -Real.log (q x) = ∑ i, ((1/2 : ℝ)*Real.log (2*Real.pi*P) + (x i)^2/(2*P)) from
      scaled_vector_gaussian_log_density P hP0]
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_div]
    simp only [Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [integral_add (integrable_const _) (hsquares.div_const _), integral_const, integral_div]
    simp
  rw [hform, Real.log_mul (by positivity : (2*Real.pi : ℝ) ≠ 0) hP0.ne']
  have hden : 0 < 2*P := by positivity
  have hpow : (∫ x, ∑ i, (x i)^2 ∂μ) / (2*P) ≤ B/2 := by
    apply (div_le_iff₀ hden).2
    nlinarith [henergy]
  have hkl0 : 0 ≤ (klDiv μ Q).toReal := ENNReal.toReal_nonneg
  nlinarith

/-- The same bound stated for canonical Radon--Nikodym differential entropy. -/
theorem canonical_scaled_gaussian_entropy {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (g : (Fin d → ℝ) → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (b : ℝ) (hb : 0 < b) (hgb : ∀ x, g x ≤ b)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (P B : ℝ) (hP : 1 ≤ P) (hB : 0 ≤ B)
    (hmom : ∀ i, Integrable (fun x => (x i)^2) μ)
    (henergy : (∫ x, ∑ i, (x i)^2 ∂μ) ≤ B * P) :
    canonicalDensityEntropy volume μ ≤
      ((d : ℝ)/2) * Real.log P + ((d : ℝ)/2) * Real.log (2*Real.pi) + B/2 := by
  have hrn := Measure.rnDeriv_withDensity (volume : Measure (Fin d → ℝ))
    (show Measurable (fun x => ENNReal.ofReal (g x)) from ENNReal.measurable_ofReal.comp hg)
  have he : (∫ x, (μ.rnDeriv volume x).toReal * Real.log ((μ.rnDeriv volume x).toReal) ∂volume) =
      ∫ x, g x * Real.log (g x) ∂volume := by
    apply integral_congr_ae
    filter_upwards [hrn] with x hx
    rw [hμ,hx, ENNReal.toReal_ofReal (hg0 x)]
  unfold canonicalDensityEntropy
  rw [he]
  exact bounded_density_scaled_gaussian_entropy μ g hg hg0 b hb hgb hμ P B hP hB hmom henergy

open Lean in
run_cmd do
  for decl in #[``scaled_vector_gaussian_log_density, ``bounded_density_scaled_gaussian_entropy, ``canonical_scaled_gaussian_entropy] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
