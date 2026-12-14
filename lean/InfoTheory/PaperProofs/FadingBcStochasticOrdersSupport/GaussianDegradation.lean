import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.Quantiles
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Tactic.Ring

/-! The Gaussian garbling in Theorem 1(d) → (a). -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory ComplexConjugate

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The circular complex Gaussian with real covariance `(1/2) • I₂`. -/
noncomputable def circularNoise : Measure ℂ :=
  (stdGaussian ℂ).map (Real.sqrt (1 / 2) • ·)

private instance : IsProbabilityMeasure circularNoise := by
  unfold circularNoise
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private theorem charFun_circularNoise (t : ℂ) :
    charFun circularNoise t = Complex.exp ((-(‖t‖ ^ 2 / 4) : ℝ) : ℂ) := by
  rw [circularNoise, charFun_map_smul, charFun_stdGaussian, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), ← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  congr 1
  push_cast
  ring

private theorem charFun_map_complex_mul (μ : Measure ℂ) (a t : ℂ) :
    charFun (μ.map (a * ·)) t = charFun μ (conj a * t) := by
  rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  have hi : inner ℝ (a * z) t = inner ℝ z (conj a * t) := by
    rw [Complex.inner, Complex.inner, map_mul]
    exact congrArg Complex.re (by ring)
  rw [hi]

/-- Multiplication by a unit-modulus phase preserves circular Gaussian noise. -/
theorem circularNoise_map_unit (u : ℂ) (hu : ‖u‖ = 1) :
    circularNoise.map (u * ·) = circularNoise := by
  apply Measure.ext_of_charFun
  funext t
  simp only [charFun_map_complex_mul, charFun_circularNoise, norm_mul, Complex.norm_conj,
    hu, one_mul]

private theorem combine_circularNoise (a b : ℂ) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    (circularNoise.prod circularNoise).map (fun z => a * z.1 + b * z.2) = circularNoise := by
  have ha : Measurable (a * ·) := by fun_prop
  have hb : Measurable (b * ·) := by fun_prop
  have hsum : Measurable (fun z : ℂ × ℂ => z.1 + z.2) := by fun_prop
  rw [show (fun z : ℂ × ℂ => a * z.1 + b * z.2) =
    (fun z : ℂ × ℂ => z.1 + z.2) ∘ Prod.map (a * ·) (b * ·) from rfl]
  rw [← Measure.map_map hsum (ha.prodMap hb), ← Measure.map_prod_map _ _ ha hb]
  apply Measure.ext_of_charFun
  rw [charFun_map_add_prod_eq_mul]
  funext t
  simp only [Pi.mul_apply, charFun_map_complex_mul, charFun_circularNoise, ← Complex.exp_add,
    norm_mul, Complex.norm_conj, mul_pow, ← Complex.ofReal_add]
  congr 2
  calc
    -(‖a‖ ^ 2 * ‖t‖ ^ 2 / 4) + -(‖b‖ ^ 2 * ‖t‖ ^ 2 / 4) =
        -(‖t‖ ^ 2 / 4) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by ring
    _ = -(‖t‖ ^ 2 / 4) := by rw [hab, mul_one]

/-- The manuscript's output formula, with fresh circular noise `z`. -/
noncomputable def degradeObservation (h₁ y₁ h₂ z : ℂ) : ℂ :=
  if h₁ = 0 then z else
    (h₂ / h₁) * y₁ + (Real.sqrt (1 - ‖h₂‖ ^ 2 / ‖h₁‖ ^ 2) : ℂ) * z

/-- At a fixed ordered pair of fading coefficients, the manuscript's
Gaussian garbling exactly reproduces the conditional output law. -/
theorem gaussian_garbling_fixed_gains {h₁ h₂ x : ℂ} (h : ‖h₂‖ ^ 2 ≤ ‖h₁‖ ^ 2) :
    (circularNoise.prod circularNoise).map
        (fun z => degradeObservation h₁ (h₁ * x + z.1) h₂ z.2) =
      circularNoise.map (fun z => h₂ * x + z) := by
  by_cases hz : h₁ = 0
  · have hz₂ : h₂ = 0 := by
      have hh : ‖h₂‖ ^ 2 ≤ 0 := by simpa [hz] using h
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg h₂])
    simp only [degradeObservation, hz, hz₂, ite_true, zero_mul, zero_add]
    change (circularNoise.prod circularNoise).snd = circularNoise.map id
    rw [Measure.map_id]
    exact Measure.snd_prod
  · let a := h₂ / h₁
    let b := (Real.sqrt (1 - ‖h₂‖ ^ 2 / ‖h₁‖ ^ 2) : ℂ)
    have hp : 0 < ‖h₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have hb : 0 ≤ 1 - ‖h₂‖ ^ 2 / ‖h₁‖ ^ 2 :=
      sub_nonneg.mpr ((div_le_one hp).mpr h)
    have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
      simp only [a, b, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hb]
      ring
    have he : (fun z : ℂ × ℂ => degradeObservation h₁ (h₁ * x + z.1) h₂ z.2) =
        (fun z => h₂ * x + z) ∘ (fun z : ℂ × ℂ => a * z.1 + b * z.2) := by
      funext z
      have hmul : a * h₁ = h₂ := div_mul_cancel₀ _ hz
      simp only [degradeObservation, hz, ite_false, Function.comp_apply]
      change a * (h₁ * x + z.1) + b * z.2 = h₂ * x + (a * z.1 + b * z.2)
      rw [mul_add, ← mul_assoc, hmul, add_assoc]
    rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), combine_circularNoise a b hab]

/-- The CSIR output `(H, H * x + Z)` at input `x`, with independent
fading coefficient of law `μ` and circular unit Gaussian noise `Z`. -/
noncomputable def fadingReceiverLaw (μ : Measure ℂ) (x : ℂ) : Measure (ℂ × ℂ) :=
  (μ.prod circularNoise).map (fun hz => (hz.1, hz.1 * x + hz.2))

private theorem measurable_degradeObservation {Ω : Type*} [MeasurableSpace Ω]
    {h₁ y₁ h₂ z : Ω → ℂ} (hh₁ : Measurable h₁) (hy₁ : Measurable y₁)
    (hh₂ : Measurable h₂) (hz : Measurable z) :
    Measurable (fun ω => degradeObservation (h₁ ω) (y₁ ω) (h₂ ω) (z ω)) := by
  unfold degradeObservation
  exact Measurable.ite (measurableSet_eq_fun hh₁ measurable_const) hz (by fun_prop)

private noncomputable def garblingKernel (κ : Kernel ℂ ℂ) : Kernel (ℂ × ℂ) (ℂ × ℂ) :=
  let D := Kernel.id ⊗ₖ (κ.comap (fun p : (ℂ × ℂ) × (ℂ × ℂ) => p.2.1) (by fun_prop))
  (D ⊗ₖ Kernel.const _ circularNoise).map
    (fun p => (p.1.2, degradeObservation p.1.1.1 p.1.1.2 p.1.2 p.2))

private theorem garblingKernel_integral (κ : Kernel ℂ ℂ) [IsMarkovKernel κ]
    {f : ℂ × ℂ → ℝ≥0∞} (hf : Measurable f) (hy : ℂ × ℂ) :
    ∫⁻ p, f p ∂garblingKernel κ hy =
      ∫⁻ h₂, ∫⁻ z₂, f (h₂, degradeObservation hy.1 hy.2 h₂ z₂) ∂circularNoise ∂κ hy.1 := by
  have hm : Measurable
      (fun p : ((ℂ × ℂ) × ℂ) × ℂ =>
        (p.1.2, degradeObservation p.1.1.1 p.1.1.2 p.1.2 p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk
      (measurable_degradeObservation (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  have hF : Measurable
      (fun p : ((ℂ × ℂ) × ℂ) × ℂ =>
        f (p.1.2, degradeObservation p.1.1.1 p.1.1.2 p.1.2 p.2)) := hf.comp hm
  have hI : Measurable (fun p : (ℂ × ℂ) × ℂ =>
      ∫⁻ z, f (p.2, degradeObservation p.1.1 p.1.2 p.2 z) ∂circularNoise) :=
    hF.lintegral_prod_right'
  unfold garblingKernel
  rw [Kernel.lintegral_map _ hm _ hf, Kernel.lintegral_compProd _ _ _ hF]
  simp only [Kernel.const_apply]
  rw [Kernel.lintegral_compProd _ _ _ hI]
  simp only [Kernel.lintegral_id, Kernel.comap_apply]

/-- The full stochastic-degradedness implication Theorem 1(d) → (a).
The Markov kernel works simultaneously for every complex input and
requires no moment assumptions on either fading law. -/
theorem fading_degraded_of_survival_order (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (horder : ∀ t ≥ 0, (μ₂.map (fun h => ‖h‖ ^ 2)) (Ioi t) ≤
      (μ₁.map (fun h => ‖h‖ ^ 2)) (Ioi t)) :
    ∃ K : Kernel (ℂ × ℂ) (ℂ × ℂ), IsMarkovKernel K ∧
      ∀ x, K ∘ₘ fadingReceiverLaw μ₁ x = fadingReceiverLaw μ₂ x := by
  obtain ⟨κ, hκ, hmarginal, hsupport⟩ := ordered_complex_gain_kernel μ₁ μ₂ horder
  have hgarble : IsMarkovKernel (garblingKernel κ) := by
    unfold garblingKernel
    apply Kernel.IsMarkovKernel.map
    exact (measurable_snd.comp measurable_fst).prodMk
      (measurable_degradeObservation (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  refine ⟨garblingKernel κ, hgarble, fun x => ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  let F (h₁ z₁ h₂ z₂ : ℂ) := f (h₂, degradeObservation h₁ (h₁ * x + z₁) h₂ z₂)
  let G (h₂ z₂ : ℂ) := f (h₂, h₂ * x + z₂)
  have hF (h₁ : ℂ) : Measurable (fun p : (ℂ × ℂ) × ℂ => F h₁ p.1.1 p.1.2 p.2) :=
    hf.comp ((by fun_prop : Measurable (fun p : (ℂ × ℂ) × ℂ => p.1.2)).prodMk
      (measurable_degradeObservation (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
  have hK :
      Measurable (fun p => ∫⁻ q, f q ∂garblingKernel κ p) := hf.lintegral_kernel
  rw [Measure.comp_eq_comp_const_apply, Kernel.lintegral_comp _ _ _ hf, Kernel.const_apply]
  unfold fadingReceiverLaw
  have hY : Measurable (fun p : ℂ × ℂ => (p.1, p.1 * x + p.2)) := by fun_prop
  have hL : Measurable (fun p : ℂ × ℂ =>
      ∫⁻ q, f q ∂garblingKernel κ (p.1, p.1 * x + p.2)) := hK.comp hY
  have hR : Measurable (fun p : ℂ × ℂ => f (p.1, p.1 * x + p.2)) := hf.comp hY
  have hG : Measurable (fun h₂ => ∫⁻ z₂, G h₂ z₂ ∂circularNoise) :=
    hR.lintegral_prod_right'
  rw [lintegral_map hK hY, lintegral_map hf hY,
    lintegral_prod _ hL.aemeasurable, lintegral_prod _ hR.aemeasurable]
  simp_rw [garblingKernel_integral κ hf]
  change (∫⁻ h₁, ∫⁻ z₁, ∫⁻ h₂, ∫⁻ z₂, F h₁ z₁ h₂ z₂ ∂circularNoise ∂κ h₁
      ∂circularNoise ∂μ₁) = ∫⁻ h₂, ∫⁻ z₂, G h₂ z₂ ∂circularNoise ∂μ₂
  rw [← hmarginal, Measure.comp_eq_comp_const_apply,
    Kernel.lintegral_comp _ _ _ hG, Kernel.const_apply]
  apply lintegral_congr_ae
  filter_upwards [hsupport] with h₁ hordered
  rw [lintegral_lintegral_swap ((hF h₁).lintegral_prod_right').aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hordered] with h₂ hgain
  have hF' : Measurable (fun p : ℂ × ℂ => F h₁ p.1 h₂ p.2) :=
    (hF h₁).comp (show Measurable (fun p : ℂ × ℂ => ((p.1, h₂), p.2)) by fun_prop)
  rw [← lintegral_prod _ hF'.aemeasurable]
  have hf' : Measurable (fun z : ℂ => f (h₂, z)) := hf.comp measurable_prodMk_left
  have hm' : Measurable (fun p : ℂ × ℂ => degradeObservation h₁ (h₁ * x + p.1) h₂ p.2) :=
    measurable_degradeObservation (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have he := congrArg (fun M : Measure ℂ => ∫⁻ z, f (h₂, z) ∂M)
    (gaussian_garbling_fixed_gains (x := x) hgain)
  rw [lintegral_map hf' hm', lintegral_map hf' (by fun_prop)] at he
  exact he

run_cmd do
  for result in #[``circularNoise, ``circularNoise_map_unit, ``degradeObservation, ``gaussian_garbling_fixed_gains,
      ``fadingReceiverLaw, ``fading_degraded_of_survival_order] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
