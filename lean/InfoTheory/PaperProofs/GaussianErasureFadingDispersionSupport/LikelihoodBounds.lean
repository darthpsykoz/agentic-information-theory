import InfoTheory.Solutions.GaussianErasureChannelDispersionSupport.LikelihoodConverse
import InfoTheory.Solutions.GaussianErasureChannelDispersionSupport.CauchyCap

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion

/-- Lemma 1, including the code size bound. The log-likelihood lower tail at
`γ` is expressed by the equivalent likelihood sublevel set at `exp γ`,
which includes likelihood zero and excludes likelihood infinity. -/
theorem finiteCodeLikelihoodConverse {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (likelihood : Fin M → Ω → ℝ≥0∞) (hl : ∀ m, Measurable (likelihood m))
    (hprob : ∀ m, IsProbabilityMeasure (Q.withDensity (likelihood m)))
    (dec : Ω → Fin M) (hdec : Measurable dec) :
    (∀ a, (∑ m, (Q.withDensity (likelihood m)) {y | likelihood m y ≤ a}) ≤
      (∑ m, (Q.withDensity (likelihood m)) {y | dec y ≠ m}) + a) ∧
    (∀ γ ε δ : ℝ, 0 < δ →
      (∑ m, ((Q.withDensity (likelihood m)) {y | dec y ≠ m}).toReal) ≤ M * ε →
      (∀ m, ε + δ ≤ ((Q.withDensity (likelihood m))
        {y | likelihood m y ≤ ENNReal.ofReal (Real.exp γ)}).toReal) →
      (M : ℝ) ≤ Real.exp γ / δ) := by
  let P (m : Fin M) := Q.withDensity (likelihood m)
  have hsum := InfoTheory.Solutions.GaussianErasureChannelDispersion.likelihood_tail_sum_le
    Q likelihood hl dec hdec
  refine ⟨hsum, ?_⟩
  intro γ ε δ hδ herr htail
  let E (m : Fin M) : ℝ≥0∞ := P m {y | dec y ≠ m}
  let T (m : Fin M) : ℝ≥0∞ := P m {y | likelihood m y ≤ ENNReal.ofReal (Real.exp γ)}
  have hf (m : Fin M) (s : Set Ω) : P m s ≠ ⊤ := by
    let : IsProbabilityMeasure (P m) := hprob m
    exact measure_ne_top _ _
  have hE (m : Fin M) : E m ≠ ⊤ := hf _ _
  have hT (m : Fin M) : T m ≠ ⊤ := hf _ _
  have hb := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr (fun m _ => hE m),
      ENNReal.ofReal_ne_top⟩) (hsum (ENNReal.ofReal (Real.exp γ)))
  change (∑ m, T m).toReal ≤ ((∑ m, E m) + ENNReal.ofReal (Real.exp γ)).toReal at hb
  rw [ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun m _ => hE m) ENNReal.ofReal_ne_top,
    ENNReal.toReal_sum (fun m _ => hT m), ENNReal.toReal_sum (fun m _ => hE m),
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hb
  have htotal : (M : ℝ) * (ε + δ) ≤ ∑ m, (T m).toReal := by
    simpa [mul_add] using Finset.sum_le_sum (s := Finset.univ) (fun m _ => htail m)
  rw [le_div_iff₀ hδ]
  change ∑ m, (E m).toReal ≤ (M : ℝ) * ε at herr
  nlinarith only [htotal.trans (hb.trans (add_le_add_left herr _))]

/-- The square completion in Lemma 2(2), in the full positive-variance range. -/
theorem wideGaussianSquare (v m z : ℝ) (hv : 1 < v) :
    (m + z)^2 / (2 * v) - z^2 / 2 =
        m^2 / (2 * (v - 1)) - (v - 1) / (2 * v) * (z - m / (v - 1))^2 ∧
    (m + z)^2 / (2 * v) - z^2 / 2 ≤ m^2 / (2 * (v - 1)) := by
  have hv0 : v ≠ 0 := by linarith
  have hd : v - 1 ≠ 0 := by linarith
  have heq : (m + z)^2 / (2 * v) - z^2 / 2 =
        m^2 / (2 * (v - 1)) - (v - 1) / (2 * v) * (z - m / (v - 1))^2 := by
    field_simp
    ring
  exact ⟨heq, heq.le.trans (sub_le_self _ (by positivity))⟩

/-- The wide-Gaussian log-likelihood cap, with the explicit Gaussian
density log-ratio before taking the mixture. It also covers zero gain. -/
theorem wideGaussianWeightedLogRatio (n P h x z : ℝ)
    (hn : 2 ≤ n) (hP : 0 < P) (hx : x^2 ≤ n * P) :
    2 * Real.log n + Real.log (1 + n * P * h^2) / 2 +
        ((h * x + z)^2 / (2 * (1 + n * P * h^2)) - z^2 / 2) ≤
      Real.log (1 + P * h^2) / 2 + (5 / 2 : ℝ) * Real.log n + 1 / 2 := by
  have hn0 : 0 < n := by linarith
  have hs : 0 < 1 + P * h^2 := by positivity
  have hv : 0 < 1 + n * P * h^2 := by positivity
  have hlog : Real.log (1 + n * P * h^2) ≤ Real.log n + Real.log (1 + P * h^2) := by
    rw [← Real.log_mul hn0.ne' hs.ne']
    apply Real.log_le_log hv
    nlinarith
  have hratio :
      (h * x + z)^2 / (2 * (1 + n * P * h^2)) - z^2 / 2 ≤ 1 / 2 := by
    by_cases hh : h = 0
    · simp [hh]
    · have hgain : 0 < n * P * h^2 := mul_pos (mul_pos hn0 hP) (sq_pos_of_ne_zero hh)
      have hv1 : 1 < 1 + n * P * h^2 := by linarith
      refine (wideGaussianSquare _ _ z hv1).2.trans ?_
      have heq : 1 + n * P * h^2 - 1 = n * P * h^2 := by ring
      rw [heq, div_le_iff₀ (by positivity)]
      calc
        (h * x)^2 = h^2 * x^2 := by ring
        _ ≤ h^2 * (n * P) := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
        _ = 1 / 2 * (2 * (n * P * h^2)) := by ring
  linarith

/-- The state-scaled Cauchy density factor in the first half of Lemma 2. -/
theorem scaledCauchyFactor (P h x z : ℝ) (hP : 0 < P) :
    gaussianPDFReal 0 1 z * (1 + (h * x + z)^2 / (1 + P * h^2)) ≤
        5 * (1 + 2 * x^2 / P) := by
  have hs : 0 ≤ 1 + P * h^2 := by positivity
  simpa only [div_pow, Real.sq_sqrt hs] using
    InfoTheory.Solutions.GaussianErasureChannelDispersion.gaussian_state_scaled_cauchy_factor_le
      P h x z hP

private theorem log_densityRatio_mixture_le (n numerator auxiliary reference : ℝ)
    (hn : 2 ≤ n) (hf : 0 < numerator) (ha : 0 < auxiliary) (hr : 0 ≤ reference) :
    Real.log (numerator / ((1 - n⁻¹ ^ 2) * reference + n⁻¹ ^ 2 * auxiliary)) ≤
      Real.log (numerator / (n⁻¹ ^ 2 * auxiliary)) := by
  have hn0 : 0 < n := by linarith
  have hw : 0 ≤ 1 - n⁻¹ ^ 2 := by
    have hlow : 0 ≤ n⁻¹ := by positivity
    have hhigh : n⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith only [mul_nonneg hlow (sub_nonneg.mpr hhigh), hhigh]
  have hden : 0 < n⁻¹ ^ 2 * auxiliary := by positivity
  have hdom : n⁻¹ ^ 2 * auxiliary ≤ (1 - n⁻¹ ^ 2) * reference + n⁻¹ ^ 2 * auxiliary :=
    le_add_of_nonneg_left (mul_nonneg hw hr)
  exact Real.log_le_log (div_pos hf (hden.trans_le hdom))
    (div_le_div_of_nonneg_left hf.le hden hdom)

private theorem normalizedNoiseDensity (h x z : ℝ) :
    gaussianPDFReal (h * x) 1 (h * x + z) = gaussianPDFReal 0 1 z := by
  simp [gaussianPDFReal_def]

/-- Both the transmitted and reference laws have the same state marginal.
The ratio uses the conditional Lebesgue densities at the displayed state and
observation. The Cauchy reference has scale `sqrt (1 + P*h^2)`. -/
theorem cauchyMixtureLogLikelihood (n P h x z reference : ℝ)
    (hn : 2 ≤ n) (hP : 0 < P) (hx : x^2 ≤ n * P) (hr : 0 ≤ reference) :
    let s := 1 + P * h^2
    let cauchy := (Real.pi * Real.sqrt s * (1 + (h * x + z)^2 / s))⁻¹
    Real.log (gaussianPDFReal (h * x) 1 (h * x + z) /
        ((1 - n⁻¹ ^ 2) * reference + n⁻¹ ^ 2 * cauchy)) ≤
        Real.log s / 2 + 3 * Real.log n + Real.log (15 * Real.pi) := by
  intro s cauchy
  have hn0 : 0 < n := by linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hc : 0 < cauchy := by dsimp [cauchy]; positivity
  have hd : 0 < gaussianPDFReal 0 1 z := gaussianPDFReal_pos _ _ _ one_ne_zero
  have hcap : gaussianPDFReal 0 1 z * (1 + (h * x + z)^2 / s) ≤ 15 * n := by
    have henergy : x^2 / P ≤ n := (div_le_iff₀ hP).mpr hx
    exact (scaledCauchyFactor P h x z hP).trans (by rw [mul_div_assoc]; linarith)
  have hratio :
      gaussianPDFReal 0 1 z / (n⁻¹ ^ 2 * cauchy) ≤ 15 * Real.pi * n^3 * Real.sqrt s := by
    have hcoef : 0 ≤ Real.pi * n^2 * Real.sqrt s := by positivity
    calc
      _ = (Real.pi * n^2 * Real.sqrt s) *
          (gaussianPDFReal 0 1 z * (1 + (h * x + z)^2 / s)) := by
        dsimp [cauchy]
        field_simp
      _ ≤ (Real.pi * n^2 * Real.sqrt s) * (15 * n) := mul_le_mul_of_nonneg_left hcap hcoef
      _ = _ := by ring
  rw [normalizedNoiseDensity]
  refine (log_densityRatio_mixture_le n _ _ reference hn hd hc hr).trans ?_
  have hb := Real.log_le_log (div_pos hd (by positivity : 0 < n⁻¹ ^ 2 * cauchy)) hratio
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_sqrt hs.le] at hb
  linarith

/-- The wide Gaussian has variance `1 + n*P*h^2`. The bound applies to the
same pointwise version of the density ratio for every nonnegative reference
density value, including when the gain is zero. -/
theorem wideMixtureLogLikelihood (n P h x z reference : ℝ)
    (hn : 2 ≤ n) (hP : 0 < P) (hx : x^2 ≤ n * P) (hr : 0 ≤ reference) :
    let variance : ℝ≥0 := ⟨1 + n * P * h^2, by
      have : 0 < n := by linarith
      positivity⟩
    let wide := gaussianPDFReal 0 variance (h * x + z)
    Real.log (gaussianPDFReal (h * x) 1 (h * x + z) /
        ((1 - n⁻¹ ^ 2) * reference + n⁻¹ ^ 2 * wide)) ≤
      Real.log (1 + P * h^2) / 2 + (5 / 2 : ℝ) * Real.log n + 1 / 2 := by
  intro variance wide
  have hn0 : 0 < n := by linarith
  have hv : 0 < 1 + n * P * h^2 := by positivity
  have hd : 0 < gaussianPDFReal 0 1 z := gaussianPDFReal_pos _ _ _ one_ne_zero
  have hvar : 0 < (variance : ℝ) := hv
  have hw : 0 < wide := gaussianPDFReal_pos _ _ _ (by exact_mod_cast hvar.ne')
  rw [normalizedNoiseDensity]
  refine (log_densityRatio_mixture_le n _ _ reference hn hd hw hr).trans ?_
  rw [Real.log_div hd.ne' (by positivity), Real.log_mul (by positivity) hw.ne',
    Real.log_pow, Real.log_inv]
  have hlog (u : ℝ) (a : ℝ≥0) (ha : 0 < (a : ℝ)) :
      Real.log (gaussianPDFReal 0 a u) =
        -(Real.log (2 * Real.pi) / 2) - Real.log a / 2 - u^2 / (2 * a) := by
    rw [gaussianPDFReal_def, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt (by positivity), Real.log_mul (by positivity) ha.ne',
      Real.log_exp, sub_zero]
    ring
  rw [hlog z 1 (by norm_num)]
  rw [show wide = gaussianPDFReal 0 variance (h * x + z) from rfl, hlog _ _ hvar]
  change _ - (2 * -Real.log n + (-(Real.log (2 * Real.pi) / 2) -
      Real.log (1 + n * P * h^2) / 2 - (h * x + z)^2 / (2 * (1 + n * P * h^2)))) ≤ _
  push_cast
  simp only [Real.log_one, sub_zero, mul_one]
  linarith only [wideGaussianWeightedLogRatio n P h x z hn hP hx]

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion
