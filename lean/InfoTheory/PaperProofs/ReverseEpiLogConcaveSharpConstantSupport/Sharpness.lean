import InfoTheory.Bridge.EntropyPower
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Exact differential entropy and sharpness for an opposite exponential pair. -/

open InfoTheory MeasureTheory Set Real

namespace InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

private noncomputable def exponentialPdf : ℝ → ℝ :=
  (Ioi 0).indicator (fun x => Real.exp (-x))

/-- The standard one-sided exponential density on the line. The value at the
endpoint is chosen to be zero, which leaves all its integrals unchanged. -/
noncomputable def standardExponential : Density 1 where
  pdf := fun x => exponentialPdf (x 0)
  nonneg := fun _ => Set.indicator_nonneg (fun x _ => (Real.exp_pos (-x)).le) _
  integrable := by
    rw [Bridge.integrable_fin1_iff]
    exact (integrableOn_exp_neg_Ioi 0).integrable_indicator measurableSet_Ioi
  integral_one := by
    rw [Bridge.integral_fin1_eq, exponentialPdf, integral_indicator measurableSet_Ioi]
    exact integral_exp_neg_Ioi_zero

/-- Reflection of the standard one-sided exponential density. -/
noncomputable def reflectedExponential : Density 1 :=
  Bridge.scaleDensity1D standardExponential (a := -1) (by norm_num)

private theorem reflectedExponential_pdf (z : ℝ) :
    reflectedExponential.pdf (fun _ => z) = exponentialPdf (-z) := by
  norm_num [reflectedExponential, Bridge.scaleDensity1D, standardExponential]

/-- Concavity of the log density on its positive support, in real coordinates. -/
def LogConcaveLineDensity (f : Density 1) : Prop :=
  ConcaveOn ℝ {x : ℝ | 0 < f.pdf (fun _ => x)}
    (fun x => Real.log (f.pdf (fun _ => x)))

theorem logConcaveLineDensity_standardExponential : LogConcaveLineDensity standardExponential := by
  have hs : {z : ℝ | 0 < standardExponential.pdf (fun _ => z)} = Ioi 0 := by
    ext z
    change 0 < exponentialPdf z ↔ z ∈ Ioi 0
    by_cases hz : z ∈ Ioi (0 : ℝ)
    · simp [exponentialPdf, hz, Real.exp_pos]
    · simp [exponentialPdf, hz]
  unfold LogConcaveLineDensity
  rw [hs]
  refine ((convexOn_id (convex_Ioi (0 : ℝ))).neg).congr ?_
  intro z hz
  change -z = Real.log (exponentialPdf z)
  rw [exponentialPdf, Set.indicator_of_mem hz, Real.log_exp]

theorem logConcaveLineDensity_reflectedExponential : LogConcaveLineDensity reflectedExponential := by
  have hs : {z : ℝ | 0 < reflectedExponential.pdf (fun _ => z)} = Iio 0 := by
    ext z
    change 0 < reflectedExponential.pdf (fun _ => z) ↔ z < 0
    rw [reflectedExponential_pdf]
    by_cases hz : z < 0
    · simp [exponentialPdf, hz, Real.exp_pos]
    · simp [exponentialPdf, hz]
  unfold LogConcaveLineDensity
  rw [hs]
  refine (concaveOn_id (convex_Iio (0 : ℝ))).congr ?_
  intro z hz
  have hz' : -z ∈ Ioi (0 : ℝ) := Set.mem_Ioi.mpr (neg_pos.mpr hz)
  change z = Real.log (reflectedExponential.pdf (fun _ => z))
  rw [reflectedExponential_pdf, exponentialPdf, Set.indicator_of_mem hz', Real.log_exp]
  simp

private theorem integral_x_exp_neg : (∫ x : ℝ in Ioi 0, x * Real.exp (-x)) = 1 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1) (by norm_num) (by norm_num)
  norm_num [Real.Gamma_two] at h
  simpa using h

private theorem integrableOn_x_exp_neg :
    IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  norm_num at h
  simpa [mul_comm] using h

theorem diffEntropy_standardExponential : diffEntropy standardExponential = 1 := by
  unfold diffEntropy
  change (∫ x : Fin 1 → ℝ, (if exponentialPdf (x 0) ≤ 0 then 0 else
    -exponentialPdf (x 0) * Real.log (exponentialPdf (x 0)))) = 1
  rw [Bridge.integral_fin1_eq (fun z => if exponentialPdf z ≤ 0 then 0
    else -exponentialPdf z * Real.log (exponentialPdf z))]
  have heq (z : ℝ) : (if exponentialPdf z ≤ 0 then 0 else
      -exponentialPdf z * Real.log (exponentialPdf z)) =
        (Ioi 0).indicator (fun x : ℝ => x * Real.exp (-x)) z := by
    by_cases hz : z ∈ Ioi (0 : ℝ)
    · simp [exponentialPdf, Set.indicator_of_mem hz, (Real.exp_pos _).not_ge, mul_comm]
    · simp [exponentialPdf, Set.indicator_of_notMem hz]
  simp_rw [heq]
  rw [integral_indicator measurableSet_Ioi]
  exact integral_x_exp_neg

private theorem finiteEntropy_standardExponential : HasFiniteDiffEntropy standardExponential := by
  by_contra h
  have hz : diffEntropy standardExponential = 0 := integral_undef h
  rw [diffEntropy_standardExponential] at hz
  norm_num at hz

theorem diffEntropy_reflectedExponential : diffEntropy reflectedExponential = 1 := by
  rw [reflectedExponential, Bridge.diffEntropy_scaleDensity1D _ _
    finiteEntropy_standardExponential, diffEntropy_standardExponential]
  norm_num

/-- The sum of independent, oppositely oriented standard exponentials has
the standard Laplace density. -/
theorem opposite_exponential_convolution_pdf (z : ℝ) :
    (Bridge.convDensity standardExponential reflectedExponential).pdf (fun _ => z) =
      Real.exp (-|z|) / 2 := by
  rw [Bridge.convDensity_pdf_eq]
  have hpdf (x : ℝ) : standardExponential.pdf (fun _ => x) *
      reflectedExponential.pdf (fun _ => z - x) =
        Real.exp z * (Ioi (max (0 : ℝ) z)).indicator (fun u => Real.exp (-2 * u)) x := by
    rw [reflectedExponential_pdf]
    change exponentialPdf x * exponentialPdf (-(z - x)) = _
    by_cases hx : max (0 : ℝ) z < x
    · have h₁ : x ∈ Ioi (0 : ℝ) := (max_lt_iff.mp hx).1
      have h₂ : -(z - x) ∈ Ioi (0 : ℝ) := by
        change 0 < -(z - x)
        linarith [(max_lt_iff.mp hx).2]
      simp only [exponentialPdf, Set.indicator_of_mem h₁, Set.indicator_of_mem h₂,
        Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    · rw [Set.indicator_of_notMem (show x ∉ Ioi (max (0 : ℝ) z) from hx), mul_zero]
      rcases not_and_or.mp (fun hh => hx (max_lt_iff.mpr hh)) with h | h
      · rw [exponentialPdf, Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from h), zero_mul]
      · have h₂ : -(z - x) ∉ Ioi (0 : ℝ) := fun ht => h (by
          change 0 < -(z - x) at ht
          linarith)
        rw [show exponentialPdf (-(z - x)) = 0 from Set.indicator_of_notMem h₂ _, mul_zero]
  simp_rw [hpdf]
  rw [integral_const_mul, integral_indicator measurableSet_Ioi,
    integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)]
  have harg : z + -2 * max (0 : ℝ) z = -|z| := by
    rcases le_total (0 : ℝ) z with hz | hz
    · rw [max_eq_right hz, abs_of_nonneg hz]
      ring
    · rw [max_eq_left hz, abs_of_nonpos hz]
      ring
  calc
    _ = Real.exp (z + -2 * max (0 : ℝ) z) / 2 := by
      rw [Real.exp_add]
      ring
    _ = _ := by rw [harg]

theorem diffEntropy_opposite_exponential_sum :
    diffEntropy (Bridge.convDensity standardExponential reflectedExponential) =
      1 + Real.log 2 := by
  unfold diffEntropy
  have hpdf (x : Fin 1 → ℝ) :
      (Bridge.convDensity standardExponential reflectedExponential).pdf x =
        Real.exp (-|x 0|) / 2 := by
    have hx : (fun _ : Fin 1 => x 0) = x := funext (fun i => congrArg x (Fin.eq_zero i).symm)
    exact hx ▸ opposite_exponential_convolution_pdf (x 0)
  simp_rw [hpdf]
  rw [Bridge.integral_fin1_eq (fun z => if Real.exp (-|z|) / 2 ≤ 0 then 0 else
    -(Real.exp (-|z|) / 2) * Real.log (Real.exp (-|z|) / 2))]
  have hk (z : ℝ) :
      (if Real.exp (-|z|) / 2 ≤ 0 then 0 else
        -(Real.exp (-|z|) / 2) * Real.log (Real.exp (-|z|) / 2)) =
        (fun t : ℝ => (Real.exp (-t) * Real.log 2 + t * Real.exp (-t)) / 2) |z| := by
    rw [ite_eq_right (not_le.mpr (by positivity)), Real.log_div (Real.exp_ne_zero _) (by norm_num),
      Real.log_exp]
    ring
  simp_rw [hk]
  rw [integral_comp_abs (f := fun t : ℝ => (Real.exp (-t) * Real.log 2 + t * Real.exp (-t)) / 2)]
  simp only [div_eq_mul_inv]
  rw [integral_mul_const, integral_add ((integrableOn_exp_neg_Ioi 0).mul_const _)
    integrableOn_x_exp_neg, integral_mul_const, integral_exp_neg_Ioi_zero, integral_x_exp_neg]
  ring

/-- The constant two is attained by an actual pair of log-concave densities. -/
theorem reverse_epi_sharpness_pair :
    entropyPower (Bridge.convDensity standardExponential reflectedExponential) =
      2 * (entropyPower standardExponential + entropyPower reflectedExponential) := by
  simp only [entropyPower, Nat.cast_one, div_one, diffEntropy_opposite_exponential_sum,
    diffEntropy_standardExponential, diffEntropy_reflectedExponential, mul_one]
  rw [show 2 * (1 + Real.log 2) = 2 + (Real.log 2 + Real.log 2) by ring,
    Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
  ring

end InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant
