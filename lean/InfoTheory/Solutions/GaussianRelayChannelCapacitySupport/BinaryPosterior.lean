import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.GaussianReference
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary posterior overlap for the Gaussian relay converse

The log of the silent output density relative to standard Gaussian noise
has a supporting affine function whose slope is the posterior source mean.
With two source words the averaged residual of this posterior is the centered
source word times one scalar, the overlap of the two output densities.
-/

open MeasureTheory
open scoped BigOperators ENNReal

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

private theorem binary_log_tangent {a c u v : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hm : 0 < a + c) :
    Real.log (a + c) + (a * u + c * v) / (a + c) ≤
      Real.log (a * Real.exp u + c * Real.exp v) := by
  have hw : a / (a + c) + c / (a + c) = 1 := by
    rw [← add_div, div_self hm.ne']
  have hj := convexOn_exp.2 (Set.mem_univ u) (Set.mem_univ v)
    (div_nonneg ha hm.le) (div_nonneg hc hm.le) hw
  have he : Real.exp ((a * u + c * v) / (a + c)) ≤
      (a * Real.exp u + c * Real.exp v) / (a + c) := by
    simpa only [smul_eq_mul, div_mul_eq_mul_div, ← add_div] using hj
  have h := mul_le_mul_of_nonneg_left he hm.le
  rw [mul_div_cancel₀ _ hm.ne'] at h
  rw [← Real.log_exp ((a * u + c * v) / (a + c)),
    ← Real.log_mul hm.ne' (Real.exp_pos _).ne']
  exact Real.log_le_log (mul_pos hm (Real.exp_pos _)) h

/-- Log likelihood of a standard Gaussian shift, written in affine form. -/
noncomputable def gaussianShiftLog {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i, (x i * y i - x i ^ 2 / 2)

private theorem measurable_gaussianShiftLog {n : ℕ} (x : Fin n → ℝ) :
    Measurable (gaussianShiftLog x) := by
  unfold gaussianShiftLog
  refine Finset.measurable_sum _ ?_
  intro i _
  have hi : Measurable (fun y : Fin n → ℝ => y i) := measurable_pi_apply i
  exact (hi.const_mul (x i)).sub_const (x i ^ 2 / 2)

/-- The affine log likelihood exponentiates to the density of the exact
translated product noise measure used in the relay model. -/
theorem gaussian_shift_withDensity {n : ℕ} (x : Fin n → ℝ) :
    (awgnNoise n 1).withDensity (fun y => ENNReal.ofReal (Real.exp (gaussianShiftLog x y))) =
      (awgnNoise n 1).map (fun z => x + z) := by
  let G := awgnNoise n 1
  let Q := (awgnNoise n 1).map (fun z => x + z)
  let L := gaussianShiftLog x
  have he : vectorReferenceLLR x (fun _ => 1) = L := by
    funext y
    unfold vectorReferenceLLR L gaussianShiftLog
    exact Finset.sum_congr rfl fun i _ => by rw [Real.log_one]; ring
  have hG : vectorGaussian (0 : Fin n → ℝ) (fun _ => 1) = G := by
    simpa only [zero_add, Measure.map_id'] using (vectorGaussian_unit_shift (0 : Fin n → ℝ)).symm
  have hQ : Q.withDensity (fun y => ENNReal.ofReal (Real.exp (-L y))) = G := by
    unfold Q
    rw [vectorGaussian_unit_shift, ← he, ← vectorReference_withDensity x _ (fun _ => zero_lt_one), hG]
  have hneg : Measurable (fun y => ENNReal.ofReal (Real.exp (-L y))) :=
    (measurable_gaussianShiftLog x).neg.exp.ennreal_ofReal
  change G.withDensity _ = Q
  rw [← hQ, ← withDensity_mul Q hneg (measurable_gaussianShiftLog x).exp.ennreal_ofReal]
  have hone : (fun y => ENNReal.ofReal (Real.exp (-L y))) *
      (fun y => ENNReal.ofReal (Real.exp (L y))) = 1 := by
    funext y
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  rw [hone, withDensity_one]

/-- The binary silent-output log likelihood is supported at each point by the
posterior-weighted average of the two possible source waveforms. -/
theorem binary_gaussian_log_tangent {n : ℕ} (x₀ x₁ y r : Fin n → ℝ)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let a := (1 - p) * Real.exp (gaussianShiftLog x₀ y)
    let c := p * Real.exp (gaussianShiftLog x₁ y)
    Real.log (a + c) +
        ∑ i, r i * ((a * x₀ i + c * x₁ i) / (a + c)) ≤
      Real.log ((1 - p) * Real.exp (gaussianShiftLog x₀ (y + r)) +
        p * Real.exp (gaussianShiftLog x₁ (y + r))) := by
  dsimp only
  let a := (1 - p) * Real.exp (gaussianShiftLog x₀ y)
  let c := p * Real.exp (gaussianShiftLog x₁ y)
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hp') (Real.exp_pos _).le
  have hc : 0 ≤ c := mul_nonneg hp (Real.exp_pos _).le
  have hm : 0 < a + c := by
    rcases lt_or_eq_of_le hp with h | h
    · exact add_pos_of_nonneg_of_pos ha (mul_pos h (Real.exp_pos _))
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (Real.exp_pos _)) hc
  have hshift (x : Fin n → ℝ) :
      gaussianShiftLog x (y + r) = gaussianShiftLog x y + ∑ i, x i * r i := by
    unfold gaussianShiftLog
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
  rw [hshift x₀, hshift x₁, Real.exp_add, Real.exp_add, ← mul_assoc, ← mul_assoc]
  change Real.log (a + c) + _ ≤ Real.log (a * _ + c * _)
  have hw : (∑ i, r i * ((a * x₀ i + c * x₁ i) / (a + c))) =
      (a * (∑ i, x₀ i * r i) + c * (∑ i, x₁ i * r i)) / (a + c) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hw]
  exact binary_log_tangent ha hc hm

/-- For two probability densities, averaged posterior residuals at both source
words are obtained by multiplying the centered source values by the same
overlap in the unit interval. The result applies to any observation channel
with positive densities, including arbitrary-dimensional Gaussian shifts. -/
theorem binary_posterior_residual {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f₀ f₁ : Ω → ℝ} (hm₀ : Measurable f₀) (hm₁ : Measurable f₁)
    (h₀ : ∀ y, 0 < f₀ y) (h₁ : ∀ y, 0 < f₁ y)
    (hi₀ : Integrable f₀ μ) (hi₁ : Integrable f₁ μ)
    (hn₀ : ∫ y, f₀ y ∂μ = 1) (hn₁ : ∫ y, f₁ y ∂μ = 1)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ k ∈ Set.Icc (0 : ℝ) 1, ∀ x₀ x₁ : ℝ,
      let m := fun y => ((1 - p) * f₀ y * x₀ + p * f₁ y * x₁) /
        ((1 - p) * f₀ y + p * f₁ y)
      let mean := (1 - p) * x₀ + p * x₁
      (∫ y, f₀ y * (x₀ - m y) ∂μ) = k * (x₀ - mean) ∧
      (∫ y, f₁ y * (x₁ - m y) ∂μ) = k * (x₁ - mean) := by
  let d := fun y => (1 - p) * f₀ y + p * f₁ y
  let g := fun y => f₀ y * f₁ y / d y
  have hd (y : Ω) : 0 < d y := by
    change 0 < (1 - p) * f₀ y + p * f₁ y
    rcases lt_or_eq_of_le hp with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hp') (h₀ y).le)
        (mul_pos h (h₁ y))
    · simp [← h, h₀ y]
  have hg0 (y : Ω) : 0 ≤ g y := div_nonneg (mul_nonneg (h₀ y).le (h₁ y).le) (hd y).le
  have hg1 (y : Ω) : g y ≤ p * f₀ y + (1 - p) * f₁ y := by
    apply (div_le_iff₀ (hd y)).mpr
    dsimp only [d]
    have h := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp')) (sq_nonneg (f₀ y - f₁ y))
    nlinarith only [h]
  have hb := (hi₀.const_mul p).add (hi₁.const_mul (1 - p))
  have hdmeas : Measurable d := (hm₀.const_mul (1 - p)).add (hm₁.const_mul p)
  have hgmeas : Measurable g := (hm₀.mul hm₁).div hdmeas
  have hgi : Integrable g μ := hb.mono' hgmeas.aestronglyMeasurable
    (ae_of_all _ fun y => by simpa [Real.norm_eq_abs, abs_of_nonneg (hg0 y)] using hg1 y)
  refine ⟨∫ y, g y ∂μ, ⟨integral_nonneg hg0, ?_⟩, ?_⟩
  · calc
      (∫ y, g y ∂μ) ≤ ∫ y, p * f₀ y + (1 - p) * f₁ y ∂μ := integral_mono hgi hb hg1
      _ = 1 := by
        rw [integral_add (hi₀.const_mul _) (hi₁.const_mul _), integral_const_mul,
          integral_const_mul, hn₀, hn₁]
        ring
  · intro x₀ x₁
    dsimp only
    constructor
    · rw [show (fun y => f₀ y * (x₀ - ((1 - p) * f₀ y * x₀ + p * f₁ y * x₁) / d y)) =
          fun y => (p * (x₀ - x₁)) * g y by
        funext y
        dsimp only [g]
        field_simp [(hd y).ne']
        dsimp only [d]
        ring, integral_const_mul]
      ring
    · rw [show (fun y => f₁ y * (x₁ - ((1 - p) * f₀ y * x₀ + p * f₁ y * x₁) / d y)) =
          fun y => ((1 - p) * (x₁ - x₀)) * g y by
        funext y
        dsimp only [g]
        field_simp [(hd y).ne']
        dsimp only [d]
        ring, integral_const_mul]
      ring

open Lean Elab Command in
run_cmd do
  for decl in #[``binary_log_tangent, ``gaussian_shift_withDensity,
      ``binary_gaussian_log_tangent, ``binary_posterior_residual] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "unexpected axioms in {decl}: {extra}"

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
