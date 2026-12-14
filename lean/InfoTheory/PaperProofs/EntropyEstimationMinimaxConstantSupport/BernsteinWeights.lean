import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Exact hat and tail weights in the finite-degree Bernstein sandwich. -/

open Filter MeasureTheory Set
open scoped Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private theorem integral_affine_div_cube {l u m b : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    (∫ x in l..u, (m * x + b) / x ^ 3) =
      (-m / u - b / (2 * u ^ 2)) - (-m / l - b / (2 * l ^ 2)) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => -m / x - b / (2 * x ^ 2))
  · intro x hx
    rw [uIcc_of_le hlu] at hx
    have hx₀ := (hl.trans_le hx.1).ne'
    have hden : 2 * x ^ 2 ≠ 0 := by positivity
    have h := (((hasDerivAt_id x).inv hx₀).const_mul (-m)).sub
      (((((hasDerivAt_id x).pow 2).const_mul 2).inv hden).const_mul b)
    convert h using 1
    · ext z
      simp [div_eq_mul_inv]
    · simp only [id_eq, Pi.pow_apply]
      field_simp
      ring
  · apply ContinuousOn.intervalIntegrable
    have hnum : Continuous (fun x : ℝ => m * x + b) := by fun_prop
    have hden : Continuous (fun x : ℝ => x ^ 3) := by fun_prop
    apply hnum.continuousOn.div hden.continuousOn
    rw [uIcc_of_le hlu]
    intro x hx
    exact pow_ne_zero _ (hl.trans_le hx.1).ne'

private theorem integral_centered_hat {k : ℝ} (hk : 1 < k) :
    (∫ x in k - 1..k + 1, max (1 - |x - k|) 0 / x ^ 3) =
      1 / (k * (k ^ 2 - 1)) := by
  have hk₀ : 0 < k := by linarith
  have hlo : k - 1 ≤ k := by linarith
  have hhi : k ≤ k + 1 := by linarith
  have hleft : (∫ x in k - 1..k, max (1 - |x - k|) 0 / x ^ 3) =
      ∫ x in k - 1..k, (1 * x + (1 - k)) / x ^ 3 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hlo] at hx
    have hx₁ : x - k ≤ 0 := sub_nonpos.mpr hx.2
    change max (1 - |x - k|) 0 / x ^ 3 = (1 * x + (1 - k)) / x ^ 3
    rw [abs_of_nonpos hx₁, max_eq_left (by linarith [hx.1])]
    congr 1
    ring
  have hright : (∫ x in k..k + 1, max (1 - |x - k|) 0 / x ^ 3) =
      ∫ x in k..k + 1, ((-1) * x + (k + 1)) / x ^ 3 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hhi] at hx
    have hx₁ : 0 ≤ x - k := sub_nonneg.mpr hx.1
    change max (1 - |x - k|) 0 / x ^ 3 = ((-1) * x + (k + 1)) / x ^ 3
    rw [abs_of_nonneg hx₁, max_eq_left (by linarith [hx.2])]
    congr 1
    ring
  have hint {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
      IntervalIntegrable (fun x => max (1 - |x - k|) 0 / x ^ 3) volume l u := by
    apply ContinuousOn.intervalIntegrable
    have hnum : Continuous (fun x : ℝ => max (1 - |x - k|) 0) := by fun_prop
    have hden : Continuous (fun x : ℝ => x ^ 3) := by fun_prop
    apply hnum.continuousOn.div hden.continuousOn
    rw [uIcc_of_le hlu]
    exact fun x hx => pow_ne_zero _ (hl.trans_le hx.1).ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint (sub_pos.mpr hk) hlo) (hint hk₀ hhi), hleft, hright,
    integral_affine_div_cube (sub_pos.mpr hk) hlo, integral_affine_div_cube hk₀ hhi]
  have hn : k ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [hk₀.ne', (sub_pos.mpr hk).ne', show k + 1 ≠ 0 by positivity]
  ring

/-- The weighted integral of one Fejér hat above the unit frequency,
with the exact coefficient in the proof of the Bernstein lower bound. -/
theorem bernstein_hat_weight {d k : ℕ} (hd : 1 ≤ d) (hk : d + 1 ≤ k) :
    (∫ s in Ioi (1 : ℝ), max (1 - |(d : ℝ) * s - (k : ℝ)|) 0 / s ^ 3) =
      (d : ℝ) ^ 2 / ((k : ℝ) * ((k : ℝ) ^ 2 - 1)) := by
  let D : ℝ := d
  let K : ℝ := k
  have hD : 0 < D := by
    change (0 : ℝ) < (d : ℝ)
    exact_mod_cast (show 0 < d by omega)
  have hDK : D + 1 ≤ K := by
    change (d : ℝ) + 1 ≤ (k : ℝ)
    exact_mod_cast hk
  have hK : 1 < K := by linarith
  let F (x : ℝ) := max (1 - |x - K|) 0 / x ^ 3
  have hsupp : Function.support F ⊆ Ioc (K - 1) (K + 1) := by
    intro x hx
    by_contra h
    have hh : 1 ≤ |x - K| := by
      rw [mem_Ioc, not_and_or] at h
      rcases h with ha | hb
      · rw [abs_of_nonpos (by linarith [le_of_not_gt ha])]
        linarith [le_of_not_gt ha]
      · rw [abs_of_nonneg (by linarith [lt_of_not_ge hb])]
        linarith [lt_of_not_ge hb]
    exact hx (by simp [F, max_eq_right (sub_nonpos.mpr hh)])
  have hzero : (∫ x in Ioi D, F x) = (∫ x in Ioc (K - 1) (K + 1), F x) := by
    have hsub : Ioc (K - 1) (K + 1) ⊆ Ioi D :=
      fun _ hx => lt_of_le_of_lt (show D ≤ K - 1 by linarith) hx.1
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1
    funext x
    by_cases hx : x ∈ Ioc (K - 1) (K + 1)
    · simp [hx, hsub hx]
    · have he : F x = 0 := by
        by_contra hn
        exact hx (hsupp hn)
      simp [hx, he]
  have hscale : (fun s : ℝ => max (1 - |D * s - K|) 0 / s ^ 3) =
      fun s => D ^ 3 * F (D * s) := by
    funext s
    by_cases hs : s = 0
    · simp [hs, F]
    · simp only [F]
      field_simp
  change (∫ s in Ioi (1 : ℝ), max (1 - |D * s - K|) 0 / s ^ 3) =
    D ^ 2 / (K * (K ^ 2 - 1))
  rw [hscale, integral_const_mul, integral_comp_mul_left_Ioi F 1 hD, mul_one, smul_eq_mul,
    hzero, ← intervalIntegral.integral_of_le (by linarith : K - 1 ≤ K + 1)]
  change D ^ 3 * (D⁻¹ * (∫ x in K - 1..K + 1, max (1 - |x - K|) 0 / x ^ 3)) = _
  rw [integral_centered_hat hK]
  field_simp

private theorem bernstein_weight_telescopes {k : ℝ} (hk : 0 < k) :
    1 / ((k + 1) * ((k + 1) ^ 2 - 1)) =
      1 / (2 * k * (k + 1)) - 1 / (2 * (k + 1) * (k + 2)) := by
  have h₁ : 0 < k + 1 := by positivity
  have h₂ : 0 < k + 2 := by positivity
  have hsq : 0 < (k + 1) ^ 2 - 1 := by nlinarith
  field_simp [hk.ne', h₁.ne', h₂.ne', hsq.ne']
  ring

private theorem bernstein_weight_partial_sum {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (∑ j ∈ Finset.range n, 1 / ((d + j + 1) * ((d + j + 1) ^ 2 - 1))) =
      1 / (2 * d * (d + 1)) - 1 / (2 * (d + n) * (d + n + 1)) := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [Finset.sum_range_succ, hn, bernstein_weight_telescopes (by positivity : 0 < d + (n : ℝ))]
    push_cast
    ring

/-- The telescoping sum of the high-frequency coefficients in the proof
of the Bernstein upper bound. Index `j = 0` corresponds to `k = d + 1`. -/
theorem bernstein_weight_tail {d : ℕ} (hd : 1 ≤ d) :
    (∑' j : ℕ, 1 / (((d : ℝ) + j + 1) * (((d : ℝ) + j + 1) ^ 2 - 1))) =
      1 / (2 * (d : ℝ) * ((d : ℝ) + 1)) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hnonneg (j : ℕ) :
      0 ≤ 1 / (((d : ℝ) + j + 1) * (((d : ℝ) + j + 1) ^ 2 - 1)) := by
    have hpos : 0 < (d : ℝ) + (j : ℝ) := by positivity
    have hsq : 0 ≤ ((d : ℝ) + (j : ℝ) + 1) ^ 2 - 1 := by nlinarith
    positivity
  apply HasSum.tsum_eq
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  simp_rw [bernstein_weight_partial_sum hd']
  have h₁ : Tendsto (fun n : ℕ => (d : ℝ) + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n : ℕ => (d : ℝ) + n + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ h₁
  have hden : Tendsto (fun n : ℕ => 2 * ((d : ℝ) + n) * ((d : ℝ) + n + 1)) atTop atTop :=
    (h₁.const_mul_atTop (by norm_num)).atTop_mul_atTop₀ h₂
  have hinv := tendsto_inv_atTop_zero.comp hden
  simpa only [one_div, Function.comp_apply, sub_zero] using
    hinv.const_sub (1 / (2 * (d : ℝ) * ((d : ℝ) + 1)))

run_cmd do
  for result in #[``bernstein_hat_weight, ``bernstein_weight_tail] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
