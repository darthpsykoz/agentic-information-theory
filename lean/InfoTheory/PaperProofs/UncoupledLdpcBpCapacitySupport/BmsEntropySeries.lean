import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.BmsObservation
import InfoTheory.Bridge.MrsGerber
import InfoTheory.Known.Channels
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The exact entropy moment series on actual binary-output laws. -/

open MeasureTheory Filter Finset
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity

/-- The manuscript's coefficient $c_{n+1}$ of the $(2n+2)$-nd posterior moment. -/
noncomputable def entropyCoefficient (n : ℕ) : ℝ :=
  1 / (Real.log 2 * (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))

theorem entropyCoefficient_nonneg (n : ℕ) : 0 ≤ entropyCoefficient n := by
  unfold entropyCoefficient
  positivity

private theorem summable_entropyCoefficient : Summable entropyCoefficient := by
  have h : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)^2) 1).mpr
        (Real.summable_one_div_nat_pow (p := 2).mpr (by norm_num))
  have hg := h.mul_left (1 / Real.log 2)
  refine hg.of_nonneg_of_le entropyCoefficient_nonneg ?_
  intro n
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  unfold entropyCoefficient
  rw [mul_one_div, div_div]
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  have hb : ((n : ℝ) + 1)^2 ≤ (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) := by
    nlinarith only [sq_nonneg (n : ℝ), hn]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb hl.le

private theorem binEntropy_reliability_interior {d : ℝ} (h₀ : 0 ≤ d) (h₁ : d < 1) :
    (Real.log (1 - d^2) / 2 + d / 2 * (Real.log (1 + d) - Real.log (1 - d))) /
      Real.log 2 = 1 - InfoTheory.binaryEntropy ((1 - d) / 2) := by
  let p := (1 - d) / 2
  have hp₀ : 0 ≤ p := by dsimp [p]; positivity
  have hp₁ : p ≤ 1 := by dsimp [p]; linarith
  have hplus : 0 < 1 + d := by linarith
  have hminus : 0 < 1 - d := by linarith
  have hlogp : Real.log p = Real.log (1 - d) - Real.log 2 := Real.log_div hminus.ne' (by norm_num)
  have hlogq : Real.log (1 - p) = Real.log (1 + d) - Real.log 2 := by
    rw [show 1 - p = (1 + d) / 2 by dsimp [p]; ring, Real.log_div hplus.ne' (by norm_num)]
  have hlogm : Real.log (1 - d^2) = Real.log (1 + d) + Real.log (1 - d) := by
    rw [show 1 - d^2 = (1 + d) * (1 - d) by ring, Real.log_mul hplus.ne' hminus.ne']
  change _ = 1 - InfoTheory.binaryEntropy p
  rw [hlogm, InfoTheory.Known.binaryEntropy_eq_binEntropy_div hp₀ hp₁]
  unfold Real.binEntropy
  rw [Real.log_inv, Real.log_inv, hlogp, hlogq]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  dsimp [p]
  ring

private theorem hasSum_entropyKernel_interior {d : ℝ} (h₀ : 0 ≤ d) (h₁ : d < 1) :
    HasSum (fun n : ℕ => entropyCoefficient n * d^(2 * (n + 1)))
      (1 - InfoTheory.binaryEntropy ((1 - d) / 2)) := by
  have hd : |d| < 1 := by rwa [abs_of_nonneg h₀]
  have hs : |d^2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith only [mul_pos (sub_pos.mpr h₁) (show 0 < 1 + d by positivity)]
  have hodd := (Real.hasSum_log_sub_log_of_abs_lt_one hd).mul_left (d / 2)
  have heven := (Real.hasSum_pow_div_log_of_abs_lt_one hs).mul_left (1 / 2)
  have h := ((hodd.sub heven).div_const (Real.log 2))
  rw [show (d / 2 * (Real.log (1 + d) - Real.log (1 - d)) - 1 / 2 * -Real.log (1 - d^2)) /
    Real.log 2 = 1 - InfoTheory.binaryEntropy ((1 - d) / 2) from
      (by rw [← binEntropy_reliability_interior h₀ h₁]; ring)] at h
  refine h.congr_fun ?_
  intro n
  have hoddPow : d * d^(2 * n + 1) = d^(2 * (n + 1)) := by
    rw [← pow_succ']
    congr 1
  have hevenPow : (d^2)^(n + 1) = d^(2 * (n + 1)) := by rw [pow_mul]
  simp only [hevenPow, entropyCoefficient]
  rw [show d / 2 * (2 * (1 / (2 * (n : ℝ) + 1)) * d^(2 * n + 1)) =
      d * d^(2 * n + 1) / (2 * (n : ℝ) + 1) by ring, hoddPow]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
    show (2 * (n : ℝ) + 1) ≠ 0 by positivity,
    show (2 * (n : ℝ) + 2) ≠ 0 by positivity,
    show (n : ℝ) + 1 ≠ 0 by positivity]
  ring

private theorem entropyKernel_bound (n : ℕ) {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    ‖entropyCoefficient n * d^(2 * (n + 1))‖ ≤ entropyCoefficient n := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (entropyCoefficient_nonneg n) (pow_nonneg hd.1 _))]
  exact mul_le_of_le_one_right (entropyCoefficient_nonneg n) (pow_le_one₀ hd.1 hd.2)

/-- The exact entropy expansion, including the noiseless endpoint. -/
theorem hasSum_entropyKernel {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => entropyCoefficient n * d^(2 * (n + 1)))
      (1 - InfoTheory.binaryEntropy ((1 - d) / 2)) := by
  have hcont₁ : ContinuousOn (fun d : ℝ => ∑' n : ℕ,
      entropyCoefficient n * d^(2 * (n + 1))) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_tsum (fun n => ((continuous_pow (2 * (n + 1))).const_mul _).continuousOn)
      summable_entropyCoefficient (fun n _ hx => entropyKernel_bound n hx)
  have hcont₂ : ContinuousOn (fun d : ℝ => 1 - InfoTheory.binaryEntropy ((1 - d) / 2))
      (Set.Icc (0 : ℝ) 1) := by
    have hc : Continuous (fun d : ℝ => (1 - d) / 2) := by fun_prop
    refine continuousOn_const.sub (InfoTheory.Bridge.binaryEntropy_continuousOn.comp hc.continuousOn ?_)
    intro x hx
    exact ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
  let u : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 1) := by
    have h := ((tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1).comp
      (tendsto_add_atTop_nat 1)).const_sub 1
    simpa [u, Function.comp_def] using h
  have hu₀ (n : ℕ) : 0 ≤ u n := by
    dsimp [u]
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hu₁ (n : ℕ) : u n < 1 := sub_lt_self _ (by positivity)
  have heqOne : (∑' n : ℕ, entropyCoefficient n * (1 : ℝ)^(2 * (n + 1))) =
      1 - InfoTheory.binaryEntropy ((1 - 1) / 2) := by
    have hwithin : Tendsto u atTop (𝓝[Set.Icc (0 : ℝ) 1] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall fun n => ⟨hu₀ n, (hu₁ n).le⟩⟩
    have hm : (1 : ℝ) ∈ Set.Icc 0 1 := by simp
    have hleft := (hcont₁ 1 hm).tendsto.comp hwithin
    have hright := (hcont₂ 1 hm).tendsto.comp hwithin
    exact tendsto_nhds_unique (hleft.congr (fun n =>
      (hasSum_entropyKernel_interior (hu₀ n) (hu₁ n)).tsum_eq)) hright
  rcases hd.2.lt_or_eq with hl | rfl
  · exact hasSum_entropyKernel_interior hd.1 hl
  · have hsum : Summable (fun n : ℕ => entropyCoefficient n * (1 : ℝ)^(2 * (n + 1))) := by
      simpa only [one_pow, mul_one] using summable_entropyCoefficient
    exact heqOne ▸ hsum.hasSum

/-- The coefficients sum to one. -/
theorem hasSum_entropyCoefficient : HasSum entropyCoefficient 1 := by
  simpa [InfoTheory.binaryEntropy, InfoTheory.negPLogP, InfoTheory.log2] using
    hasSum_entropyKernel (show (1 : ℝ) ∈ Set.Icc 0 1 by simp)

namespace BinaryObservation

/-- The first formula of Lemma 2 for the actual posterior moments of any binary-input channel. -/
theorem hasSum_entropy_moment {Y : Type*} [MeasurableSpace Y] (a : BinaryObservation Y) :
    HasSum (fun n : ℕ => entropyCoefficient n * a.moment (n + 1)) (1 - a.entropy) := by
  let F (n : ℕ) (y : Y) := entropyCoefficient n * a.reliability y^(2 * (n + 1))
  have h := hasSum_integral_of_dominated_convergence (μ := a.outputLaw)
    (F := F) (f := fun y => 1 - InfoTheory.binaryEntropy ((1 - a.reliability y) / 2))
    (fun n (_ : Y) => entropyCoefficient n)
    (fun n => ((a.measurable_reliability.pow_const _).const_mul _).aestronglyMeasurable)
    (fun n => a.reliability_unit.mono (fun _ hy => entropyKernel_bound n hy))
    (Eventually.of_forall fun _ => summable_entropyCoefficient)
    (integrable_const _) (a.reliability_unit.mono fun _ hy => hasSum_entropyKernel hy)
  have heq n : (∫ y, F n y ∂a.outputLaw) = entropyCoefficient n * a.moment (n + 1) := by
    unfold F moment
    rw [integral_const_mul]
  have havg : (∫ y, 1 - InfoTheory.binaryEntropy ((1 - a.reliability y) / 2) ∂a.outputLaw) =
      1 - a.entropy := by
    rw [integral_sub (integrable_const _) a.integrable_entropyKernel, integral_const,
      probReal_univ, one_smul, entropy]
  rw [havg] at h
  exact h.congr_fun (fun n => (heq n).symm)

/-- The harmonic entropy bound of Lemma 4 on the actual fair-input law.
The factor $1 / \ln 2$ is the manuscript's $2c_1$. -/
theorem entropy_le_harmonic_moment {Y : Type*} [MeasurableSpace Y] (a : BinaryObservation Y)
    (hr₀ : 0 < a.moment 1) (hr₁ : a.moment 1 < 1) :
    a.entropy ≤ (1 / Real.log 2) * (1 - a.moment 1) *
      (∑' n : ℕ, a.moment 1 ^ n / ((n : ℝ) + 1)) := by
  let r := a.moment 1
  let C := 1 / Real.log 2
  let u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hC : 0 < C := one_div_pos.mpr (Real.log_pos (by norm_num))
  have hu (n : ℕ) : 0 ≤ u n := by dsimp [u]; positivity
  have hcoeff (n : ℕ) : entropyCoefficient n ≤ C * (u n - u (n + 1)) := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hu' : u n - u (n + 1) = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      simp only [u, Nat.cast_add, Nat.cast_one]
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity,
        show (n : ℝ) + 1 + 1 ≠ 0 by positivity, show (n : ℝ) + 2 ≠ 0 by positivity]
      ring
    rw [hu']
    unfold entropyCoefficient C
    rw [mul_one_div, div_div]
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    have h : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) := by
      nlinarith only [hn, sq_nonneg (n : ℝ)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (Real.log_pos (by norm_num)).le
  have htel (N : ℕ) : (∑ n ∈ range N, (u n - u (n + 1)) * (1 - r^(n + 1))) =
      (1 - r) * (∑ n ∈ range N, r^n / ((n : ℝ) + 1)) - u N * (1 - r^N) := by
    induction N with
    | zero => simp
    | succ N hN =>
      rw [sum_range_succ, sum_range_succ, hN, pow_succ r N]
      change _ = (1 - r) * ((∑ n ∈ range N, r^n / ((n : ℝ) + 1)) + r^N / ((N : ℝ) + 1)) -
        u (N + 1) * (1 - r^N * r)
      rw [div_eq_mul_inv, ← one_div, ← show u N = 1 / ((N : ℝ) + 1) from rfl]
      ring
  have hh : HasSum (fun n : ℕ => entropyCoefficient n * (1 - a.moment (n + 1))) a.entropy := by
    convert hasSum_entropyCoefficient.sub a.hasSum_entropy_moment using 1 <;> simp [mul_sub]
  have hsum : Summable (fun n : ℕ => r^n / ((n : ℝ) + 1)) := by
    refine (summable_geometric_of_lt_one hr₀.le hr₁).of_nonneg_of_le (fun n => by positivity) ?_
    intro n
    exact div_le_self (pow_nonneg hr₀.le _) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  refine le_of_tendsto_of_tendsto' hh.tendsto_sum_nat (hsum.hasSum.mul_left (C * (1 - r))).tendsto_sum_nat ?_
  intro N
  rw [← mul_sum, mul_assoc]
  calc
    _ ≤ ∑ n ∈ range N, (C * (u n - u (n + 1))) * (1 - r^(n + 1)) := by
      apply sum_le_sum
      intro n _
      have hv : 0 ≤ 1 - r^(n + 1) := sub_nonneg.mpr (pow_le_one₀ hr₀.le hr₁.le)
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (a.moment_one_pow_le (n + 1)) _)
        (entropyCoefficient_nonneg n)).trans (mul_le_mul_of_nonneg_right (hcoeff n) hv)
    _ = C * ((1 - r) * (∑ n ∈ range N, r^n / ((n : ℝ) + 1)) - u N * (1 - r^N)) := by
      simp_rw [mul_assoc]
      rw [← mul_sum, htel]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_self _ (mul_nonneg (hu N) (sub_nonneg.mpr (pow_le_one₀ hr₀.le hr₁.le)))) hC.le

end BinaryObservation

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity
