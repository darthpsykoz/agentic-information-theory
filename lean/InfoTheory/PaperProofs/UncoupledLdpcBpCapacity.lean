import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.VariableDescent
import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.RateAsymptotic
import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.DegreeScaling
import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.BmsThreshold
import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.BmsSpanningFamilies
import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.BmsLikelihood
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-! Entropy, convolution, and scalar steps for uncoupled LDPC density evolution. -/

open Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity

/-- The scalar convergence implication in the proof of Theorem 1(1), given
the one-step entropy descent and the entropy bound by the first moment. -/
theorem entropyConvergesOfDescent (H r : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    {m : ℕ} (hm : 1 ≤ m) (hr : ∀ n, r n ∈ Set.Icc 0 1)
    (hH : ∀ n, 0 ≤ H n ∧ H n ≤ Real.sqrt (1 - r n))
    (hstep : ∀ n, δ * (1 - r n ^ m) ≤ H n - H (n + 1)) :
    Tendsto r atTop (𝓝 1) ∧ Tendsto H atTop (𝓝 0) := by
  have hp (n : ℕ) : r n ^ m ≤ r n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, pow_one]
    exact mul_le_of_le_one_right (hr n).1 (pow_le_one₀ (hr n).1 (hr n).2)
  have hbound (n : ℕ) : δ * (1 - r n) ≤ H n - H (n + 1) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (hp n) 1) hδ.le).trans (hstep n)
  have hanti : Antitone H := antitone_nat_of_succ_le fun n => by
    have hnonneg := mul_nonneg hδ.le (sub_nonneg.mpr (hr n).2)
    linarith [hbound n]
  have hlim : Tendsto H atTop (𝓝 (⨅ n, H n)) :=
    tendsto_atTop_ciInf hanti ⟨0, Set.forall_mem_range.mpr fun n => (hH n).1⟩
  have hdiff : Tendsto (fun n => H n - H (n + 1)) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_apply] using hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  have hupper : Tendsto (fun n => (H n - H (n + 1)) / δ) atTop (𝓝 0) := by
    simpa using hdiff.div_const δ
  have hgap : Tendsto (fun n => 1 - r n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n => sub_nonneg.mpr (hr n).2)
      (fun n => (le_div_iff₀ hδ).mpr (by simpa [mul_comm] using hbound n))
  constructor
  · simpa using hgap.const_sub 1
  · have hsqrt : Tendsto (fun n => Real.sqrt (1 - r n)) atTop (𝓝 0) := by
      have hcont : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt
      rw [Real.sqrt_zero] at hcont
      exact hcont.comp hgap
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
      (fun n => (hH n).1) (fun n => (hH n).2)

/-- The geometric truncation inequality of Lemma 4, indexed from zero. -/
theorem harmonicGeometricTruncation {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (M : ℕ) :
    (1 - r ^ M) * (∑' n : ℕ, r ^ n / (n + 1)) ≤
      ∑ n ∈ Finset.range M, r ^ n / (n + 1) := by
  let a (n : ℕ) : ℝ := r ^ n / (n + 1)
  change (1 - r ^ M) * (∑' n, a n) ≤ ∑ n ∈ Finset.range M, a n
  have hsum : Summable a := (summable_geometric_of_lt_one hr.le hr1).of_nonneg_of_le
    (fun n => by dsimp [a]; positivity)
    (fun n => by
      dsimp [a]
      apply div_le_self (pow_nonneg hr.le _)
      exact le_add_of_nonneg_left (Nat.cast_nonneg n))
  have htail : (∑' n, a (n + M)) ≤ r ^ M * (∑' n, a n) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) ((summable_nat_add_iff M).2 hsum)
      (hsum.mul_left _)
    dsimp [a]
    rw [pow_add, mul_comm (r ^ n), mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le _)
    apply div_le_div_of_nonneg_left (pow_nonneg hr.le _) (by positivity)
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) M]
  have hsplit := hsum.sum_add_tsum_nat_add M
  rw [sub_mul, sub_le_iff_le_add]
  linarith

/-- The entropy-gain series after applying the check distribution polynomial
to the moments. The coefficients and moments are indexed starting at zero. -/
noncomputable def checkMomentGain (R : ℝ) (j₀ m : ℕ) (c r : ℕ → ℝ) : ℝ :=
  ∑' n, c n * (1 - r n) * checkPolynomial R j₀ m (r n)

private theorem summable_weightedGain {c r : ℕ → ℝ} (hc : Summable c)
    (hc₀ : ∀ n, 0 ≤ c n) (hr : ∀ n, r n ∈ Set.Icc (0 : ℝ) 1)
    (j₀ m : ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) :
    Summable (fun n => c n * (1 - r n) * ∑ j ∈ range m, w j * r n ^ (j₀ + j)) := by
  apply (hc.mul_right (∑ j ∈ range m, w j)).of_nonneg_of_le
  · intro n
    exact mul_nonneg (mul_nonneg (hc₀ n) (sub_nonneg.mpr (hr n).2))
      (sum_nonneg fun j _ => mul_nonneg (hw j) (pow_nonneg (hr n).1 _))
  · intro n
    apply mul_le_mul
    · exact mul_le_of_le_one_right (hc₀ n) (sub_le_self _ (hr n).1)
    · exact sum_le_sum fun j _ => mul_le_of_le_one_right (hw j) (pow_le_one₀ (hr n).1 (hr n).2)
    · exact sum_nonneg fun j _ => mul_nonneg (hw j) (pow_nonneg (hr n).1 _)
    · exact hc₀ n

/-- The check-side inequality of Lemma 5 for the exact gain series and the
harmonic entropy estimate of Lemma 4. The BMS moment representation and
its entropy estimate enter explicitly. -/
theorem checkMomentGain_lower_from_harmonic {R : ℝ} (hR : 0 < R)
    {j₀ m : ℕ} (hj₀ : 1 ≤ j₀) (hm : 0 < m)
    {c r : ℕ → ℝ} (hc : HasSum c 1) (hc₀ : ∀ n, 0 ≤ c n)
    (hc₁ : c 0 = firstEntropyCoefficient)
    (hr₀ : R ≤ r 0) (hr₁ : r 0 ≤ 1)
    (hr : ∀ n, 0 ≤ r n ∧ r n ≤ r 0)
    (hHarm : r 0 < 1 → (∑' n, c n * (1 - r n)) ≤
      2 * firstEntropyCoefficient * (1 - r 0) * ∑' n : ℕ, r 0 ^ n / (n + 1)) :
    1 - r 0 ^ m ≤ checkNormalizer R j₀ m * checkMomentGain R j₀ m c r := by
  let C := 2 * (j₀ : ℝ)^2 / R^j₀
  let w (j : ℕ) := C / ((j₀ : ℝ) + j)
  let f (n : ℕ) := c n * (1 - r n) * ∑ j ∈ range m, r n ^ (j₀ + j)
  let g (n : ℕ) := c n * (1 - r n) * ∑ j ∈ range m, w j * r n ^ (j₀ + j)
  let H := ∑' n, c n * (1 - r n)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hw (j : ℕ) : 0 ≤ w j := div_nonneg hC (by positivity)
  have hrI (n : ℕ) : r n ∈ Set.Icc (0 : ℝ) 1 := ⟨(hr n).1, (hr n).2.trans hr₁⟩
  have hrpos := hR.trans_le hr₀
  have hf : Summable f := by
    simpa [f] using summable_weightedGain hc.summable hc₀ hrI j₀ m (fun _ => 1) (fun _ => zero_le_one)
  have hg : Summable g := summable_weightedGain hc.summable hc₀ hrI j₀ m w hw
  have hgn (n : ℕ) : 0 ≤ g n := by
    exact mul_nonneg (mul_nonneg (hc₀ n) (sub_nonneg.mpr (hrI n).2))
      (sum_nonneg fun j _ => mul_nonneg (hw j) (pow_nonneg (hr n).1 _))
  have hZ : 0 < checkNormalizer R j₀ m :=
    (Nat.cast_pos.mpr hm).trans_le (checkNormalizer_ge hR j₀ m)
  have heq : checkNormalizer R j₀ m * checkMomentGain R j₀ m c r = (∑' n, f n) + ∑' n, g n := by
    unfold checkMomentGain
    rw [← tsum_mul_left, ← hf.tsum_add hg]
    congr 1
    funext n
    unfold checkPolynomial
    have he : (∑ j ∈ range m, checkWeight R j₀ j * r n ^ (j₀ + j)) =
        (∑ j ∈ range m, r n ^ (j₀ + j)) + ∑ j ∈ range m, w j * r n ^ (j₀ + j) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      dsimp [checkWeight, w, C]
      ring
    rw [he]
    dsimp [f, g]
    field_simp [hZ.ne']
  rw [heq]
  rcases hr₁.eq_or_lt with hr' | hr'
  · have hfn : ∀ n, 0 ≤ f n := fun n =>
      mul_nonneg (mul_nonneg (hc₀ n) (sub_nonneg.mpr (hrI n).2))
        (sum_nonneg fun _ _ => pow_nonneg (hr n).1 _)
    rw [hr', one_pow, sub_self]
    exact add_nonneg (tsum_nonneg hfn) (tsum_nonneg hgn)
  have hgap : 0 ≤ 1 - r 0 ^ m := sub_nonneg.mpr (pow_le_one₀ hrpos.le hr₁)
  have hHs : Summable (fun n => c n * (1 - r n)) := hc.summable.of_nonneg_of_le
    (fun n => mul_nonneg (hc₀ n) (sub_nonneg.mpr (hrI n).2))
    (fun n => mul_le_of_le_one_right (hc₀ n) (sub_le_self _ (hr n).1))
  have hH₀ : 0 ≤ H := tsum_nonneg fun n => mul_nonneg (hc₀ n) (sub_nonneg.mpr (hrI n).2)
  have hflat : (1 - r 0 ^ m) * (1 - (j₀ : ℝ) * H) ≤ ∑' n, f n := by
    have hseries := (hc.summable.sub (hHs.mul_left (j₀ : ℝ))).mul_left (1 - r 0 ^ m)
    have he : (∑' n, (1 - r 0 ^ m) * (c n - (j₀ : ℝ) * (c n * (1 - r n)))) =
        (1 - r 0 ^ m) * (1 - (j₀ : ℝ) * H) := by
      rw [tsum_mul_left, hc.summable.tsum_sub (hHs.mul_left _), hc.tsum_eq, tsum_mul_left]
    rw [← he]
    refine hseries.tsum_le_tsum ?_ hf
    intro n
    have hn := hrI n
    have hpow : 1 - (j₀ : ℝ) * (1 - r n) ≤ r n ^ j₀ := by
      have h := (show ∑ j ∈ range j₀, r n ^ j ≤ (j₀ : ℝ) by
        simpa using sum_le_sum (fun j (_ : j ∈ range j₀) => pow_le_one₀ hn.1 hn.2))
      have hb := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hn.2)
      rw [geom_sum_mul_neg] at hb
      linarith
    have htel : f n = c n * (r n ^ j₀ * (1 - r n ^ m)) := by
      dsimp [f]
      simp_rw [pow_add]
      rw [← mul_sum, ← geom_sum_mul_neg]
      ring
    rw [htel]
    calc
      _ = (c n * (1 - (j₀ : ℝ) * (1 - r n))) * (1 - r 0 ^ m) := by ring
      _ ≤ (c n * r n ^ j₀) * (1 - r 0 ^ m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (hc₀ n)) hgap
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hn.1 (hr n).2 _) _)
          (mul_nonneg (hc₀ n) (pow_nonneg hn.1 _))
  have hharm : ((j₀ : ℝ) * H) * (1 - r 0 ^ m) ≤ ∑' n, g n := by
    have hj : (0 : ℝ) < j₀ := Nat.cast_pos.mpr hj₀
    have ht : (2 * (j₀ : ℝ)) ≤ C * r 0 ^ j₀ / (j₀ : ℝ) := by
      apply (le_div_iff₀ hj).mpr
      have h := pow_le_pow_left₀ hR.le hr₀ j₀
      have hcoef := mul_le_mul_of_nonneg_left h hC
      have he : C * R^j₀ = 2 * (j₀ : ℝ)^2 := by
        unfold C
        exact div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')
      rw [he] at hcoef
      nlinarith
    have hs : (2 * (j₀ : ℝ)) * (∑ j ∈ range m, r 0 ^ j / (j + 1)) ≤
        ∑ j ∈ range m, w j * r 0 ^ (j₀ + j) := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      have he : ((j₀ : ℝ) + j) ≤ (j₀ : ℝ) * (j + 1) := by
        have hl := mul_nonneg (sub_nonneg.mpr (show (1 : ℝ) ≤ j₀ by exact_mod_cast hj₀))
          (Nat.cast_nonneg (α := ℝ) j)
        nlinarith
      calc
        _ ≤ (C * r 0 ^ j₀ / (j₀ : ℝ)) * (r 0 ^ j / (j + 1)) :=
          mul_le_mul_of_nonneg_right ht (by positivity)
        _ = C / ((j₀ : ℝ) * (j + 1)) * r 0 ^ (j₀ + j) := by
          rw [pow_add]
          field_simp [hj.ne', show (j : ℝ) + 1 ≠ 0 by positivity]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hC (by positivity) he) (pow_nonneg hrpos.le _)
    have hcg : 0 ≤ c 0 * (1 - r 0) := mul_nonneg (hc₀ 0) (sub_nonneg.mpr hr₁)
    calc
      _ ≤ (j₀ : ℝ) * (2 * firstEntropyCoefficient * (1 - r 0) *
          (∑' n : ℕ, r 0 ^ n / (n + 1))) * (1 - r 0 ^ m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hHarm hr') hj.le) hgap
      _ = (c 0 * (1 - r 0)) * ((2 * (j₀ : ℝ)) *
          ((1 - r 0 ^ m) * ∑' n : ℕ, r 0 ^ n / (n + 1))) := by rw [hc₁]; ring
      _ ≤ g 0 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (harmonicGeometricTruncation hrpos hr' m) (by positivity)).trans hs) hcg
      _ ≤ _ := hg.le_tsum 0 (fun n _ => hgn n)
  linarith only [hflat, hharm]

/-- The scalar comparison that yields the one-step entropy descent and hence
convergence. Its hypotheses expose the two gain bounds and the degradation
comparison with the same check channel. -/
theorem entropyConvergesOfGainBounds (H r checkGain variableGain : ℕ → ℝ)
    {Z s : ℝ} {m M N : ℕ} (hZ : 0 < Z) (hm : 1 ≤ m) (hN : 0 < N)
    (hstrict : s * Z * (M : ℝ) / (m : ℝ) < N)
    (hr : ∀ n, r n ∈ Set.Icc (0 : ℝ) 1)
    (hH : ∀ n, 0 ≤ H n ∧ H n ≤ Real.sqrt (1 - r n))
    (hcheck : ∀ n, (1 - r n ^ m) / Z ≤ checkGain n)
    (hvar : ∀ n, variableGain n ≤ s * (M : ℝ) / ((N : ℝ) * m) * (1 - r n ^ m))
    (hcomparison : ∀ n, checkGain n - variableGain n ≤ H n - H (n + 1)) :
    Tendsto r atTop (𝓝 1) ∧ Tendsto H atTop (𝓝 0) := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hd : 0 < 1 / Z - s * (M : ℝ) / ((N : ℝ) * m) := by
    apply sub_pos.mpr
    apply (div_lt_div_iff₀ (by positivity) hZ).mpr
    have h := (div_lt_iff₀ hm₀).mp hstrict
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  refine entropyConvergesOfDescent H r hd hm hr hH fun n => ?_
  calc
    _ = (1 - r n ^ m) / Z - s * (M : ℝ) / ((N : ℝ) * m) * (1 - r n ^ m) := by ring
    _ ≤ checkGain n - variableGain n := sub_le_sub (hcheck n) (hvar n)
    _ ≤ _ := hcomparison n

/-- Lemma 2 for the original conditional output measures. The moment sum
uses the coefficient at index $n+1$ and includes both endpoints. -/
theorem BinaryObservation.entropySeries_bhattacharyya {Y Z : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z] (a : BinaryObservation Y) (b : BinaryObservation Z) :
    HasSum (fun n : ℕ => entropyCoefficient n * a.moment (n + 1)) (1 - a.entropy) ∧
    HasSum entropyCoefficient 1 ∧
    a.entropy ≤ a.bhattacharyya ∧ a.bhattacharyya ≤ Real.sqrt (1 - a.moment 1) ∧
    (a.variableNode b).bhattacharyya = a.bhattacharyya * b.bhattacharyya ∧
    ∀ k : ℕ, 1 ≤ k → (a.check b).moment k = a.moment k * b.moment k :=
  ⟨a.hasSum_entropy_moment, hasSum_entropyCoefficient, a.entropy_le_bhattacharyya,
    a.bhattacharyya_le_sqrt_one_sub_moment, a.bhattacharyya_variable b, fun k _ => a.moment_check b k⟩

/-- The first indexed coefficient is the constant used in the descent estimate. -/
theorem entropyCoefficient_zero : entropyCoefficient 0 = firstEntropyCoefficient := by
  simp [entropyCoefficient, firstEntropyCoefficient, mul_comm]

/-- The two estimates in Lemma 4 on the paper's reliability moments. -/
theorem BinaryObservation.harmonicEntropy_geometricTruncation {Y : Type*}
    [MeasurableSpace Y] (a : BinaryObservation Y) (hr₀ : 0 < a.moment 1) (hr₁ : a.moment 1 < 1) :
    a.entropy ≤ 2 * firstEntropyCoefficient * (1 - a.moment 1) *
      (∑' n : ℕ, a.moment 1 ^ n / ((n : ℝ) + 1)) ∧
    ∀ (r : ℝ), 0 < r → r < 1 → ∀ M : ℕ, 1 ≤ M →
      (1 - r^M) * (∑' n : ℕ, r ^ n / ((n : ℝ) + 1)) ≤
        ∑ n ∈ range M, r ^ n / ((n : ℝ) + 1) := by
  refine ⟨?_, fun r h₀ h₁ M _ => harmonicGeometricTruncation h₀ h₁ M⟩
  have h : 2 * firstEntropyCoefficient = 1 / Real.log 2 := by
    unfold firstEntropyCoefficient
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rw [h]
  exact a.entropy_le_harmonic_moment hr₀ hr₁


namespace BinaryObservation

universe v
variable {Y : Type v} [MeasurableSpace Y]

private theorem normalizedCheckWeight_nonneg {R : ℝ} (hR : 0 < R)
    (j₀ m i : ℕ) : 0 ≤ checkWeight R j₀ i / checkNormalizer R j₀ m := by
  have hz : 0 ≤ checkNormalizer R j₀ m :=
    (Nat.cast_nonneg m).trans (checkNormalizer_ge hR j₀ m)
  exact div_nonneg (by unfold checkWeight; positivity) hz

private theorem sum_lifted_fin {m : ℕ} (f : ℕ → ℝ) :
    (∑ i : ULift.{v} (Fin m), f i.down.val) = ∑ i ∈ range m, f i :=
  (Equiv.sum_comp (Equiv.ulift : ULift.{v} (Fin m) ≃ Fin m) (fun i : Fin m => f i.val)).trans
    (Fin.sum_univ_eq_sum_range f m)

/-- The normalized check degree law of the manuscript, with `m = M - j₀ + 1`
nonzero branches and exponents from `j₀` to `M`. -/
noncomputable def checkDegreeLaw {R : ℝ} (hR : 0 < R) {j₀ m : ℕ}
    (hm : 0 < m) : DegreeLaw (ULift.{v} (Fin m)) where
  shift i := j₀ + (i.down : ℕ) - 1
  weight i := ENNReal.ofReal (checkWeight R j₀ i.down / checkNormalizer R j₀ m)
  total := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i (_ : i ∈ univ) =>
      normalizedCheckWeight_nonneg hR j₀ m (i.down : Fin m)), ← sum_div]
    rw [sum_lifted_fin (checkWeight R j₀)]
    change ENNReal.ofReal (checkNormalizer R j₀ m / checkNormalizer R j₀ m) = 1
    have hz := (Nat.cast_pos.mpr hm).trans_le (checkNormalizer_ge hR j₀ m)
    rw [div_self hz.ne', ENNReal.ofReal_one]

/-- The polynomial evaluates the moment of the actual check update. -/
theorem moment_checkDegreeUpdate {R : ℝ} (hR : 0 < R) {j₀ m : ℕ}
    (hj₀ : 1 ≤ j₀) (hm : 0 < m) (a : BinaryObservation Y) (k : ℕ) :
    (checkUpdate (checkDegreeLaw (j₀ := j₀) hR hm) a).moment k =
      checkPolynomial R j₀ m (a.moment k) := by
  rw [checkUpdate, moment_mixture]
  calc
    _ = ∑ i : ULift.{v} (Fin m), (checkWeight R j₀ i.down * (a.moment k) ^ (j₀ + i.down)) /
          checkNormalizer R j₀ m := by
      apply sum_congr rfl
      intro i _
      rw [moment_checkPower]
      change (ENNReal.ofReal (checkWeight R j₀ i.down / checkNormalizer R j₀ m)).toReal *
        (a.moment k) ^ (j₀ + (i.down : ℕ) - 1 + 1) = _
      rw [ENNReal.toReal_ofReal (normalizedCheckWeight_nonneg hR j₀ m i.down),
        show j₀ + (i.down : ℕ) - 1 + 1 = j₀ + i.down by omega, div_mul_eq_mul_div]
    _ = _ := by
      rw [← sum_div, sum_lifted_fin (fun i => checkWeight R j₀ i * (a.moment k) ^ (j₀ + i)),
        checkPolynomial]

/-- The entropy bound and the gain lower bound in manuscript Lemma 5 for its
actual BMS check update. -/
theorem variableGain_checkDegreeUpdate_lower {R : ℝ} (hR : 0 < R) {j₀ m : ℕ}
    (hj₀ : 1 ≤ j₀) (hm : 0 < m) (a : BinaryObservation Y) (ha : a.IsOutputSymmetric)
    (hH : a.entropy ≤ 1 - R) :
    1 - a.moment 1 ^ m ≤
      checkNormalizer R j₀ m * a.variableGain (checkUpdate (checkDegreeLaw (j₀ := j₀) hR hm) a) := by
  let y := checkUpdate (checkDegreeLaw (j₀ := j₀) hR hm) a
  have hy : y.IsOutputSymmetric := checkUpdate_outputSymmetric _ a ha
  have hgain : a.variableGain y = checkMomentGain R j₀ m entropyCoefficient (fun n => a.moment (n + 1)) := by
    rw [← (a.hasSum_variableGain y hy).tsum_eq, checkMomentGain]
    congr 1
    funext n
    rw [show y.moment (n + 1) = _ from moment_checkDegreeUpdate hR hj₀ hm a (n + 1)]
  have hm1 : (1 - a.entropy) ≤ a.moment 1 := by
    have hSum := (hasSum_entropyCoefficient.mul_right (a.moment 1)).summable
    calc
      _ = ∑' n, entropyCoefficient n * a.moment (n + 1) := a.hasSum_entropy_moment.tsum_eq.symm
      _ ≤ ∑' n, entropyCoefficient n * a.moment 1 := a.hasSum_entropy_moment.summable.tsum_le_tsum
        (fun n => mul_le_mul_of_nonneg_left (a.moment_le_moment_one (by omega))
          (entropyCoefficient_nonneg n)) hSum
      _ = _ := by simpa only [one_mul] using (hasSum_entropyCoefficient.mul_right (a.moment 1)).tsum_eq
  have hRr : R ≤ a.moment 1 := (by linarith only [hH] : R ≤ 1 - a.entropy).trans hm1
  change 1 - a.moment 1 ^ m ≤ checkNormalizer R j₀ m * a.variableGain y
  rw [hgain]
  refine checkMomentGain_lower_from_harmonic hR hj₀ hm hasSum_entropyCoefficient
    entropyCoefficient_nonneg entropyCoefficient_zero hRr (a.moment_le_one 1)
    (fun n => ⟨a.moment_nonneg _, a.moment_le_moment_one (by omega)⟩) fun hr => ?_
  have hES := hasSum_entropyCoefficient.sub a.hasSum_entropy_moment
  have hent : HasSum (fun n => entropyCoefficient n * (1 - a.moment (n + 1))) a.entropy := by
    convert hES using 1
    · ext n
      ring
    · ring
  rw [hent.tsum_eq]
  exact (a.harmonicEntropy_geometricTruncation (hR.trans_le hRr) hr).1

/-- Lemma 6 for the actual check and variable updates in the manuscript. -/
theorem variableGain_mixedCheckUpdate_upper {Z : Type v} [MeasurableSpace Z]
    (c : BinaryObservation Y) (x : BinaryObservation Z) (hx : x.IsOutputSymmetric)
    {R s : ℝ} (hR : 0 < R) (hR₁ : R < 1) (hs : (1 - R) / 2 ≤ s) (hs₁ : s < 1 - R)
    (hc : c.entropy ≤ s) {j₀ m K N : ℕ} (hj₀ : 1 ≤ j₀) (hm : 0 < m)
    (hK : 2 ≤ K) (hN : 0 < N)
    (hKpow : (2 : ℝ) ^ (1 - (K : ℝ) / 2) ≤ (1 - R) / 2)
    (hKprod : 1 ≤ (K : ℝ) * firstEntropyCoefficient * ((1 - R) / 4)^2)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    let y := checkUpdate (checkDegreeLaw (j₀ := j₀) hR hm) x
    (variableUpdate (mixedVariableDegreeLaw K hN hθ) c y).variableGain y ≤
      s * ((j₀ + m - 1 : ℕ) : ℝ) / ((N : ℝ) * m) * (1 - x.moment 1 ^ m) := by
  intro y
  have hr : x.moment 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨x.moment_nonneg 1, x.moment_le_one 1⟩
  refine variableGain_mixedVariableUpdate_upper c y (checkUpdate_outputSymmetric _ x hx)
    (sub_pos.mpr hR₁) hs (by linarith only [hR, hs₁]) hc hr hK hN (by omega) (by omega)
    hKpow hKprod hθ ?_
  rw [show y.moment 1 = _ from moment_checkDegreeUpdate hR hj₀ hm x 1]
  exact checkPolynomial_ge_lastPower hR hr j₀ hm

/-- The finite universal decoding criterion, Theorem 1(1), on the actual
BMS density-evolution recursion. -/
theorem universalDecoding_finite (c : BinaryObservation Y) (hc : c.IsOutputSymmetric)
    {R s : ℝ} (hR : 0 < R) (hR₁ : R < 1) (hs : (1 - R) / 2 ≤ s) (hs₁ : s < 1 - R)
    (hcH : c.entropy ≤ s) {j₀ m K N : ℕ} (hj₀ : 1 ≤ j₀) (hm : 0 < m)
    (hK : 2 ≤ K) (hN : 0 < N)
    (hKpow : (2 : ℝ) ^ (1 - (K : ℝ) / 2) ≤ (1 - R) / 2)
    (hKprod : 1 ≤ (K : ℝ) * firstEntropyCoefficient * ((1 - R) / 4)^2)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hstrict : s * checkNormalizer R j₀ m * ((j₀ + m - 1 : ℕ) : ℝ) / (m : ℝ) < N) :
    Tendsto (fun t => (densityVariable (mixedVariableDegreeLaw K hN hθ)
      (checkDegreeLaw (j₀ := j₀) hR hm) c t).channel.entropy) atTop (𝓝 0) := by
  let lam := mixedVariableDegreeLaw.{v} K hN hθ
  let ρ := checkDegreeLaw.{v} (j₀ := j₀) hR hm
  let x (t : ℕ) := densityVariable lam ρ c t
  let y (t : ℕ) := densityCheck lam ρ c t
  have hZ := (Nat.cast_pos.mpr hm).trans_le (checkNormalizer_ge hR j₀ m)
  have hx (t : ℕ) : (x t).channel.IsOutputSymmetric := densityVariable_outputSymmetric _ _ c hc t
  have hE (t : ℕ) : (x t).channel.entropy ≤ 1 - R :=
    ((densityVariable_entropy_antitone lam ρ c (Nat.zero_le t)).trans hcH).trans hs₁.le
  exact (entropyConvergesOfGainBounds (fun t => (x t).channel.entropy) (fun t => (x t).channel.moment 1)
    (fun t => (x t).channel.variableGain (y t).channel)
    (fun t => (x (t + 1)).channel.variableGain (y t).channel)
    hZ (show 1 ≤ m by omega) hN hstrict
    (fun t => ⟨(x t).channel.moment_nonneg 1, (x t).channel.moment_le_one 1⟩)
    (fun t => ⟨(x t).channel.entropy_nonneg,
      (x t).channel.entropy_le_bhattacharyya.trans (x t).channel.bhattacharyya_le_sqrt_one_sub_moment⟩)
    (fun t => (div_le_iff₀ hZ).mpr (by
      rw [mul_comm]
      exact variableGain_checkDegreeUpdate_lower hR hj₀ hm (x t).channel (hx t) (hE t)))
    (fun t => variableGain_mixedCheckUpdate_upper c (x t).channel (hx t)
      hR hR₁ hs hs₁ hcH hj₀ hm hK hN hKpow hKprod hθ)
    (fun t => gain_sub_gain_le_entropy_drop (densityVariable_degradesTo lam ρ c t) (y t).channel)).2

/-- The check-degree law has the manuscript's exact integrated polynomial. -/
theorem checkDegreeLaw_polynomialIntegral {R : ℝ} (hR : 0 < R) {j₀ m : ℕ}
    (hj₀ : 1 ≤ j₀) (hm : 0 < m) :
    (checkDegreeLaw.{v} (j₀ := j₀) hR hm).polynomialIntegral = checkIntegral R j₀ m := by
  unfold DegreeLaw.polynomialIntegral checkIntegral
  calc
    _ = ∑ j : ULift.{v} (Fin m), (checkWeight R j₀ j.down.val /
          ((j₀ : ℝ) + j.down.val + 1)) / checkNormalizer R j₀ m := by
      apply sum_congr rfl
      intro j _
      change (ENNReal.ofReal (checkWeight R j₀ j.down.val / checkNormalizer R j₀ m)).toReal /
        ((j₀ + j.down.val - 1 + 2 : ℕ) : ℝ) = _
      rw [ENNReal.toReal_ofReal (normalizedCheckWeight_nonneg hR j₀ m j.down.val),
        show j₀ + j.down.val - 1 + 2 = j₀ + j.down.val + 1 by omega]
      push_cast
      rw [div_right_comm]
    _ = _ := by
      rw [← sum_div, sum_lifted_fin (fun j => checkWeight R j₀ j / ((j₀ : ℝ) + j + 1))]

/-- The mixed variable degree law has the manuscript's exact integrated polynomial. -/
theorem mixedVariableDegreeLaw_polynomialIntegral {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (mixedVariableDegreeLaw.{v} K hN hθ).polynomialIntegral = mixedIntegral K N θ := by
  unfold DegreeLaw.polynomialIntegral mixedIntegral
  let f (i : ℕ) := 1 / ((K : ℝ) + i + 1)
  calc
    _ = ∑ i : ULift.{v} (Fin (N + 1)), mixedVariableWeight N θ i.down.val * f i.down.val := by
      apply sum_congr rfl
      intro i _
      change (ENNReal.ofReal (mixedVariableWeight N θ i.down.val)).toReal /
        ((K + i.down.val - 1 + 2 : ℕ) : ℝ) = _
      rw [ENNReal.toReal_ofReal (mixedVariableWeight_nonneg hθ i.down.val),
        show K + i.down.val - 1 + 2 = K + i.down.val + 1 by omega]
      simp [f, div_eq_mul_inv]
    _ = ∑ i ∈ range (N + 1), mixedVariableWeight N θ i * f i := sum_lifted_fin (fun i => mixedVariableWeight N θ i * f i)
    _ = _ := by
      rw [sum_mixedVariableWeight_mul, flatIntegral, flatIntegral, Nat.cast_add, Nat.cast_one]

/-- The exact-rate sequence eventually decodes all BMS channels under every
strictly sub-capacity entropy bound, the lower threshold claim in Theorem 1(2). -/
theorem exists_exactRateUniversalDecodingSequence {R : ℝ} (hR : 0 < R) (hR₁ : R < 1)
    {j₀ K : ℕ} (hj₀ : 1 ≤ j₀) (hK : 2 ≤ K)
    (hKpow : (2 : ℝ) ^ (1 - (K : ℝ) / 2) ≤ (1 - R) / 2)
    (hKprod : 1 ≤ (K : ℝ) * firstEntropyCoefficient * ((1 - R) / 4)^2) :
    ∃ (N : ℕ → ℕ) (θ : ℕ → ℝ),
      (∀ᶠ m in atTop, 1 ≤ N m ∧ θ m ∈ Set.Ico (0 : ℝ) 1 ∧
        mixedDesignRate R j₀ m K (N m) (θ m) = R) ∧
      ∀ s < 1 - R, ∀ᶠ m in atTop,
        ∃ (hm : 0 < m) (hN : 0 < N m) (hθ : θ m ∈ Set.Icc (0 : ℝ) 1),
          ∀ (A : Type v) [MeasurableSpace A] (c : BinaryObservation A), c.IsOutputSymmetric →
            c.entropy ≤ s → Tendsto (fun t =>
              (densityVariable (mixedVariableDegreeLaw K hN hθ)
                (checkDegreeLaw (j₀ := j₀) hR hm) c t).channel.entropy) atTop (𝓝 0) := by
  obtain ⟨N, θ, hRate, hEventually⟩ := exists_exactRateSequence_eventually_descent hR hR₁ hj₀ K
  refine ⟨N, θ, hRate, fun s hs => ?_⟩
  let s' := max ((1 - R) / 2) s
  have hs' : s' < 1 - R := max_lt (by linarith only [hR₁]) hs
  filter_upwards [hRate, eventually_gt_atTop (0 : ℕ), hEventually s' hs'] with m hRateM hm hStrict
  obtain ⟨hN, hθ, _⟩ := hRateM
  refine ⟨hm, hN, ⟨hθ.1, hθ.2.le⟩, ?_⟩
  intro A _ c hc hcH
  have hM : j₀ + m - 1 = (j₀ - 1) + m := by omega
  refine universalDecoding_finite c hc hR hR₁ (le_max_left _ _) hs'
    (hcH.trans (le_max_right _ _)) hj₀ hm hK hN hKpow hKprod ⟨hθ.1, hθ.2.le⟩ ?_
  simpa only [hM, Nat.cast_add] using hStrict

/-- The smallest node degree with positive mass in an edge-degree law. -/
def DegreeLaw.HasMinimumDegree {I : Type v} [Fintype I] (law : DegreeLaw I) (d : ℕ) : Prop :=
  (∀ i, law.weight i ≠ 0 → d ≤ law.shift i + 2) ∧
    ∃ i, law.weight i ≠ 0 ∧ law.shift i + 2 = d

/-- The check block starts at the prescribed positive-mass degree. -/
theorem checkDegreeLaw_hasMinimumDegree {R : ℝ} (hR : 0 < R) {j₀ m : ℕ}
    (hj₀ : 1 ≤ j₀) (hm : 0 < m) :
    (checkDegreeLaw.{v} (j₀ := j₀) hR hm).HasMinimumDegree (j₀ + 1) := by
  constructor
  · intro i _
    change j₀ + 1 ≤ j₀ + i.down.val - 1 + 2
    omega
  · refine ⟨ULift.up ⟨0, hm⟩, ?_, ?_⟩
    · apply (ENNReal.ofReal_pos.mpr (div_pos ?_ ((Nat.cast_pos.mpr hm).trans_le
        (checkNormalizer_ge hR j₀ m)))).ne'
      unfold checkWeight
      positivity
    · change j₀ + 0 - 1 + 2 = j₀ + 1
      omega

/-- The mixed variable block starts at the prescribed positive-mass degree. -/
theorem mixedVariableDegreeLaw_hasMinimumDegree {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (mixedVariableDegreeLaw.{v} K hN hθ).HasMinimumDegree (K + 1) := by
  constructor
  · intro i _
    change K + 1 ≤ K + i.down.val - 1 + 2
    omega
  · refine ⟨ULift.up ⟨0, by omega⟩, ?_, ?_⟩
    · change ENNReal.ofReal (mixedVariableWeight N θ 0) ≠ 0
      apply (ENNReal.ofReal_pos.mpr ?_).ne'
      unfold mixedVariableWeight
      rw [ite_eq_left hN]
      rcases hθ.2.eq_or_lt with h | h
      · rw [h]
        positivity
      · exact add_pos_of_pos_of_nonneg
          (div_pos (sub_pos.mpr h) (Nat.cast_pos.mpr hN)) (div_nonneg hθ.1 (by positivity))
    · change K + 0 - 1 + 2 = K + 1
      omega

/-- The exact-rate universal sequence and threshold limit of Theorem 1(2).
The index `m` is the number of check terms, so `M = j₀ + m - 1`. -/
theorem exists_exactRateUniversalThresholdLimit {R : ℝ} (hR : 0 < R) (hR₁ : R < 1)
    {j₀ K : ℕ} (hj₀ : 1 ≤ j₀) (hK : 2 ≤ K)
    (hKpow : (2 : ℝ) ^ (1 - (K : ℝ) / 2) ≤ (1 - R) / 2)
    (hKprod : 1 ≤ (K : ℝ) * firstEntropyCoefficient * ((1 - R) / 4)^2) :
    ∃ (N : ℕ → ℕ) (θ : ℕ → ℝ) (L : ℕ → ℝ),
      (∀ᶠ m in atTop, ∃ (hm : 0 < m) (hN : 0 < N m) (hθ : θ m ∈ Set.Icc (0 : ℝ) 1),
        (∃! p : ℕ × ℝ, 1 ≤ p.1 ∧ p.2 ∈ Set.Ico (0 : ℝ) 1 ∧
          mixedDesignRate R j₀ m K p.1 p.2 = R) ∧
        θ m ∈ Set.Ico (0 : ℝ) 1 ∧
        (mixedVariableDegreeLaw.{v} K hN hθ).HasMinimumDegree (K + 1) ∧
        (checkDegreeLaw.{v} (j₀ := j₀) hR hm).HasMinimumDegree (j₀ + 1) ∧
        1 - (checkDegreeLaw.{v} (j₀ := j₀) hR hm).polynomialIntegral /
          (mixedVariableDegreeLaw.{v} K hN hθ).polynomialIntegral = R ∧
        L m = universalEntropyThreshold (mixedVariableDegreeLaw.{v} K hN hθ)
          (checkDegreeLaw.{v} (j₀ := j₀) hR hm)) ∧
      Tendsto L atTop (𝓝 (1 - R)) := by
  classical
  obtain ⟨N, θ, hRate, hLower⟩ :=
    exists_exactRateUniversalDecodingSequence.{v} hR hR₁ hj₀ hK hKpow hKprod
  let L (m : ℕ) := if h : 0 < m ∧ 0 < N m ∧ θ m ∈ Set.Icc (0 : ℝ) 1 then
      universalEntropyThreshold (mixedVariableDegreeLaw.{v} K h.2.1 h.2.2)
        (checkDegreeLaw.{v} (j₀ := j₀) hR h.1)
    else 0
  have hL (m : ℕ) (hm : 0 < m) (hN : 0 < N m) (hθ : θ m ∈ Set.Icc (0 : ℝ) 1) :
      L m = universalEntropyThreshold (mixedVariableDegreeLaw.{v} K hN hθ)
        (checkDegreeLaw.{v} (j₀ := j₀) hR hm) := by
    exact dif_pos ⟨hm, hN, hθ⟩
  have hExact : ∀ᶠ m in atTop, ∃ (hm : 0 < m) (hN : 0 < N m)
      (hθ : θ m ∈ Set.Icc (0 : ℝ) 1),
      (∃! p : ℕ × ℝ, 1 ≤ p.1 ∧ p.2 ∈ Set.Ico (0 : ℝ) 1 ∧ mixedDesignRate R j₀ m K p.1 p.2 = R) ∧
      θ m ∈ Set.Ico (0 : ℝ) 1 ∧
      (mixedVariableDegreeLaw.{v} K hN hθ).HasMinimumDegree (K + 1) ∧
      (checkDegreeLaw.{v} (j₀ := j₀) hR hm).HasMinimumDegree (j₀ + 1) ∧
      1 - (checkDegreeLaw.{v} (j₀ := j₀) hR hm).polynomialIntegral /
        (mixedVariableDegreeLaw.{v} K hN hθ).polynomialIntegral = R ∧
      L m = universalEntropyThreshold (mixedVariableDegreeLaw.{v} K hN hθ)
        (checkDegreeLaw.{v} (j₀ := j₀) hR hm) := by
    filter_upwards [hRate, eventually_gt_atTop (0 : ℕ), eventually_exactRateMatch hR hR₁ hj₀ K]
      with m hRatem hm hUnique
    obtain ⟨hN, hθ, hRateM⟩ := hRatem
    have hθ' : θ m ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1, hθ.2.le⟩
    refine ⟨hm, hN, hθ', hUnique, hθ, mixedVariableDegreeLaw_hasMinimumDegree (by omega) hN hθ',
      checkDegreeLaw_hasMinimumDegree hR hj₀ hm, ?_, hL m hm hN hθ'⟩
    rw [checkDegreeLaw_polynomialIntegral hR hj₀ hm,
      mixedVariableDegreeLaw_polynomialIntegral (by omega) hN hθ']
    exact hRateM
  refine ⟨N, θ, L, hExact, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro l hl
    let s := (max 0 l + (1 - R)) / 2
    have hmax : max 0 l < 1 - R := max_lt (sub_pos.mpr hR₁) hl
    have hs : s < 1 - R := by dsimp [s]; linarith
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := by
      have hnon : 0 ≤ max (0 : ℝ) l := le_max_left _ _
      exact ⟨by dsimp [s]; linarith, by linarith⟩
    have hls : l < s := (le_max_right 0 l).trans_lt (by dsimp [s]; linarith)
    filter_upwards [hLower s hs] with m hm
    obtain ⟨hm, hN, hθ, hAll⟩ := hm
    rw [hL m hm hN hθ]
    exact hls.trans_le (le_universalEntropyThreshold hsI hAll)
  · intro u hu
    filter_upwards [hExact] with m hm
    obtain ⟨hm, hN, hθ, _, _, _, _, hRateM, hLm⟩ := hm
    rw [hLm]
    have hcap := universalEntropyThreshold_le_capacity (mixedVariableDegreeLaw.{v} K hN hθ)
      (checkDegreeLaw.{v} (j₀ := j₀) hR hm)
    exact (hcap.trans_eq (by linarith only [hRateM])).trans_lt hu

/-- A sufficiently large fixed variable shift meets both of the paper's
conditions, while permitting any prescribed minimum degree. -/
theorem exists_variableShift {q : ℝ} (hq : 0 < q) (d : ℕ) :
    ∃ K : ℕ, max 2 d ≤ K ∧ (2 : ℝ) ^ (1 - (K : ℝ) / 2) ≤ q / 2 ∧
      1 ≤ (K : ℝ) * firstEntropyCoefficient * (q / 4)^2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < firstEntropyCoefficient * (q / 4)^2 := by
    unfold firstEntropyCoefficient
    positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * (1 - Real.log (q / 2) / Real.log 2))
    (1 / (firstEntropyCoefficient * (q / 4)^2)))
  let K := max n (max 2 d)
  have hkn : (n : ℝ) ≤ K := by exact_mod_cast (le_max_left n (max 2 d))
  have hpow : 2 * (1 - Real.log (q / 2) / Real.log 2) < K :=
    ((le_max_left _ _).trans_lt hn).trans_le hkn
  have hprod : 1 / (firstEntropyCoefficient * (q / 4)^2) < K :=
    ((le_max_right _ _).trans_lt hn).trans_le hkn
  refine ⟨K, le_max_right _ _, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log (by positivity : 0 < q / 2)]
    apply Real.exp_le_exp.mpr
    have h := (mul_le_mul_of_nonneg_right hpow.le hlog.le)
    have he : Real.log (q / 2) / Real.log 2 * Real.log 2 = Real.log (q / 2) :=
      div_mul_cancel₀ _ hlog.ne'
    nlinarith only [h, he]
  · have h := (div_lt_iff₀ hc).mp hprod
    simpa only [mul_assoc] using h.le

/-- For any rate and minimum degrees, an exact-rate degree pair decodes
every BMS channel below any fixed strictly sub-capacity entropy. -/
theorem exists_exactRateDegreePair_decodesBelow {R s : ℝ} (hR : 0 < R) (hR₁ : R < 1)
    (hs : s < 1 - R) (dv dc : ℕ) :
    ∃ (j₀ K m N : ℕ) (θ : ℝ) (hm : 0 < m) (hN : 0 < N) (hθ : θ ∈ Set.Icc (0 : ℝ) 1),
      dv ≤ K + 1 ∧ dc ≤ j₀ + 1 ∧
      (mixedVariableDegreeLaw.{v} K hN hθ).HasMinimumDegree (K + 1) ∧
      (checkDegreeLaw.{v} (j₀ := j₀) hR hm).HasMinimumDegree (j₀ + 1) ∧
      (checkDegreeLaw.{v} (j₀ := j₀) hR hm).polynomialIntegral /
        (mixedVariableDegreeLaw.{v} K hN hθ).polynomialIntegral = 1 - R ∧
      UniversallyDecodes (mixedVariableDegreeLaw.{v} K hN hθ)
        (checkDegreeLaw.{v} (j₀ := j₀) hR hm) s := by
  let j₀ := max 1 (dc - 1)
  have hj₀ : 1 ≤ j₀ := le_max_left _ _
  have hdc : dc ≤ j₀ + 1 := by have := le_max_right 1 (dc - 1); omega
  obtain ⟨K, hK, hPow, hProd⟩ := exists_variableShift (sub_pos.mpr hR₁) (dv - 1)
  have hK₀ : 2 ≤ K := (le_max_left _ _).trans hK
  have hkv : dv ≤ K + 1 := by have := (le_max_right 2 (dv - 1)).trans hK; omega
  obtain ⟨N, θ, hRate, hGood⟩ :=
    exists_exactRateUniversalDecodingSequence.{v} hR hR₁ hj₀ hK₀ hPow hProd
  obtain ⟨m, hRateM, hGoodM⟩ := (hRate.and (hGood s hs)).exists
  obtain ⟨hm, hN, hθ, hAll⟩ := hGoodM
  refine ⟨j₀, K, m, N m, θ m, hm, hN, hθ, hkv, hdc,
    mixedVariableDegreeLaw_hasMinimumDegree (by omega) hN hθ,
    checkDegreeLaw_hasMinimumDegree hR hj₀ hm, ?_, hAll⟩
  rw [checkDegreeLaw_polynomialIntegral hR hj₀ hm,
    mixedVariableDegreeLaw_polynomialIntegral (by omega) hN hθ]
  have he := hRateM.2.2
  unfold mixedDesignRate at he
  linarith only [he]

/-- Threshold values at a fixed design rate, with optional restrictions on
the degrees having nonzero edge mass. Bounds of two allow all finite pairs. -/
def thresholdValuesAtRate (R : ℝ) (dv dc : ℕ)
    (threshold : ∀ {I J : Type v} [Fintype I] [Fintype J], DegreeLaw I → DegreeLaw J → ℝ) : Set ℝ :=
  {z | ∃ (I J : Type v) (iI : Fintype I) (iJ : Fintype J),
    letI : Fintype I := iI
    letI : Fintype J := iJ
    ∃ (lam : DegreeLaw I) (ρ : DegreeLaw J),
      ρ.polynomialIntegral / lam.polynomialIntegral = 1 - R ∧
      (∀ i, lam.weight i ≠ 0 → dv ≤ lam.shift i + 2) ∧
      (∀ j, ρ.weight j ≠ 0 → dc ≤ ρ.shift j + 2) ∧
      z = threshold lam ρ}

private theorem csSup_eq_of_threshold_approx {S : Set ℝ} {q : ℝ}
    (hUpper : ∀ s ∈ S, s ≤ q) (hLower : ∀ l < q, ∃ s ∈ S, l < s) :
    sSup S = q := by
  obtain ⟨s, hs, _⟩ := hLower (q - 1) (by linarith)
  have hB : BddAbove S := ⟨q, hUpper⟩
  apply le_antisymm (csSup_le ⟨s, hs⟩ hUpper)
  by_contra! h
  obtain ⟨t, ht, hlt⟩ := hLower (sSup S) h
  exact (not_lt_of_ge (le_csSup hB ht)) hlt

/-- The exact BSC threshold supremum for every design rate, including any
prescribed lower bounds on the variable and check degrees. -/
theorem binarySymmetricThreshold_supremum {R : ℝ} (hR : 0 < R) (hR₁ : R < 1) (dv dc : ℕ) :
    sSup (thresholdValuesAtRate.{v} R dv dc (fun lam ρ => binarySymmetricThreshold lam ρ)) =
      InfoTheory.invBinaryEntropy (1 - R) := by
  have hq : 1 - R ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let p₀ := InfoTheory.invBinaryEntropy (1 - R)
  have hp₀ := InfoTheory.Bridge.invBinaryEntropy_mem_Icc hq.1 hq.2
  have hh₀ := InfoTheory.Bridge.binaryEntropy_invBinaryEntropy hq.1 hq.2
  have hp₀pos : 0 < p₀ := by
    by_contra! h
    have hz : p₀ = 0 := le_antisymm h hp₀.1
    change InfoTheory.binaryEntropy p₀ = 1 - R at hh₀
    rw [hz] at hh₀
    simp [InfoTheory.binaryEntropy, InfoTheory.negPLogP, InfoTheory.log2] at hh₀
    linarith
  apply csSup_eq_of_threshold_approx
  · intro z hz
    obtain ⟨I, J, iI, iJ, lam, ρ, hRate, _, _, hZ⟩ := hz
    subst z
    exact binarySymmetricThreshold_le_inverse lam ρ hq hRate
  · intro l hl
    let p : ℝ := (max 0 l + p₀) / 2
    have hl' : max 0 l < p₀ := max_lt hp₀pos hl
    have hp_lt : p < p₀ := by dsimp [p]; linarith
    have hp_ge : 0 ≤ p := by dsimp [p]; linarith only [le_max_left (0 : ℝ) l, hp₀pos]
    have hp_le : p ≤ 1 / 2 := hp_lt.le.trans hp₀.2
    have hpl : l < p := (le_max_right 0 l).trans_lt (by dsimp [p]; linarith)
    have hEntropy := InfoTheory.Bridge.binaryEntropy_strictMonoOn ⟨hp_ge, hp_le⟩ hp₀ hp_lt
    rw [hh₀] at hEntropy
    obtain ⟨j₀, K, m, N, θ, hm, hN, hθ, hv, hc, hvMin, hcMin, hRate, hAll⟩ :=
      exists_exactRateDegreePair_decodesBelow.{v} hR hR₁ hEntropy dv dc
    let lam := mixedVariableDegreeLaw.{v} K hN hθ
    let ρ := checkDegreeLaw.{v} (j₀ := j₀) hR hm
    have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp_ge, hp_le.trans (by norm_num)⟩
    let c := binarySymmetric.{v} p hp
    have hDecode : Decodes lam ρ c :=
      hAll _ c (binarySymmetric_outputSymmetric p hp) (entropy_binarySymmetric p hp).le
    refine ⟨binarySymmetricThreshold lam ρ, ?_,
      hpl.trans_le (le_binarySymmetricThreshold hp hp_le hDecode)⟩
    exact ⟨_, _, inferInstance, inferInstance, lam, ρ, hRate,
      fun i hi => hv.trans (hvMin.1 i hi), fun i hi => hc.trans (hcMin.1 i hi), rfl⟩

/-- The supremum with prescribed degree bounds equals the unrestricted
supremum and the inverse binary entropy of the design redundancy. -/
theorem binarySymmetricThreshold_supremum_eq_unrestricted {R : ℝ}
    (hR : 0 < R) (hR₁ : R < 1) (dv dc : ℕ) :
    sSup (thresholdValuesAtRate.{v} R 2 2 (fun lam ρ => binarySymmetricThreshold lam ρ)) =
      sSup (thresholdValuesAtRate.{v} R dv dc (fun lam ρ => binarySymmetricThreshold lam ρ)) :=
  (binarySymmetricThreshold_supremum hR hR₁ 2 2).trans
    (binarySymmetricThreshold_supremum hR hR₁ dv dc).symm

/-- The entropy threshold of a specified family of BMS output laws. -/
noncomputable def familyEntropyThreshold {I J : Type v} [Fintype I] [Fintype J]
    {E : Type*} (c : E → PackedObservation.{v}) (lam : DegreeLaw I) (ρ : DegreeLaw J) : ℝ :=
  sSup {s : ℝ | s ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ e, (c e).channel.entropy ≤ s → Decodes lam ρ (c e).channel}

/-- The exact entropy threshold supremum over finite degree pairs for any BMS
family spanning the open unit entropy interval. -/
theorem familyEntropyThreshold_supremum {R : ℝ} (hR : 0 < R) (hR₁ : R < 1)
    {E : Type*} (c : E → PackedObservation.{v})
    (hc : ∀ e, (c e).channel.IsOutputSymmetric)
    (hSpan : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∃ e, (c e).channel.entropy = s) :
    sSup (thresholdValuesAtRate.{v} R 2 2 (fun lam ρ => familyEntropyThreshold c lam ρ)) = 1 - R := by
  apply csSup_eq_of_threshold_approx
  · intro z hz
    obtain ⟨I, J, iI, iJ, lam, ρ, hRate, _, _, hZ⟩ := hz
    subst z
    let S : Set ℝ := {s : ℝ | s ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ e, (c e).channel.entropy ≤ s → Decodes lam ρ (c e).channel}
    change sSup S ≤ 1 - R
    rcases Set.eq_empty_or_nonempty S with hS | hS
    · rw [hS, Real.sSup_empty]
      linarith
    · apply csSup_le hS
      intro s hs
      obtain ⟨e, he⟩ := hSpan s hs.1
      rw [← hRate, ← he]
      exact entropy_le_capacity_of_decodes lam ρ (c e).channel (hc e) (hs.2 e he.le)
  · intro l hl
    let s : ℝ := (max 0 l + (1 - R)) / 2
    have hmax : max 0 l < 1 - R := max_lt (sub_pos.mpr hR₁) hl
    have hs : s < 1 - R := by dsimp [s]; linarith
    have hls : l < s := (le_max_right 0 l).trans_lt (by dsimp [s]; linarith)
    have hsI : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [s]; linarith only [le_max_left (0 : ℝ) l, hR₁],
      by linarith⟩
    obtain ⟨j₀, K, m, N, θ, hm, hN, hθ, hv, hcc, hvMin, hcMin, hRate, hAll⟩ :=
      exists_exactRateDegreePair_decodesBelow.{v} hR hR₁ hs 2 2
    let lam := mixedVariableDegreeLaw.{v} K hN hθ
    let ρ := checkDegreeLaw.{v} (j₀ := j₀) hR hm
    refine ⟨familyEntropyThreshold c lam ρ, ?_, hls.trans_le ?_⟩
    · exact ⟨_, _, inferInstance, inferInstance, lam, ρ, hRate,
        fun i hi => hv.trans (hvMin.1 i hi), fun i hi => hcc.trans (hcMin.1 i hi), rfl⟩
    · let S : Set ℝ := {s : ℝ | s ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ e, (c e).channel.entropy ≤ s → Decodes lam ρ (c e).channel}
      have hB : BddAbove S := ⟨1, fun _ hs => hs.1.2.le⟩
      exact le_csSup hB ⟨hsI, fun e he => hAll _ (c e).channel (hc e) he⟩

end BinaryObservation

namespace BinaryObservation

/-- Corollary 1 applied to the actual binary erasure and binary-input AWGN
families. Both conditional entropy ranges span the open unit interval. -/
theorem binaryErasure_and_binaryGaussian_threshold_suprema {R : ℝ} (hR : 0 < R) (hR₁ : R < 1) :
    sSup (thresholdValuesAtRate R 2 2 (fun lam ρ => familyEntropyThreshold binaryErasureFamily lam ρ)) =
      1-R ∧
    sSup (thresholdValuesAtRate R 2 2 (fun lam ρ => familyEntropyThreshold binaryGaussianFamily lam ρ)) =
      1-R := by
  constructor
  · refine familyEntropyThreshold_supremum hR hR₁ binaryErasureFamily
      (fun p => binaryErasure_outputSymmetric _ p.property) ?_
    intro s hs
    obtain ⟨p, hp, _, he⟩ := binaryErasure_spans s hs
    exact ⟨⟨p, hp⟩, he⟩
  · refine familyEntropyThreshold_supremum hR hR₁ binaryGaussianFamily
      (fun t => binaryGaussian_outputSymmetric t.val) ?_
    intro s hs
    obtain ⟨t, ht, _, he⟩ := binaryGaussian_spans s hs
    exact ⟨⟨t, ht⟩, he⟩

end BinaryObservation

run_cmd do
  for result in #[``entropyConvergesOfDescent, ``harmonicGeometricTruncation,
      ``eventually_exactRateMatch, ``integral_flatPolynomial, ``integral_checkPolynomial,
      ``flatIntegral_harmonic, ``checkIntegral_harmonic, ``tendsto_checkNormalizer_div_terms,
      ``tendsto_exactRateLength_div_terms, ``tendsto_exactRateRatio,
      ``exists_exactRateSequence_eventually_descent, ``tendsto_exactRateRatio_firstCorrection,
      ``exactRateLoss_pos, ``exactRateRatio_log_expansion, ``exactRateSequence_log_expansion,
      ``exactRate_averageDegreeIdentity, ``integral_mixedPolynomial, ``exactRate_finiteGap,
      ``tendsto_checkIntegral_rescaled, ``finiteRateLoss_lt_iff_criterion,
      ``exactRate_minimalTruncation_degreeScaling,
      ``checkNormalizer_ge, ``variableEntropyContraction, ``power_antitone,
      ``checkPolynomial_ge_lastPower, ``geomGap_le_scaled, ``mixedVariableGainUpper,
      ``checkMomentGain_lower_from_harmonic, ``entropyConvergesOfGainBounds,
      ``BinaryObservation.setIntegral_posteriorMean, ``BinaryObservation.moment_one_pow_le,
      ``BinaryObservation.moment_le_moment_one, ``BinaryObservation.entropy_nonneg,
      ``BinaryObservation.variableNode_outputSymmetric, ``BinaryObservation.check_outputSymmetric,
      ``BinaryObservation.entropySeries_bhattacharyya, ``entropyCoefficient_zero,
      ``BinaryObservation.harmonicEntropy_geometricTruncation,
      ``BinaryObservation.hasSum_check_entropyGap, ``BinaryObservation.check_entropyGap_ge_firstMoment,
      ``BinaryObservation.entropy_eq_binary_posterior, ``BinaryObservation.entropy_mapEquiv,
      ``BinaryObservation.entropy_parity_split, ``BinaryObservation.entropy_duality,
      ``BinaryObservation.variableGain_eq_check_entropyGap, ``BinaryObservation.hasSum_variableGain,
      ``BinaryObservation.variableGain_ge_firstMoment, ``BinaryObservation.variableGain_nonneg,
      ``BinaryObservation.integral_posterior_degrades_le, ``BinaryObservation.entropy_le_of_degradesTo,
      ``BinaryObservation.moment_le_of_degradesTo, ``BinaryObservation.bhattacharyya_le_of_degradesTo,
      ``BinaryObservation.DegradesTo.variableNode, ``BinaryObservation.DegradesTo.check,
      ``BinaryObservation.degradesTo_refl, ``BinaryObservation.DegradesTo.trans,
      ``BinaryObservation.variableNode_degradesTo_first, ``BinaryObservation.gain_sub_gain_le_entropy_drop,
      ``BinaryObservation.variableGain_le_of_degradesTo_left,
      ``BinaryObservation.variableGain_le_of_degradesTo_right, ``BinaryObservation.moment_mixture,
      ``BinaryObservation.entropy_mixture, ``BinaryObservation.bhattacharyya_mixture,
      ``BinaryObservation.mixture_outputSymmetric, ``BinaryObservation.mixture_degradesTo,
      ``BinaryObservation.mixture_constant_degradesTo, ``BinaryObservation.variableGain_mixture_left,
      ``BinaryObservation.variableGain_mixture_right, ``BinaryObservation.DegradesTo.checkPower,
      ``BinaryObservation.DegradesTo.variablePower, ``BinaryObservation.densityVariable_outputSymmetric,
      ``BinaryObservation.densityCheck_outputSymmetric,
      ``BinaryObservation.densityVariable_degradesTo, ``BinaryObservation.densityCheck_degradesTo,
      ``BinaryObservation.densityVariable_entropy_antitone,
      ``BinaryObservation.densityVariable_moment_monotone, ``BinaryObservation.moment_checkPower,
      ``BinaryObservation.moment_checkDegreeUpdate, ``BinaryObservation.variableGain_checkDegreeUpdate_lower,
      ``BinaryObservation.repeatedEntropy_drop, ``BinaryObservation.repeatedEntropy_contraction,
      ``BinaryObservation.variableGain_mixedVariableUpdate, ``BinaryObservation.variableGain_mixedVariableUpdate_upper,
      ``BinaryObservation.variableGain_mixedCheckUpdate_upper, ``BinaryObservation.universalDecoding_finite,
      ``BinaryObservation.DegreeLaw.integral_polynomial, ``BinaryObservation.DegreeLaw.rightEndpoint_sum_le,
      ``BinaryObservation.moment_checkUpdate, ``BinaryObservation.densityCheck_rightEndpoint_sum_le,
      ``BinaryObservation.exists_exactRateUniversalDecodingSequence,
      ``BinaryObservation.checkDegreeLaw_polynomialIntegral,
      ``BinaryObservation.mixedVariableDegreeLaw_polynomialIntegral,
      ``BinaryObservation.hasSum_entropy_drop_of_replaced_observation,
      ``BinaryObservation.entropy_drop_of_replaced_observation_le,
      ``BinaryObservation.nodePerspectiveEntropy_le_variableUpdate,
      ``BinaryObservation.tendsto_nodePerspectiveEntropy_of_decodes,
      ``BinaryObservation.nodePerspectiveEntropy_drop_le,
      ``BinaryObservation.entropy_mul_variableIntegral_le_checkIntegral_of_decodes,
      ``BinaryObservation.entropy_le_capacity_of_decodes,
      ``BinaryObservation.entropy_binarySymmetric, ``BinaryObservation.binarySymmetric_outputSymmetric,
      ``BinaryObservation.universalEntropyThreshold_le_capacity,
      ``BinaryObservation.checkDegreeLaw_hasMinimumDegree, ``BinaryObservation.mixedVariableDegreeLaw_hasMinimumDegree,
      ``BinaryObservation.exists_exactRateUniversalThresholdLimit,
      ``BinaryObservation.binarySymmetricThreshold_le_inverse,
      ``BinaryObservation.le_binarySymmetricThreshold, ``BinaryObservation.exists_variableShift,
      ``BinaryObservation.exists_exactRateDegreePair_decodesBelow,
      ``BinaryObservation.binarySymmetricThreshold_supremum,
      ``BinaryObservation.binarySymmetricThreshold_supremum_eq_unrestricted,
      ``BinaryObservation.familyEntropyThreshold_supremum,
      ``BinaryObservation.density_eq_fromLog, ``BinaryObservation.likelihood_common_conditionalKernel,
      ``BinaryObservation.likelihood_equivalent, ``BinaryObservation.likelihoodObservation_outputSymmetric,
      ``BinaryObservation.DegradesTo.likelihoodObservation,
      ``BinaryObservation.mixture_likelihood_branch_independent, ``BinaryObservation.mixture_likelihood_equivalent,
      ``BinaryObservation.likelihoodObservation_mixture,
      ``BinaryObservation.binaryErasure_spans, ``BinaryObservation.binaryGaussian_spans,
      ``BinaryObservation.binaryErasure_and_binaryGaussian_threshold_suprema] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError m!"{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity
