import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PriorConcentration
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.NormalizedPriorCounts
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.LaguerreVariance

/-! The shortage probability of the Poisson clock in the entropy converse. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- For a mean with a positive margin `a` above `n`, Chebyshev controls clock shortage. -/
theorem entropyPoissonClock_shortage_le (r : ℝ≥0) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (hmargin : (n : ℝ)+a ≤ r) : (poissonMeasure r).real (Iio n) ≤ 1/a+(n : ℝ)/a^2 := by
  let d := (r : ℝ)-(n : ℝ)
  have hd : 0 < d := ha.trans_le (by unfold d; linarith)
  have hd' : a ≤ d := by unfold d; linarith
  have hsub : Iio n ⊆ {k : ℕ | d ≤ |(k : ℝ)-(r : ℝ)|} := by
    intro k hk
    have hk' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k < n from hk).le
    have hr : (k : ℝ) ≤ r := hk'.trans (by linarith)
    change d ≤ |(k : ℝ)-(r : ℝ)|
    rw [abs_of_nonpos (sub_nonpos.mpr hr)]
    unfold d
    linarith
  obtain ⟨hlp,hvar⟩ := poisson_count_memLp_and_variance r
  have hb := meas_ge_le_variance_div_sq hlp hd
  rw [poissonCount_mean, hvar] at hb
  have hbr : (poissonMeasure r).real {k : ℕ | d ≤ |(k : ℝ)-(r : ℝ)|} ≤ (r : ℝ)/d^2 :=
    ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hb).trans_eq
      (ENNReal.toReal_ofReal (by positivity : 0 ≤ (r : ℝ)/d^2))
  calc
    _ ≤ _ := (measureReal_mono hsub).trans hbr
    _ = 1/d+(n : ℝ)/d^2 := by
      field_simp [hd.ne']
      unfold d
      ring
    _ ≤ _ := add_le_add (one_div_le_one_div_of_le ha hd')
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sq_pos_of_pos ha)
        (pow_le_pow_left₀ ha.le hd' 2))

/-- The shortage probability is continuous in the clock rate. -/
theorem entropyPoissonClock_shortage_continuous (n : ℕ) :
    Continuous (fun r : ℝ≥0 => (poissonMeasure r).real (Iio n)) := by
  let g (k : ℕ) (r : ℝ≥0) := Real.exp (-(r : ℝ)) * (r : ℝ)^k / (k.factorial : ℝ)
  have hcont (k : ℕ) : Continuous (g k) := by unfold g; fun_prop
  have hsum (r : ℝ≥0) : (poissonMeasure r).real (Iio n) = ∑ k ∈ Finset.range n, g k r := by
    have hsets : (Iio n : Set ℕ) = ⋃ k ∈ ↑(Finset.range n), ({k} : Set ℕ) := by ext k; simp
    have hd : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun k => ({k} : Set ℕ)) := by
      intro k _ j _ hkj
      simpa using hkj
    rw [hsets, measureReal_biUnion_finset hd (fun _ _ => measurableSet_singleton _)]
    exact Finset.sum_congr rfl fun k _ => poissonMeasure_real_singleton r k
  simp_rw [hsum]
  exact continuous_finsetSum _ fun k _ => hcont k

/-- Exact finite integrated shortage bound for the manuscript's normalized
random weights, with clock overshoot `g`. -/
theorem entropyPriorPoissonClock_shortage_le {d n : ℕ} {L w : ℝ≥0} (hL : 0 < L) {g : ℝ}
    (hg : 0 < g) (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (hμ : MemLp (fun y : ℝ≥0 => (y : ℝ)) 2 μ)
    (hw : (w : ℝ)+(d : ℝ)*(∫ y : ℝ≥0, (y : ℝ) ∂μ) = ((n : ℝ)+g)*(L : ℝ)) :
    (∫ x, (poissonMeasure (entropyPriorPoissonClock L w x)).real (Iio n)
        ∂Measure.pi (fun _ : Fin d => μ)) ≤
      (d : ℝ)*variance (fun y : ℝ≥0 => (y : ℝ)) μ / ((L : ℝ)*(g/2))^2 +
      (1/(g/2)+(n : ℝ)/(g/2)^2) := by
  let m := ∫ y : ℝ≥0, (y : ℝ) ∂μ
  let a := (L : ℝ)*(g/2)
  let B : Set (Fin d → ℝ≥0) := {x | a ≤ |∑ i : Fin d, ((x i : ℝ)-m)|}
  let C := 1/(g/2)+(n : ℝ)/(g/2)^2
  let μd := Measure.pi (fun _ : Fin d => μ)
  have ha : 0 < a := mul_pos hL (by positivity)
  have hB : MeasurableSet B := by
    apply measurableSet_le measurable_const
    exact (continuous_abs.comp (continuous_finsetSum _ fun i (_ : i ∈ Finset.univ) =>
      (NNReal.continuous_coe.comp (continuous_apply i)).sub continuous_const)).measurable
  have hCheby := entropyPrior_sum_centered_tail μ (fun y : ℝ≥0 => (y : ℝ)) hμ d ha
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∫ x, B.indicator (1 : (Fin d → ℝ≥0) → ℝ) x + C ∂μd := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
        (((integrable_const _).indicator hB).add (integrable_const C))
      filter_upwards with x
      change _ ≤ B.indicator (1 : (Fin d → ℝ≥0) → ℝ) x + C
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
        change _ ≤ (1 : ℝ)+C
        exact (measureReal_mono (subset_univ _)).trans (by rw [probReal_univ]; linarith)
      · rw [Set.indicator_of_notMem hx, zero_add]
        apply entropyPoissonClock_shortage_le (entropyPriorPoissonClock L w x) n
          (show 0 < g/2 by positivity)
        have hΔ : |∑ i : Fin d, ((x i : ℝ)-m)| < a := lt_of_not_ge hx
        have hΔ' := (abs_lt.mp hΔ).1
        have hL' : 0 < (L : ℝ) := hL
        rw [entropyPriorPoissonClock, NNReal.coe_div, entropyAugmentedTotal, NNReal.coe_add,
          NNReal.coe_sum, le_div_iff₀ hL']
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul] at hΔ'
        change (w : ℝ)+(d : ℝ)*m = _ at hw
        unfold a at hΔ'
        nlinarith only [hΔ',hw]
    _ = μd.real B+C := by
      have hbI : Integrable (B.indicator (1 : (Fin d → ℝ≥0) → ℝ)) μd :=
        (integrable_const (1 : ℝ)).indicator hB
      rw [integral_add hbI (integrable_const C),
        integral_indicator_one hB, integral_const, probReal_univ, one_smul]
    _ ≤ _ := add_le_add hCheby le_rfl

run_cmd do
  for declaration in #[``entropyPoissonClock_shortage_le, ``entropyPoissonClock_shortage_continuous,
      ``entropyPriorPoissonClock_shortage_le] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
