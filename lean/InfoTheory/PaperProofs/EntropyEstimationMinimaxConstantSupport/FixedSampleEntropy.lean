import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PoissonPrefixCounts
import Mathlib.MeasureTheory.Function.L2Space

/-! Specialization of the exact fixed-prefix transfer to Shannon entropy. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Shannon entropy, in natural logarithms, on the finite simplex. -/
noncomputable def entropyFiniteShannon {S : ℕ} (P : Fin S → ℝ≥0) : ℝ :=
  -(∑ i, (P i : ℝ)*Real.log (P i))

/-- The actual Shannon value lies in the clipping interval. -/
theorem entropyFiniteShannon_mem {S : ℕ} (hS : 0 < S) (P : Fin S → ℝ≥0)
    (hP : ∑ i, P i = 1) :
    entropyFiniteShannon P ∈ Icc 0 (Real.log (S : ℝ)) := by
  have hSr : 0 < (S : ℝ) := by exact_mod_cast hS
  have hPr : (∑ i, (P i : ℝ)) = 1 := by exact_mod_cast hP
  have hP1 (i : Fin S) : (P i : ℝ) ≤ 1 :=
    (Finset.single_le_sum (fun j _ => (P j).coe_nonneg) (Finset.mem_univ i)).trans_eq hPr
  unfold entropyFiniteShannon
  rw [← Finset.sum_neg_distrib]
  refine ⟨Finset.sum_nonneg fun i _ => ?_, ?_⟩
  · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (P i).coe_nonneg
      (Real.log_nonpos (P i).coe_nonneg (hP1 i)))
  · have hpoint (i : Fin S) :
        -((P i : ℝ)*Real.log (P i)) ≤ (P i : ℝ)*Real.log (S : ℝ) + (1/(S : ℝ)-(P i : ℝ)) := by
      by_cases h0 : (P i : ℝ) = 0
      · rw [h0, zero_mul, neg_zero, zero_mul, sub_zero, zero_add]
        positivity
      · have hpos : 0 < (P i : ℝ) := lt_of_le_of_ne (P i).coe_nonneg (Ne.symm h0)
        have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hSr hpos))
        rw [Real.log_inv, Real.log_mul hSr.ne' hpos.ne'] at hlog
        have hm := mul_le_mul_of_nonneg_left hlog hpos.le
        have he : (P i : ℝ)*(((S : ℝ)*(P i : ℝ))⁻¹-1) =
            1/(S : ℝ)-(P i : ℝ) := by
          field_simp [hSr.ne', hpos.ne'] <;> ring
        rw [he] at hm
        linarith
    refine (Finset.sum_le_sum fun i _ => hpoint i).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hPr, one_mul]
    field_simp [hSr.ne'] <;> ring

/-- Exact relation between Shannon entropy and the rescaled coordinates
used by the Poisson estimator. -/
theorem entropyFiniteShannon_rescaled_sum {S : ℕ} {M : ℝ} (hM : 0 < M)
    (P : Fin S → ℝ≥0) (hP : ∑ i, P i = 1) :
    (∑ i, (M*(P i : ℝ))*Real.log (M*(P i : ℝ))) =
      M*(Real.log M-entropyFiniteShannon P) := by
  have hPr : (∑ i, (P i : ℝ)) = 1 := by exact_mod_cast hP
  have hterm (i : Fin S) : (M*(P i : ℝ))*Real.log (M*(P i : ℝ)) =
      M*((P i : ℝ)*Real.log M + (P i : ℝ)*Real.log (P i)) := by
    by_cases hi : (P i : ℝ) = 0
    · simp [hi]
    · rw [Real.log_mul hM.ne' hi]
      ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hPr, one_mul, entropyFiniteShannon, sub_neg_eq_add]

/-- The actual deterministic entropy estimator obtained by averaging the
clipped Poisson prefix output. It depends only on the data, the Poisson
intensity, and the chosen count statistic. -/
noncomputable def entropyPoissonFixedEstimator {S n : ℕ} (m : ℝ≥0)
    (T : (Fin S → ℕ) → ℝ) (w : Fin n → Fin S) : ℝ :=
  let L := Real.log (S : ℝ)
  let M := (m : ℝ)*L
  entropyAveragedPrefix L m (fun _ z => Real.log M-T (entropyWordCounts z)/M) w

/-- After normalizing by (M/S), the deterministic fixed-sample risk is at
most the actual product-Poisson risk and the normalized overflow penalty. -/
theorem entropyPoissonFixedEstimator_normalized_risk_le {S n : ℕ} (hS : 1 < S)
    {m : ℝ≥0} (hm : 0 < m) (P : Fin S → ℝ≥0) (hP : ∑ i, P i = 1)
    (T : (Fin S → ℕ) → ℝ)
    (hT : MemLp T 2 (Measure.pi (fun i => poissonMeasure (m*P i)))) :
    let L := Real.log (S : ℝ)
    let M := (m : ℝ)*L
    (M/(S : ℝ))^2 *
      (∫ w : Fin n → Fin S, (entropyPoissonFixedEstimator m T w-entropyFiniteShannon P)^2
        ∂entropyIidWordMeasure (entropyAlphabetMeasure P hP) n) ≤
    (∫ v, ((∑ i : Fin S, (M*(P i : ℝ))*Real.log (M*(P i : ℝ)) - T v)/(S : ℝ))^2
        ∂Measure.pi (fun i => poissonMeasure (m*P i))) +
      (M/(S : ℝ))^2 * L^2 * (poissonMeasure m).real (Ioi n) := by
  intro L M
  let μ := Measure.pi (fun i => poissonMeasure (m*P i))
  let H := entropyFiniteShannon P
  let F (v : Fin S → ℕ) := Real.log M-T v/M
  have hSr : 1 < (S : ℝ) := by exact_mod_cast hS
  have hS0 : 0 < (S : ℝ) := zero_lt_one.trans hSr
  have hL : 0 < L := Real.log_pos hSr
  have hM : 0 < M := mul_pos (by exact_mod_cast hm) hL
  have hH : H ∈ Icc 0 L := entropyFiniteShannon_mem (zero_lt_one.trans hS) P hP
  have hF : MemLp F 2 μ := by
    have h := (memLp_const (Real.log M)).sub (hT.mul_const M⁻¹)
    have hEq : F = (fun _ => Real.log M) - fun v => T v*M⁻¹ := by
      funext v
      change Real.log M-T v/M = Real.log M-T v*M⁻¹
      rw [div_eq_mul_inv]
    rw [hEq]
    exact h
  have he : MemLp (fun v => F v-H) 2 μ := hF.sub (memLp_const H)
  have heI : Integrable (fun v => (F v-H)^2) μ :=
    (memLp_two_iff_integrable_sq he.aestronglyMeasurable).mp he
  have hbound := entropyAveragedPrefix_poisson_risk_le (n := n) hH P hP m F heI
  change (∫ w : Fin n → Fin S, (entropyPoissonFixedEstimator m T w-H)^2
    ∂entropyIidWordMeasure (entropyAlphabetMeasure P hP) n) ≤
      (∫ v, (F v-H)^2 ∂μ) + L^2*(poissonMeasure m).real (Ioi n) at hbound
  have hnorm : (M/(S : ℝ))^2 * (∫ v, (F v-H)^2 ∂μ) =
      ∫ v, ((∑ i : Fin S, (M*(P i : ℝ))*Real.log (M*(P i : ℝ)) - T v)/(S : ℝ))^2 ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun v => by
      change (M/(S : ℝ))^2 * (F v-H)^2 =
        ((∑ i : Fin S, (M*(P i : ℝ))*Real.log (M*(P i : ℝ)) - T v)/(S : ℝ))^2
      rw [← mul_pow, entropyFiniteShannon_rescaled_sum hM P hP]
      congr 1
      change M/(S : ℝ)*(Real.log M - T v/M - H) =
        (M*(Real.log M-H)-T v)/(S : ℝ)
      field_simp [hM.ne', hS0.ne'] <;> ring
  change _ ≤ _ + (M/(S : ℝ))^2 * L^2 * (poissonMeasure m).real (Ioi n)
  rw [← hnorm, mul_assoc ((M/(S : ℝ))^2), ← mul_add]
  exact mul_le_mul_of_nonneg_left hbound (sq_nonneg _)

run_cmd do
  for declaration in #[``entropyFiniteShannon_mem, ``entropyFiniteShannon_rescaled_sum,
      ``entropyPoissonFixedEstimator_normalized_risk_le] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
