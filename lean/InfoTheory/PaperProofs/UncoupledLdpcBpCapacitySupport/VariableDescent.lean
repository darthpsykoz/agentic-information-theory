import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.RateMatching
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! Scalar contraction and telescoping on the variable-node side. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity

/-- The coefficient of the first posterior moment in the entropy expansion. -/
noncomputable def firstEntropyCoefficient : ℝ := 1 / (2 * Real.log 2)

/-- The contraction in Lemma 6 expressed in terms of the entropy of successive
observations of one bit. The three channel inputs are the entropy monotonicity,
Bhattacharyya estimate and first-moment entropy gain. -/
theorem variableEntropyContraction {q s u : ℝ} (hq : 0 < q) (hs : q / 2 ≤ s)
    (hs₁ : s ≤ 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) {K : ℕ} (hK : 2 ≤ K)
    (hKpow : (2 : ℝ) ^ (1 - (K : ℝ) / 2) ≤ q / 2)
    (hKprod : 1 ≤ (K : ℝ) * firstEntropyCoefficient * (q / 4)^2)
    (H : ℕ → ℝ) (hH : Antitone H) (hinit : H 0 ≤ s)
    (hBhatt : H K ≤ (Real.sqrt (1 - u))^K)
    (hgain : ∀ i < K, firstEntropyCoefficient * (H i)^2 * u ≤ H i - H (i + 1)) :
    H K ≤ s * (1 - u) := by
  have hs₀ : 0 ≤ s := by linarith
  have hu₀ := hu.1
  have hu₁ := hu.2
  have hc₁ : 0 < firstEntropyCoefficient := by
    unfold firstEntropyCoefficient
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  by_cases hl : (1 : ℝ) / 2 ≤ u
  · by_cases he : u = 1
    · rw [he] at hBhatt ⊢
      simpa [zero_pow (show K ≠ 0 by omega)] using hBhatt
    · have hu' : 0 < 1 - u := sub_pos.mpr (lt_of_le_of_ne hu₁ he)
      have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
      have hpow : (Real.sqrt (1 - u))^K = (1 - u) ^ ((K : ℝ) / 2 - 1) * (1 - u) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu'.le,
          ← Real.rpow_add_one hu'.ne']
        congr 1
        ring
      have hpowle : (1 - u) ^ ((K : ℝ) / 2 - 1) ≤ s := by
        calc
          _ ≤ ((1 : ℝ) / 2) ^ ((K : ℝ) / 2 - 1) :=
            Real.rpow_le_rpow hu'.le (by linarith) (by linarith)
          _ = (2 : ℝ) ^ (1 - (K : ℝ) / 2) := by
            rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1
            ring
          _ ≤ s := hKpow.trans hs
      rw [hpow] at hBhatt
      exact hBhatt.trans (mul_le_mul_of_nonneg_right hpowle hu'.le)
  · by_contra! hcontra
    have hKlower : q / 4 < H K := by
      have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - u by linarith) hs₀
      linarith
    have hsum : (∑ _i ∈ range K, firstEntropyCoefficient * (q / 4)^2 * u) ≤
        ∑ i ∈ range K, (H i - H (i + 1)) := by
      apply sum_le_sum
      intro i hi
      have hiK := mem_range.mp hi
      have hp : q / 4 ≤ H i := hKlower.le.trans (hH hiK.le)
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 2) hc₁.le) hu₀).trans
        (hgain i hiK)
    rw [sum_const, card_range, nsmul_eq_mul] at hsum
    have ht : (∑ i ∈ range K, (H i - H (i + 1))) = H 0 - H K := sum_range_sub' H K
    rw [ht] at hsum
    have htotal := mul_le_mul_of_nonneg_right hKprod hu₀
    have hcomp := mul_nonneg (sub_nonneg.mpr hs₁) hu₀
    nlinarith only [hcontra, hinit, hsum, htotal, hcomp]

noncomputable def flatGain (K N : ℕ) (H : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range N, (H (K + i) - H (K + i + 1))) / (N : ℝ)

private theorem flatGain_eq (K N : ℕ) (H : ℕ → ℝ) :
    flatGain K N H = (H K - H (K + N)) / (N : ℝ) := by
  unfold flatGain
  congr 1
  exact sum_range_sub' (fun i => H (K + i)) N

theorem power_antitone {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) {i j : ℕ} (h : i ≤ j) :
    r^j ≤ r^i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact mul_le_of_le_one_right (pow_nonneg hr _) (pow_le_one₀ hr hr')

private theorem antitone_geomAverage {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Antitone (fun n : ℕ => (∑ j ∈ range (n + 1), r^j) / ((n : ℝ) + 1)) := by
  apply antitone_nat_of_succ_le
  intro n
  let t := (n : ℝ) + 1
  let S := ∑ j ∈ range (n + 1), r^j
  have ht : 0 < t := by unfold t; positivity
  have hbound : t * r^(n + 1) ≤ S := by
    have h : ∑ _j ∈ range (n + 1), r^(n + 1) ≤ S :=
      sum_le_sum fun j hj => power_antitone hr hr' (mem_range.mp hj).le
    simpa [t, sum_const, card_range, nsmul_eq_mul] using h
  change (∑ j ∈ range (n + 1 + 1), r^j) / (((n + 1 : ℕ) : ℝ) + 1) ≤ S / t
  rw [sum_range_succ, Nat.cast_add, Nat.cast_one]
  change (S + r^(n + 1)) / (t + 1) ≤ S / t
  exact (div_le_div_iff₀ (by positivity) ht).mpr (by nlinarith only [hbound])

/-- The scaled geometric bound in the last step of Lemma 6. -/
theorem geomGap_le_scaled {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {m M : ℕ} (hm : 1 ≤ m) (hM : m ≤ M) :
    1 - r^M ≤ (M : ℝ) / (m : ℝ) * (1 - r^m) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hM₀ : 1 ≤ M := hm.trans hM
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hM₀
  have hij : i ≤ j := by omega
  have h := antitone_geomAverage hr.1 hr.2 hij
  have hn : 0 < (1 : ℝ) + i := by positivity
  have hj : 0 < (1 : ℝ) + j := by positivity
  have h' : (∑ k ∈ range (1 + j), r^k) * (1 + (i : ℝ)) ≤
      (∑ k ∈ range (1 + i), r^k) * (1 + (j : ℝ)) := by
    simpa [add_comm] using (div_le_div_iff₀ (by positivity) (by positivity)).mp h
  have hmul := mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr hr.2)
  rw [mul_right_comm, mul_right_comm (∑ k ∈ range (1 + i), r^k), geom_sum_mul_neg, geom_sum_mul_neg] at hmul
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ hn]
  simpa [mul_comm] using hmul

/-- The check polynomial is at least its largest-exponent monomial on `[0,1]`.
This finite fact avoids assuming anything about the channel's higher moments. -/
theorem checkPolynomial_ge_lastPower {R r : ℝ} (hR : 0 < R) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (j₀ : ℕ) {m : ℕ} (hm : 0 < m) :
    r^(j₀ + m - 1) ≤ checkPolynomial R j₀ m r := by
  unfold checkPolynomial
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hZ := hm'.trans_le (checkNormalizer_ge hR j₀ m)
  apply (le_div_iff₀ hZ).mpr
  rw [checkNormalizer, mul_sum]
  apply sum_le_sum
  intro j hj
  rw [mul_comm (r^(j₀ + m - 1))]
  have hpow : r^(j₀ + m - 1) ≤ r^(j₀ + j) :=
    power_antitone hr.1 hr.2 (by have := mem_range.mp hj; omega)
  exact mul_le_mul_of_nonneg_left hpow (by unfold checkWeight; positivity)

/-- With the scalar contraction bound, the finite variable mixture in Lemma 6
has the claimed gain upper bound. The two sums use exactly the shifted flat
distributions of lengths `N` and `N+1`. -/
theorem mixedVariableGainUpper {s u r θ : ℝ} (hs : 0 ≤ s)
    (hu : u ≤ 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {K N m M : ℕ} (hN : 0 < N) (hm : 1 ≤ m) (hM : m ≤ M) (huM : r^M ≤ u)
    (H : ℕ → ℝ) (hH : ∀ i, 0 ≤ H i) (hcontr : H K ≤ s * (1 - u)) :
    (1 - θ) * flatGain K N H + θ * flatGain K (N + 1) H ≤
      s * (M : ℝ) / ((N : ℝ) * m) * (1 - r^m) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hnonneg := mul_nonneg hs (sub_nonneg.mpr hu)
  have hflat (L : ℕ) (hL : N ≤ L) : flatGain K L H ≤ s * (1 - u) / (N : ℝ) := by
    rw [flatGain_eq]
    have hnL : (N : ℝ) ≤ L := Nat.cast_le.mpr hL
    exact (div_le_div_of_nonneg_right ((sub_le_self _ (hH _)).trans hcontr) (hn.le.trans hnL)).trans
      (div_le_div_of_nonneg_left hnonneg hn hnL)
  calc
    _ ≤ (1 - θ) * (s * (1 - u) / (N : ℝ)) + θ * (s * (1 - u) / (N : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hflat N le_rfl) (sub_nonneg.mpr hθ.2))
        (mul_le_mul_of_nonneg_left (hflat (N + 1) (by omega)) hθ.1)
    _ = (s / (N : ℝ)) * (1 - u) := by ring
    _ ≤ (s / (N : ℝ)) * ((M : ℝ) / m * (1 - r^m)) :=
      mul_le_mul_of_nonneg_left ((sub_le_sub_left huM 1).trans (geomGap_le_scaled hr hm hM))
        (div_nonneg hs hn.le)
    _ = _ := by ring

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity
