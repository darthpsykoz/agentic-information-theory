import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Exact finite degree distributions and their rate matching. -/

open Filter Set Finset
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity

/-- The harmonic check weight of the monomial with exponent `j₀ + j`. -/
noncomputable def checkWeight (R : ℝ) (j₀ j : ℕ) : ℝ :=
  1 + (2 * (j₀ : ℝ)^2 / R^j₀) / ((j₀ : ℝ) + j)

/-- There are `m = M - j₀ + 1` check exponents in the manuscript's range. -/
noncomputable def checkNormalizer (R : ℝ) (j₀ m : ℕ) : ℝ :=
  ∑ j ∈ range m, checkWeight R j₀ j

/-- The flat-plus-harmonic check polynomial, with `m` terms. -/
noncomputable def checkPolynomial (R : ℝ) (j₀ m : ℕ) (z : ℝ) : ℝ :=
  (∑ j ∈ range m, checkWeight R j₀ j * z^(j₀ + j)) / checkNormalizer R j₀ m

/-- The shifted flat variable polynomial with `N` terms. -/
noncomputable def flatPolynomial (K N : ℕ) (z : ℝ) : ℝ :=
  (∑ i ∈ range N, z^(K + i)) / (N : ℝ)

/-- The integral of `checkPolynomial` on `[0,1]` in finite-sum form. -/
noncomputable def checkIntegral (R : ℝ) (j₀ m : ℕ) : ℝ :=
  (∑ j ∈ range m, checkWeight R j₀ j / ((j₀ : ℝ) + j + 1)) / checkNormalizer R j₀ m

/-- The integral of `flatPolynomial` on `[0,1]` in finite-sum form. -/
noncomputable def flatIntegral (K N : ℕ) : ℝ :=
  (∑ i ∈ range N, 1 / ((K : ℝ) + i + 1)) / (N : ℝ)

/-- The integral of the mixture of the two adjacent flat polynomials. -/
noncomputable def mixedIntegral (K N : ℕ) (θ : ℝ) : ℝ :=
  (1 - θ) * flatIntegral K N + θ * flatIntegral K (N + 1)

/-- The design rate of the manuscript's mixed degree pair. -/
noncomputable def mixedDesignRate (R : ℝ) (j₀ m K N : ℕ) (θ : ℝ) : ℝ :=
  1 - checkIntegral R j₀ m / mixedIntegral K N θ

private theorem checkWeight_ge_one {R : ℝ} (hR : 0 < R) (j₀ j : ℕ) :
    1 ≤ checkWeight R j₀ j := by
  unfold checkWeight
  exact le_add_of_nonneg_right (by positivity)

theorem checkNormalizer_ge {R : ℝ} (hR : 0 < R) (j₀ m : ℕ) :
    (m : ℝ) ≤ checkNormalizer R j₀ m := by
  simpa [checkNormalizer] using sum_le_sum fun j (_ : j ∈ range m) => checkWeight_ge_one hR j₀ j

/-- The finite flat integral is positive for a nonempty block. -/
theorem flatIntegral_pos (K : ℕ) {N : ℕ} (hN : 0 < N) : 0 < flatIntegral K N := by
  have hs : 0 < ∑ i ∈ range N, 1 / ((K : ℝ) + i + 1) := by
    have hlow := single_le_sum (f := fun i : ℕ => (1 : ℝ) / ((K : ℝ) + i + 1))
      (fun i _ => by positivity) (mem_range.mpr hN)
    exact (by positivity : 0 < (1 : ℝ) / ((K : ℝ) + (0 : ℕ) + 1)).trans_le hlow
  exact div_pos hs (Nat.cast_pos.mpr hN)

private theorem checkIntegral_pos {R : ℝ} (hR : 0 < R) (j₀ : ℕ) {m : ℕ} (hm : 0 < m) :
    0 < checkIntegral R j₀ m := by
  have hw : ∀ j, 0 < checkWeight R j₀ j := fun j =>
    zero_lt_one.trans_le (checkWeight_ge_one hR j₀ j)
  have hs : 0 < ∑ j ∈ range m, checkWeight R j₀ j / ((j₀ : ℝ) + j + 1) := by
    apply (div_pos (hw 0) (show 0 < (j₀ : ℝ) + 0 + 1 by positivity)).trans_le
    exact single_le_sum (fun j _ => div_nonneg (hw j).le (by positivity)) (mem_range.mpr hm)
  exact div_pos hs ((Nat.cast_pos.mpr hm).trans_le (checkNormalizer_ge hR j₀ m))

/-- Appending the next, smaller term strictly lowers the flat average. -/
theorem flatIntegral_strictAntiOn (K : ℕ) :
    StrictAntiOn (flatIntegral K) (Set.Ici 1) := by
  apply strictAntiOn_of_succ_lt ordConnected_Ici
  intro N _ hN _
  have hN₀ : 0 < N := hN
  have hd : (0 : ℝ) < N := Nat.cast_pos.mpr hN₀
  have hnext : 1 / ((K : ℝ) + N + 1) < flatIntegral K N := by
    rw [flatIntegral, lt_div_iff₀ hd]
    have hs : (∑ _i ∈ range N, 1 / ((K : ℝ) + N + 1)) <
        ∑ i ∈ range N, 1 / ((K : ℝ) + i + 1) := by
      apply sum_lt_sum
      · intro i hi
        have hlt : (i : ℝ) < N := Nat.cast_lt.mpr (mem_range.mp hi)
        exact (div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)).le
      · refine ⟨0, mem_range.mpr hN₀, ?_⟩
        exact div_lt_div_of_pos_left zero_lt_one (by positivity) (by push_cast; linarith)
    simpa [mul_comm, nsmul_eq_mul] using hs
  have hsum : ∑ i ∈ range N, 1 / ((K : ℝ) + i + 1) = (N : ℝ) * flatIntegral K N := by
    rw [flatIntegral, ← mul_div_assoc, mul_comm (N : ℝ), mul_div_cancel_right₀ _ hd.ne']
  change flatIntegral K (N + 1) < flatIntegral K N
  conv_lhs => rw [flatIntegral, sum_range_succ, hsum, Nat.cast_add, Nat.cast_one]
  rw [div_lt_iff₀ (by positivity)]
  nlinarith only [hnext]

/-- The average of the shifted reciprocal sequence tends to zero. -/
theorem tendsto_flatIntegral (K : ℕ) : Tendsto (flatIntegral K) atTop (𝓝 0) := by
  have h : Tendsto (fun i : ℕ => (K : ℝ) + i + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have h' : Tendsto (fun i : ℕ => 1 / ((K : ℝ) + i + 1)) atTop (𝓝 0) := by
    rw [show (fun i : ℕ => 1 / ((K : ℝ) + i + 1)) =
      (fun x : ℝ => x⁻¹) ∘ (fun i : ℕ => (K : ℝ) + i + 1) by ext i; exact one_div _]
    exact tendsto_inv_atTop_zero.comp h
  convert h'.cesaro using 1
  funext n
  rw [flatIntegral, div_eq_inv_mul]

private theorem tendsto_checkIntegral {R : ℝ} (hR : 0 < R) {j₀ : ℕ} (hj₀ : 0 < j₀) :
    Tendsto (checkIntegral R j₀) atTop (𝓝 0) := by
  let C := 2 * (j₀ : ℝ)^2 / R^j₀
  let D := 1 + C / (j₀ : ℝ)
  have hC : 0 ≤ C := by positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hw (j : ℕ) : checkWeight R j₀ j ≤ D := by
    dsimp [checkWeight, D, C]
    exact add_le_add_right (div_le_div_of_nonneg_left hC (Nat.cast_pos.mpr hj₀)
      (le_add_of_nonneg_right (Nat.cast_nonneg j))) 1
  have hlim : Tendsto (fun m => D * flatIntegral j₀ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_flatIntegral j₀).const_mul D
  refine tendsto_const_nhds.squeeze' hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    exact (checkIntegral_pos hR j₀ hm).le
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let S := ∑ j ∈ range m, checkWeight R j₀ j / ((j₀ : ℝ) + j + 1)
    change S / checkNormalizer R j₀ m ≤ D * flatIntegral j₀ m
    have hS : 0 ≤ S := sum_nonneg fun j _ =>
      div_nonneg ((zero_le_one.trans (checkWeight_ge_one hR j₀ j))) (by positivity)
    calc
      _ ≤ S / (m : ℝ) := div_le_div_of_nonneg_left hS hm₀ (checkNormalizer_ge hR j₀ m)
      _ ≤ (∑ j ∈ range m, D * (1 / ((j₀ : ℝ) + j + 1))) / (m : ℝ) := by
        apply div_le_div_of_nonneg_right _ hm₀.le
        exact sum_le_sum fun j _ => by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (hw j) (by positivity)
      _ = _ := by rw [← mul_sum, mul_div_assoc]; rfl

private theorem flatIntegral_bracket (K : ℕ) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ flatIntegral K 1) :
    ∃ N : ℕ, 1 ≤ N ∧ flatIntegral K (N + 1) < a ∧ a ≤ flatIntegral K N := by
  classical
  have hh : ∃ n : ℕ, flatIntegral K (n + 2) < a := by
    have h := (tendsto_flatIntegral K).comp (tendsto_add_atTop_nat 2)
    exact (h.eventually (gt_mem_nhds ha)).exists
  let n := Nat.find hh
  refine ⟨n + 1, by omega, Nat.find_spec hh, ?_⟩
  by_cases hn : n = 0
  · simpa [hn] using ha₁
  · have H := Nat.find_min hh (show n - 1 < Nat.find hh by change n - 1 < n; omega)
    rw [show n - 1 + 2 = n + 1 by omega] at H
    exact le_of_not_gt H

/-- An exact design rate is equivalent to the corresponding integral equation. -/
theorem mixedIntegral_rate_iff {R : ℝ} {j₀ m K N : ℕ} {θ : ℝ}
    (hR : R < 1) (hN : 1 ≤ N) (hθ : θ ∈ Ico (0 : ℝ) 1) :
    mixedDesignRate R j₀ m K N θ = R ↔
      mixedIntegral K N θ = checkIntegral R j₀ m / (1 - R) := by
  have hp : 0 < mixedIntegral K N θ := by
    unfold mixedIntegral
    have ha : 0 < 1 - θ := sub_pos.mpr hθ.2
    exact add_pos_of_pos_of_nonneg (mul_pos ha (flatIntegral_pos K (by omega)))
      (mul_nonneg hθ.1 (flatIntegral_pos K (by omega)).le)
  rw [mixedDesignRate, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add',
    show (1 - R = checkIntegral R j₀ m / mixedIntegral K N θ) ↔
      (checkIntegral R j₀ m / mixedIntegral K N θ = 1 - R) from eq_comm,
    div_eq_iff hp.ne', eq_div_iff (sub_pos.mpr hR).ne']
  constructor <;> intro h <;> rw [mul_comm] <;> exact h.symm

/-- The existence and uniqueness part of Lemma 7. The number of check terms
`m` corresponds to `M' = M - j₀ + 1`. The theorem covers all sufficiently
large check truncations, with the mixing endpoint assigned to the next block. -/
theorem eventually_exactRateMatch {R : ℝ} (hR : 0 < R) (hR' : R < 1)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (K : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃! p : ℕ × ℝ,
      1 ≤ p.1 ∧ p.2 ∈ Ico (0 : ℝ) 1 ∧ mixedDesignRate R j₀ m K p.1 p.2 = R := by
  have hq : 0 < 1 - R := sub_pos.mpr hR'
  have hlim : Tendsto (fun m => checkIntegral R j₀ m / (1 - R)) atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_checkIntegral hR (by omega : 0 < j₀)).div_const (1 - R)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually (gt_mem_nhds (flatIntegral_pos K
    (by norm_num : 0 < 1)))] with m hm hupper
  let a := checkIntegral R j₀ m / (1 - R)
  have ha : 0 < a := div_pos (checkIntegral_pos hR j₀ hm) hq
  obtain ⟨N, hN, hlow, hhi⟩ := flatIntegral_bracket K ha (le_of_lt hupper)
  let θ := (flatIntegral K N - a) / (flatIntegral K N - flatIntegral K (N + 1))
  have hgap : 0 < flatIntegral K N - flatIntegral K (N + 1) :=
    sub_pos.mpr (flatIntegral_strictAntiOn K hN (Set.mem_Ici.mpr (by omega) : N + 1 ∈ Set.Ici 1) (by omega))
  have hθ : θ ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hhi) hgap.le, (div_lt_one hgap).mpr (by linarith)⟩
  have heq : mixedIntegral K N θ = a := by
    dsimp [mixedIntegral, θ]
    field_simp [hgap.ne']
    ring
  refine ⟨(N, θ), ⟨hN, hθ, (mixedIntegral_rate_iff hR' hN hθ).mpr heq⟩, ?_⟩
  rintro ⟨N', θ'⟩ ⟨hN', hθ', hrate⟩
  have hmix := (mixedIntegral_rate_iff hR' hN' hθ').mp hrate
  change mixedIntegral K N' θ' = a at hmix
  have hgap' : 0 < flatIntegral K N' - flatIntegral K (N' + 1) :=
    sub_pos.mpr (flatIntegral_strictAntiOn K hN' (Set.mem_Ici.mpr (by omega) : N' + 1 ∈ Set.Ici 1) (by omega))
  have hhi' : a ≤ flatIntegral K N' := by
    unfold mixedIntegral at hmix
    nlinarith only [hmix, mul_nonneg hθ'.1 hgap'.le]
  have hlow' : flatIntegral K (N' + 1) < a := by
    unfold mixedIntegral at hmix
    nlinarith only [hmix, mul_pos (sub_pos.mpr hθ'.2) hgap']
  have hNN : N' = N := by
    rcases lt_trichotomy N' N with h | h | h
    · have hle := (flatIntegral_strictAntiOn K).antitoneOn
        (show N' + 1 ∈ Set.Ici 1 from Set.mem_Ici.mpr (by omega)) hN (show N' + 1 ≤ N by omega)
      linarith
    · exact h
    · have hle := (flatIntegral_strictAntiOn K).antitoneOn
        (show N + 1 ∈ Set.Ici 1 from Set.mem_Ici.mpr (by omega)) hN' (show N + 1 ≤ N' by omega)
      linarith
  subst N'
  have hx : θ' * (flatIntegral K N - flatIntegral K (N + 1)) = flatIntegral K N - a := by
    unfold mixedIntegral at hmix
    linarith
  exact Prod.ext rfl ((eq_div_iff hgap.ne').mpr hx)

/-- The flat integral formula by integration of each monomial. -/
theorem integral_flatPolynomial (K N : ℕ) :
    (∫ z in (0 : ℝ)..1, flatPolynomial K N z) = flatIntegral K N := by
  unfold flatPolynomial flatIntegral
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum]
  · congr 1
    apply sum_congr rfl
    intro i _
    rw [integral_pow]
    push_cast
    simp
  · exact fun i _ => (continuous_id.pow (K + i)).intervalIntegrable _ _

/-- The check integral formula by integration of each monomial. -/
theorem integral_checkPolynomial (R : ℝ) (j₀ m : ℕ) :
    (∫ z in (0 : ℝ)..1, checkPolynomial R j₀ m z) = checkIntegral R j₀ m := by
  unfold checkPolynomial checkIntegral
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum]
  · congr 1
    apply sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    simp [div_eq_mul_inv]
  · exact fun j _ => (continuous_const.mul (continuous_id.pow (j₀ + j))).intervalIntegrable _ _

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity
