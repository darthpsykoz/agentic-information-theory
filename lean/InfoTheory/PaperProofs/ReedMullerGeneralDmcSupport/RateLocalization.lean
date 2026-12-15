import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.BinomialRate
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.BinomialLowerTail

/-! Order localization and Pascal drift for the two-phase Reed–Muller proof. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open Filter Finset
open scoped BigOperators Topology

theorem binomialRate_full (m : ℕ) : binomialRate m m = 1 := by
  unfold binomialRate
  have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.sum_range_choose m)
  push_cast at h
  rw [h, div_self (by positivity)]

/-- Reflection of the complementary fair-binomial tail across its mean. -/
theorem binomialRate_add_reflected {m r : ℕ} (hr : r < m) :
    binomialRate m r + binomialRate m (m-r-1) = 1 := by
  have hSplit : r+1+(m-r-1+1) = m+1 := by omega
  have hTotal := congrArg (fun n : ℕ => (n : ℝ)) (Nat.sum_range_choose m)
  push_cast at hTotal
  rw [← hSplit, Finset.sum_range_add] at hTotal
  have hReflected :
      (∑ i ∈ range (m-r-1+1), (m.choose (r+1+i) : ℝ)) =
       ∑ i ∈ range (m-r-1+1), (m.choose i : ℝ) := by
    rw [← Finset.sum_range_reflect (fun i => (m.choose i : ℝ))]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show m-r-1+1-1-i = m-(r+1+i) by omega, Nat.choose_symm (by omega)]
  unfold binomialRate
  rw [← add_div, ← hReflected, hTotal, div_self (by positivity)]

/-- A fixed two-sided nonzero rate margin confines the monomial order
to a square-root window around half the dimension. -/
theorem order_window_of_binomial_rate_bounds {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m r : ℕ, 1 ≤ m → r ≤ m →
      η ≤ binomialRate m r → binomialRate m r ≤ 1-η →
      |(r : ℝ) - (m : ℝ)/2| ≤ K * Real.sqrt (m : ℝ) := by
  let K := Real.sqrt (1/η)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  refine ⟨K, hK, fun m r hm hr hLow hHigh => ?_⟩
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hηInv : η⁻¹ ≤ 2*K^2 := by
    dsimp [K]
    rw [Real.sq_sqrt (by positivity : 0 ≤ (1:ℝ)/η), one_div]
    linarith [inv_pos.mpr hη]
  have hSmall : Real.exp (-2 * K^2) < η := by
    rw [show -2*K^2 = -(2*K^2) by ring, Real.exp_neg]
    apply (inv_lt_comm₀ (Real.exp_pos _) hη).mpr
    have h := Real.add_one_le_exp (2*K^2)
    linarith
  have hTail (j : ℕ) (hj : j ≤ m) (hSep : K * Real.sqrt (m : ℝ) ≤ (m : ℝ)/2 - (j : ℝ)) :
      binomialRate m j < η := by
    have hSep' : 0 ≤ (m : ℝ)/2 - (j : ℝ) := (mul_nonneg hK (Real.sqrt_nonneg _)).trans hSep
    have hs := (mul_le_mul hSep hSep (mul_nonneg hK (Real.sqrt_nonneg _)) hSep')
    rw [← sq, ← sq, mul_pow, Real.sq_sqrt hm'.le] at hs
    have hExp : -2 * ((m : ℝ)/2 - (j : ℝ))^2 / (m : ℝ) ≤ -2 * K^2 := by
      apply (div_le_iff₀ hm').mpr
      nlinarith only [hs]
    apply lt_of_le_of_lt _ hSmall
    apply le_trans _ (Real.exp_le_exp.mpr hExp)
    unfold binomialRate
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact binomial_cumulative_lower_tail m j hm hj hSep'
  have hrlt : r < m := by
    by_contra! h
    obtain rfl : r = m := le_antisymm hr h
    rw [binomialRate_full] at hHigh
    linarith
  rw [abs_le]
  constructor
  · by_contra! h
    exact (not_lt_of_ge hLow) (hTail r hr (by linarith))
  · by_contra! h
    let j := m-r-1
    have hj : (j : ℝ) = (m : ℝ) - (r : ℝ) - 1 := by
      dsimp [j]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hLower : η ≤ binomialRate m j := by
      have he := binomialRate_add_reflected hrlt
      change binomialRate m r + binomialRate m j = 1 at he
      linarith
    exact (not_lt_of_ge hLower) (hTail j (by dsimp [j]; omega) (by rw [hj]; linarith))

/-- A strictly interior limiting rate yields the order window used
in the asymptotic decoding theorem. -/
theorem eventual_order_window_of_binomial_rate_limit (r : ℕ → ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hr : ∀ m : ℕ, 1 ≤ m → r m ≤ m)
    (hLim : Tendsto (fun m : ℕ => binomialRate m (r m)) atTop (𝓝 ρ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m : ℕ in atTop, |(r m : ℝ) - (m : ℝ)/2| ≤ K*Real.sqrt (m : ℝ) := by
  let η := min ρ (1-ρ) / 2
  have hη : 0 < η := div_pos (lt_min hρ (by linarith)) (by norm_num)
  have hηρ : η < ρ := by dsimp [η]; linarith [min_le_left ρ (1-ρ)]
  have hρη : ρ < 1-η := by dsimp [η]; linarith [min_le_right ρ (1-ρ)]
  obtain ⟨K, hK, hWindow⟩ := order_window_of_binomial_rate_bounds hη (hηρ.trans hρ₁)
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ), hLim.eventually (Ioo_mem_nhds hηρ hρη)] with m hm hb
  exact hWindow m (r m) hm (hr m hm) hb.1.le hb.2.le

/-- Summing the checked Pascal steps controls rate drift over any
finite change in dimension. -/
theorem binomialRate_drift (n r s : ℕ) (hn : 0 < n) :
    binomialRate n r - binomialRate (n+s) r ≤ (s : ℝ)/(2*Real.sqrt (n : ℝ)) := by
  have hDen : 0 < 2*Real.sqrt (n : ℝ) := by positivity
  induction s with
  | zero => simp
  | succ s ih =>
      have hStep := (binomialRate_pascal_step (n+s) r).2.2
      have hRoot : Real.sqrt (n : ℝ) ≤ Real.sqrt ((↑(n+s) : ℝ)+1) := by
        apply Real.sqrt_le_sqrt
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) s]
      have hStep' : binomialRate (n+s) r - binomialRate ((n+s)+1) r ≤
          1/(2*Real.sqrt (n : ℝ)) :=
        hStep.trans (div_le_div_of_nonneg_left zero_le_one hDen (by linarith))
      rw [Nat.add_succ, Nat.cast_succ, add_div]
      linarith

run_cmd do
  for result in #[``binomialRate_full, ``binomialRate_add_reflected, ``order_window_of_binomial_rate_bounds,
      ``eventual_order_window_of_binomial_rate_limit, ``binomialRate_drift] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
