import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.BlockErrorDecay
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.MonomialBasis

/-! From the checked block bound to the printed universal achievability corollary. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory InfoTheory.Problems.ReedMullerCapacityGeneralDmc Filter Finset
open scoped BigOperators Topology

private abbrev Point (m : ℕ) := Fin m → ZMod 2

private theorem binomialRate_succ_order (m r : ℕ) :
    binomialRate m (r+1) - binomialRate m r = (m.choose (r+1):ℝ)/(2:ℝ)^m := by
  unfold binomialRate
  rw [Finset.sum_range_succ, add_div, add_sub_cancel_left]

private theorem interior_binomial_rate_sequence {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ r : ℕ → ℕ, (∀ m, r m ≤ m ∧ ρ ≤ binomialRate m (r m)) ∧
      Tendsto (fun m : ℕ => binomialRate m (r m)) atTop (𝓝 ρ) := by
  let hEx (m : ℕ) : ∃ r : ℕ, ρ ≤ binomialRate m r := ⟨m, by rw [binomialRate_full]; exact hρ₁.le⟩
  let r (m : ℕ) := Nat.find (hEx m)
  have hr (m : ℕ) : r m ≤ m :=
    Nat.find_min' (hEx m) (by rw [binomialRate_full]; exact hρ₁.le)
  have hLow (m : ℕ) : ρ ≤ binomialRate m (r m) := Nat.find_spec (hEx m)
  refine ⟨r, fun m => ⟨hr m, hLow m⟩, ?_⟩
  have hStep (m j : ℕ) : (m.choose j:ℝ)/(2:ℝ)^m ≤ (Real.sqrt ((m:ℝ)+1))⁻¹ := by
    have h := choose_le_two_pow_div_sqrt m j
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^m)).mpr
    simpa only [div_eq_mul_inv, mul_comm] using h
  have hUpper (m : ℕ) : binomialRate m (r m) ≤ ρ + (Real.sqrt ((m:ℝ)+1))⁻¹ := by
    by_cases h0 : r m = 0
    · rw [h0]
      have hBase : binomialRate m 0 = (m.choose 0:ℝ)/(2:ℝ)^m := by simp [binomialRate]
      rw [hBase]
      linarith [hStep m 0]
    · have hPrev : binomialRate m (r m-1) < ρ :=
        lt_of_not_ge (Nat.find_min (hEx m) (show r m-1 < r m by omega))
      have hDiff := binomialRate_succ_order m (r m-1)
      rw [show r m-1+1 = r m by omega] at hDiff
      linarith [hStep m (r m)]
  have hAtTop : Tendsto (fun m : ℕ => Real.sqrt ((m:ℝ)+1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hTo : Tendsto (fun m : ℕ => ρ + (Real.sqrt ((m:ℝ)+1))⁻¹) atTop (𝓝 ρ) := by
    simpa only [add_zero, Pi.inv_apply] using tendsto_const_nhds.add hAtTop.inv_tendsto_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTo hLow hUpper

private theorem eventually_small_positive_decay {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 5*(2:ℝ)^(-v*Real.sqrt (m:ℝ)*log2 (m:ℝ)) ≤ ε := by
  have hLn : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hSqrt : Tendsto (fun m : ℕ => Real.sqrt (m:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ), hSqrt.eventually_ge_atTop ((5/ε)/(v*Real.log 2))]
    with m hm hS
  have hL : 1 ≤ log2 (m:ℝ) := by
    unfold log2
    apply (le_div_iff₀ hLn).mpr
    simpa only [one_mul] using Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hm)
  let x := Real.sqrt (m:ℝ)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hComp : 5/ε ≤ Real.exp (v*x*Real.log 2) := by
    have hh := (div_le_iff₀ (mul_pos hv hLn)).mp hS
    change 5/ε ≤ x*(v*Real.log 2) at hh
    linarith [Real.add_one_le_exp (v*x*Real.log 2), show x*(v*Real.log 2) = v*x*Real.log 2 by ring]
  have hDecay : (2:ℝ)^(-v * x * log2 (m:ℝ)) ≤ (Real.exp (v*x*Real.log 2))⁻¹ := by
    rw [← Real.exp_neg, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hL (mul_nonneg (mul_nonneg hv.le hx) hLn.le)]
  change 5*(2:ℝ)^(-v*x*log2 (m:ℝ)) ≤ ε
  calc
    _ ≤ 5*(Real.exp (v*x*Real.log 2))⁻¹ := mul_le_mul_of_nonneg_left hDecay (by norm_num)
    _ ≤ ε := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact (div_le_iff₀ hε).mp hComp |>.trans_eq (mul_comm _ _)

/-- Corollary 1, with an eventual threshold at least one, the actual normalized
dimension, and a deterministic code-valued decoder. -/
theorem reed_muller_uniform_input_achievability {k : ℕ} (W : DMC Bool (Fin k)) {R ε : ℝ}
    (hR : 0 ≤ R) (hRI : R < W.mutualInfo ProbDist.uniform) (hε : 0 < ε) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∃ (r : ℕ) (d : (Point m → Fin k) → reedMullerCode m r),
        r ≤ m ∧ R ≤ (Module.finrank (ZMod 2) (reedMullerCode m r) : ℝ)/(2:ℝ)^m ∧ rmDecoderRisk W d ≤ ε := by
  let ρ := (R+W.mutualInfo ProbDist.uniform)/2
  have hRρ : R < ρ := by dsimp [ρ]; linarith
  have hρ : 0 < ρ := hR.trans_lt hRρ
  have hρI : ρ < W.mutualInfo ProbDist.uniform := by dsimp [ρ]; linarith
  have hMI := InfoTheory.Known.dmc_mutualInfo_le_log_card_input W ProbDist.uniform
  have hOne : log2 (Fintype.card Bool:ℝ) = 1 := by
    rw [Fintype.card_bool, Nat.cast_ofNat]
    exact div_self (Real.log_pos (by norm_num)).ne'
  obtain ⟨r,hr,hLim⟩ := interior_binomial_rate_sequence hρ (hρI.trans_le (hMI.trans hOne.le))
  obtain ⟨c₀,hc₀,m₁,_,hBoth⟩ := reed_muller_bit_and_block_map_decay W r hρ hρI (fun m _ => (hr m).1) hLim
  obtain ⟨m₂,h₂⟩ := eventually_atTop.mp (eventually_small_positive_decay (half_pos hc₀) hε)
  refine ⟨max 1 (max m₁ m₂), le_max_left _ _, fun m hm => ⟨r m, rmBlockMapDecoder W, (hr m).1, ?_, ?_⟩⟩
  · have hRate : (Module.finrank (ZMod 2) (reedMullerCode m (r m)):ℝ)/(2:ℝ)^m =
        binomialRate m (r m) := by
      rw [reedMuller_finrank_eq_binomial_sum, binomialRate]
      push_cast
      rfl
    rw [hRate]
    exact hRρ.le.trans (hr m).2
  · exact ((hBoth m ((le_max_left _ _).trans ((le_max_right _ _).trans hm))).2).trans
      (h₂ m ((le_max_right _ _).trans ((le_max_right _ _).trans hm)))

run_cmd do
  for result in #[``reed_muller_uniform_input_achievability] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
