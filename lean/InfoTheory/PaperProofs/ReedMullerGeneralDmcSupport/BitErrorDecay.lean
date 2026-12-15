import InfoTheory.Known.Channels
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.BoostingAsymptotics
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.EntropyInitializationPosterior
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.RateLocalization

/-! The exact asymptotic extrinsic bit-MAP bound for the actual channel. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory Filter
open scoped Topology

private theorem uniform_capacity_le_one {k : ℕ} (W : DMC Bool (Fin k)) :
    W.mutualInfo ProbDist.uniform ≤ 1 := by
  have h := InfoTheory.Known.dmc_mutualInfo_le_log_card_input W ProbDist.uniform
  have hLog : log2 (Fintype.card Bool : ℝ) = 1 := by
    rw [Fintype.card_bool, Nat.cast_ofNat]
    exact div_self (Real.log_pos (by norm_num)).ne'
  exact h.trans hLog.le

set_option maxHeartbeats 800000 in
/-- For every strictly subcritical rate limit, the prescribed schedule starts
at a dimension with a positive posterior second moment and admissible depth. -/
theorem eventual_boosting_initialization {k : ℕ} (W : DMC Bool (Fin k)) (r : ℕ → ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρI : ρ < W.mutualInfo ProbDist.uniform)
    (hr : ∀ m : ℕ, 1 ≤ m → r m ≤ m)
    (hLim : Tendsto (fun m : ℕ => binomialRate m (r m)) atTop (𝓝 ρ)) :
    ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∃ n s : ℕ,
      n+s+s = m ∧ 1 ≤ n ∧ r m ≤ n ∧ 4 * boostingDepth m ≤ r m ∧
      (γ/2)*Real.sqrt (m : ℝ) ≤ (s : ℝ) ∧
      δ ≤ extrinsicPosteriorSecondMoment (m := n) (r := r m) W := by
  let Δ := (W.mutualInfo ProbDist.uniform - ρ)/2
  let γ := Δ/4
  have hΔ : 0 < Δ := half_pos (sub_pos.mpr hρI)
  have hγ : 0 < γ := div_pos hΔ (by norm_num)
  obtain ⟨K, hK, hWin⟩ :=
    eventual_order_window_of_binomial_rate_limit r hρ (hρI.trans_le (uniform_capacity_le_one W)) hr hLim
  have hRate : ∀ᶠ m in atTop, binomialRate m (r m) ≤ ρ + Δ/2 :=
    hLim.eventually (eventually_le_nhds (show ρ < ρ + Δ/2 by linarith))
  have hLn : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hSqrt : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let B := max (8*K) (max (8*γ) (max (2/γ) (8/Real.log 2)))
  refine ⟨γ, Δ^2, hγ, sq_pos_of_pos hΔ, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ), hWin, hRate, hSqrt.eventually_ge_atTop B] with m hm hOrder hTop hBig
  let x := Real.sqrt (m : ℝ)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hx : 0 < x := Real.sqrt_pos.mpr hm'
  have hx₂ : x^2 = (m : ℝ) := Real.sq_sqrt hm'.le
  have hXK : 8*K ≤ x := (le_max_left _ _).trans hBig
  have hXγ : 8*γ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hBig
  have hXfloor : 2/γ ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hBig
  have hXlog : 8/Real.log 2 ≤ x := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hBig
  let s : ℕ := ⌊γ*x⌋₊
  have hsUp : (s : ℝ) ≤ γ*x := Nat.floor_le (mul_nonneg hγ.le hx.le)
  have hsFloor : γ*x < (s : ℝ)+1 := Nat.lt_floor_add_one _
  have hsLo : γ/2*x ≤ (s : ℝ) := by
    have h := (div_le_iff₀ hγ).mp hXfloor
    linarith
  have hR := abs_le.mp hOrder
  have hKL : K*x ≤ (m:ℝ)/8 := by
    nlinarith only [mul_le_mul_of_nonneg_right hXK hx.le, hx₂]
  have hsM : (s : ℝ) ≤ (m : ℝ)/8 := by
    apply hsUp.trans
    nlinarith only [mul_le_mul_of_nonneg_right hXγ hx.le, hx₂]
  have hsNat : s+s ≤ m := by
    exact_mod_cast (show (s:ℝ)+(s:ℝ) ≤ (m:ℝ) by linarith)
  let n := m-(s+s)
  have hnCast : (n : ℝ) = (m : ℝ)-((s:ℝ)+(s:ℝ)) := by simp [n, Nat.cast_sub hsNat]
  have hnM : 3*(m:ℝ)/4 ≤ (n:ℝ) := by linarith
  have hn : 1 ≤ n := by
    have hm'' : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    exact_mod_cast (show (1:ℝ) ≤ (n:ℝ) by linarith)
  have hRn : r m ≤ n := by exact_mod_cast (show (r m:ℝ) ≤ (n:ℝ) by linarith [hR.2])
  have hNR : Real.sqrt (n:ℝ) ≥ x/2 := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hnM, hx₂, hm'.le]
  have hPhaseDrift : binomialRate n (r m) - binomialRate m (r m) ≤ Δ/2 := by
    have hStep := binomialRate_drift n (r m) (s+s) hn
    have hmEq : n+(s+s) = m := by dsimp [n]; omega
    rw [hmEq, Nat.cast_add] at hStep
    have hDen : 0 < 2*Real.sqrt (n:ℝ) := by positivity
    apply hStep.trans
    apply (div_le_iff₀ hDen).mpr
    have hu := mul_le_mul_of_nonneg_left hNR hΔ.le
    dsimp [γ] at hsUp
    nlinarith only [hsUp, hu]
  have hGap : Δ ≤ W.mutualInfo ProbDist.uniform - binomialRate n (r m) := by
    dsimp [Δ] at hPhaseDrift hTop ⊢
    linarith
  have hStart := reed_muller_secondMoment_ge_gap_sq W hRn hΔ.le hGap
  have hLog : log2 (m:ℝ) ≤ (m:ℝ)/4 := by
    unfold log2
    apply (div_le_iff₀ hLn).mpr
    have hLogEq : Real.log (m:ℝ) = 2*Real.log x := by rw [← hx₂, Real.log_pow]; norm_num
    have hLg := Real.log_le_sub_one_of_pos hx
    have hu := mul_le_mul_of_nonneg_right ((div_le_iff₀ hLn).mp hXlog) hx.le
    rw [hLogEq, ← hx₂]
    nlinarith only [hu, hLg]
  have hDepth : 4*boostingDepth m ≤ r m := by
    have hD := boostingDepth_four_le_log (show 1 ≤ m by omega)
    exact_mod_cast (show 4*(boostingDepth m:ℝ) ≤ (r m:ℝ) by linarith [hR.1])
  exact ⟨n, s, by dsimp [n]; omega, hn, hRn, hDepth, hsLo, hStart⟩

set_option maxHeartbeats 800000 in
/-- Theorem 1(1), with the printed `2^(-c₀ * sqrt m * log2 m)` rate and the
genuine extrinsic posterior error on the product output distribution. -/
theorem reed_muller_extrinsic_bit_map_error_decay {k : ℕ} (W : DMC Bool (Fin k)) (r : ℕ → ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρI : ρ < W.mutualInfo ProbDist.uniform)
    (hr : ∀ m : ℕ, 1 ≤ m → r m ≤ m)
    (hLim : Tendsto (fun m : ℕ => binomialRate m (r m)) atTop (𝓝 ρ)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      extrinsicBitError (m := m) (r := r m) W ≤
        (2:ℝ)^(-c₀ * Real.sqrt (m:ℝ) * log2 (m:ℝ)) := by
  obtain ⟨γ, δ, hγ, hδ, hInit⟩ := eventual_boosting_initialization W r hρ hρI hr hLim
  obtain ⟨a, ha, hFirst⟩ := eventual_first_phase_endpoint hγ hδ
  let c₀ := γ/16
  have hc₀ : 0 < c₀ := div_pos hγ (by norm_num)
  have hEventually : ∀ᶠ m : ℕ in atTop,
      extrinsicBitError (m := m) (r := r m) W ≤
        (2:ℝ)^(-c₀ * Real.sqrt (m:ℝ) * log2 (m:ℝ)) := by
    filter_upwards [eventually_ge_atTop (1:ℕ), hInit, hFirst, eventual_second_phase_factor W ha]
      with m hm hmInit hmFirst hmSecond
    obtain ⟨n, s, hmm, hn, hrn, hDepth, hs, hStart⟩ := hmInit
    let t := (3/4:ℝ)^s / (2*δ)
    let F := smallErrorFactor (d := boostingDepth m) W t
    let D := (m:ℝ)^(-(1/8:ℝ))
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hEp := hmFirst s hs
    have ht₁ : t ≤ 1 := hEp.trans (Real.exp_le_one_iff.mpr (by linarith [mul_nonneg ha.le (Real.sqrt_nonneg (m:ℝ))]))
    have hF : 0 ≤ F ∧ F ≤ D := hmSecond t ht hEp
    have hD : D ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm) (by norm_num)
    have hFinite := finite_two_phase_bit_error_bound W hn hrn hDepth hδ hStart s (hF.2.trans hD)
    have hM : extrinsicBitError (m := m) (r := r m) W ≤ F^s*t := by
      simpa only [hmm] using hFinite
    apply hM.trans
    calc
      _ ≤ D^s := by
        simpa only [mul_one] using mul_le_mul (pow_le_pow_left₀ hF.1 hF.2 _) ht₁ ht (by positivity)
      _ = Real.exp (-(1/8:ℝ)*(s:ℝ)*Real.log (m:ℝ)) := by
        dsimp [D]
        rw [← Real.rpow_mul_natCast (by positivity), Real.rpow_def_of_pos (by exact_mod_cast hm)]
        congr 1
        ring
      _ ≤ Real.exp (-c₀ * Real.sqrt (m:ℝ) * Real.log (m:ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hL : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast hm)
        dsimp [c₀]
        nlinarith only [mul_le_mul_of_nonneg_right hs hL]
      _ = _ := by
        rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
        unfold log2
        congr 1
        field_simp
  obtain ⟨M, hM⟩ := eventually_atTop.mp hEventually
  exact ⟨c₀, hc₀, max 1 M, le_max_left _ _, fun m hm => hM m ((le_max_right _ _).trans hm)⟩

run_cmd do
  for result in #[``eventual_boosting_initialization, ``reed_muller_extrinsic_bit_map_error_decay] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
