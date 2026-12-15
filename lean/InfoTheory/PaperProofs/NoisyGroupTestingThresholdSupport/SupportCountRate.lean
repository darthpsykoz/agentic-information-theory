import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.InformationUniformEstimates
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Bounds

/-! Exact asymptotic rate normalization for uniform supports of floor sparsity. -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

theorem logSupportCount_upper {θ : ℝ} {n : ℕ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hn : 1 ≤ n) :
    let k := ⌊(n : ℝ)^θ⌋₊
    Real.log (n.choose k : ℝ) ≤ (1-θ)*k*Real.log n + k*(1+Real.log 2) := by
  intro k
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk₀ : 0 < k := Nat.floor_pos.mpr (Real.one_le_rpow hn₁ hθ.1.le)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk₀
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk₀
  have hk : k ≤ n := by
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₁ hθ.2.le
  have hfloor : (n : ℝ)^θ < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hdouble : (n : ℝ)^θ ≤ 2*(k : ℝ) := by linarith only [hfloor,hk₁]
  have hlogfloor := Real.log_le_log (Real.rpow_pos_of_pos hn₀ _) hdouble
  rw [Real.log_rpow hn₀, Real.log_mul (by norm_num) hkpos.ne'] at hlogfloor
  have hs := Stirling.le_log_factorial_stirling hk₀.ne'
  have hfac : (k : ℝ)*Real.log k-k ≤ Real.log (k.factorial : ℝ) := by
    have hp : 1 ≤ 2*Real.pi := by linarith [Real.two_le_pi]
    linarith only [hs,Real.log_nonneg hk₁,Real.log_nonneg hp]
  have hchoose : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hfac₀ : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hu := Real.log_le_log hchoose (Nat.choose_le_pow_div (α := ℝ) k n)
  rw [Real.log_div (by positivity) hfac₀.ne', Real.log_pow] at hu
  nlinarith only [hu,hfac,mul_le_mul_of_nonneg_left hlogfloor hkpos.le]

/-- The number of bits per normalized test at floor sparsity. -/
theorem supportCount_bits_normalization {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => Real.log (n.choose ⌊(n : ℝ)^θ⌋₊ : ℝ) /
      Real.log 2 / ((⌊(n : ℝ)^θ⌋₊ : ℝ) * Real.log n))
      atTop (𝓝 ((1-θ)/Real.log 2)) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall : Tendsto (fun n : ℕ => (1+Real.log 2) / Real.log n / Real.log 2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1+Real.log 2)) |>.div_atTop hL).div_const (Real.log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := (1-θ)/Real.log 2)).add hsmall) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ),hL.eventually_ge_atTop 1] with n hn hnL
    let k := ⌊(n : ℝ)^θ⌋₊
    have hk : (0 : ℝ) < k := by
      exact_mod_cast Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hn) hθ.1.le)
    have hLn : 0 < Real.log n := zero_lt_one.trans_le hnL
    rw [div_div, mul_comm (Real.log 2), le_div_iff₀ (by positivity)]
    have he : (1-θ)/Real.log 2*((k : ℝ)*Real.log n*Real.log 2) = (1-θ)*k*Real.log n := by
      field_simp
    rw [he]
    exact logSupportCount_lower hθ hn
  · filter_upwards [eventually_ge_atTop (1 : ℕ),hL.eventually_ge_atTop 1] with n hn hnL
    let k := ⌊(n : ℝ)^θ⌋₊
    have hk : (0 : ℝ) < k := by
      exact_mod_cast Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hn) hθ.1.le)
    have hLn : 0 < Real.log n := zero_lt_one.trans_le hnL
    rw [div_div, mul_comm (Real.log 2), div_le_iff₀ (by positivity)]
    have he : ((1-θ)/Real.log 2 + (1+Real.log 2)/Real.log n/Real.log 2) *
        ((k : ℝ)*Real.log n*Real.log 2) = (1-θ)*k*Real.log n+k*(1+Real.log 2) := by
      field_simp
    rw [he]
    exact logSupportCount_upper hθ hn

open Lean in
run_cmd do
  let env ← Lean.MonadEnv.getEnv
  for decl in #[``logSupportCount_upper, ``supportCount_bits_normalization] do
    let forbidden := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless forbidden.isEmpty do
      throwError "{decl} depends on disallowed axioms: {forbidden}"
