import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Ceiling-to-floor sparsity conversion by adding two items. -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

theorem ceilingSparsity_padding {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop,
      let k := ⌊(n : ℝ)^θ⌋₊
      let K := ⌈(n+2 : ℝ)^θ⌉₊
      k ≤ K ∧ K ≤ k+2 := by
  have hneg : θ-1 = -(1-θ) := by ring
  have hsmall : Tendsto (fun n : ℕ => (n : ℝ)^(θ-1)) atTop (𝓝 0) :=
    hneg ▸ (tendsto_rpow_neg_atTop (sub_pos.mpr hθ.2)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hsmall.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num)]
    with n hn hs k K
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN₀ : 0 < (n+2 : ℝ) := by positivity
  have hnd : ∀ x ∈ Ioo (n : ℝ) (n+2), DifferentiableAt ℝ (fun z : ℝ => z^θ) x :=
    fun x hx => (Real.hasDerivAt_rpow_const (Or.inl ((hn₀.trans hx.1).ne'))).differentiableAt
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope (fun z : ℝ => z^θ)
    (show (n : ℝ) < n+2 by linarith)
    (Real.continuous_rpow_const hθ.1.le).continuousOn
    (fun x hx => (hnd x hx).differentiableWithinAt)
  have hDx := (Real.hasDerivAt_rpow_const (p := θ) (Or.inl ((hn₀.trans hx.1).ne'))).deriv
  rw [hDx,show (n+2 : ℝ)-n = 2 by ring] at he
  have hxpow := Real.rpow_le_rpow_of_nonpos hn₀ hx.1.le (sub_nonpos.mpr hθ.2.le)
  have hdiff : (n+2 : ℝ)^θ - (n : ℝ)^θ < 1 := by
    have h₁ := mul_le_mul_of_nonneg_left hxpow hθ.1.le
    have h₂ := mul_lt_mul_of_pos_left hs hθ.1
    nlinarith only [h₁,h₂,he,hθ.2]
  have hl : (k : ℝ) ≤ K := (Nat.floor_le (Real.rpow_nonneg hn₀.le _)).trans
    ((Real.rpow_le_rpow hn₀.le (by linarith : (n : ℝ) ≤ n+2) hθ.1.le).trans (Nat.le_ceil _))
  have hu : (K : ℝ) < (k : ℝ)+3 := by
    have h₁ : (K : ℝ) < (n+2 : ℝ)^θ+1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hN₀.le _)
    have h₂ : (n : ℝ)^θ < (k : ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [h₁,h₂,hdiff]
  exact ⟨by exact_mod_cast hl, by
    have hh : K < k+3 := by exact_mod_cast hu
    omega⟩

theorem padding_normalizedBudget {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => ((⌈(n+2 : ℝ)^θ⌉₊ : ℝ)*Real.log (n+2)) /
      ((⌊(n : ℝ)^θ⌋₊ : ℝ)*Real.log n)) atTop (𝓝 1) := by
  let k (n : ℕ) := ⌊(n : ℝ)^θ⌋₊
  let K (n : ℕ) := ⌈(n+2 : ℝ)^θ⌉₊
  have hk : Tendsto (fun n : ℕ => (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop hθ.1).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpad := ceilingSparsity_padding hθ
  have hratio : Tendsto (fun n : ℕ => (K n : ℝ)/k n) atTop (𝓝 1) := by
    have hs : Tendsto (fun n : ℕ => (2 : ℝ)/k n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hk
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hs) ?_ ?_
    · filter_upwards [hpad,hk.eventually_ge_atTop 1] with n hn hkn
      change k n ≤ K n ∧ K n ≤ k n+2 at hn
      have hh : (0 : ℝ) < k n := zero_lt_one.trans_le hkn
      exact (le_div_iff₀ hh).mpr (by simpa using (show (k n : ℝ) ≤ K n by exact_mod_cast hn.1))
    · filter_upwards [hpad,hk.eventually_ge_atTop 1] with n hn hkn
      change k n ≤ K n ∧ K n ≤ k n+2 at hn
      have hh : (0 : ℝ) < k n := zero_lt_one.trans_le hkn
      rw [div_le_iff₀ hh,add_mul,one_mul,div_mul_cancel₀ _ hh.ne']
      exact_mod_cast hn.2
  have hlog : Tendsto (fun n : ℕ => Real.log (n+2)/Real.log n) atTop (𝓝 1) := by
    have hs : Tendsto (fun n : ℕ => Real.log 3/Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hL
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hs) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ),hL.eventually_ge_atTop 1] with n hn hLn
      change 1 ≤ Real.log (n : ℝ) at hLn
      have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      exact (le_div_iff₀ (zero_lt_one.trans_le hLn)).mpr
        (by simpa using Real.log_le_log hn₀ (show (n : ℝ) ≤ n+2 by linarith))
    · filter_upwards [eventually_ge_atTop (1 : ℕ),hL.eventually_ge_atTop 1] with n hn hLn
      change 1 ≤ Real.log (n : ℝ) at hLn
      have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hh := Real.log_le_log (show 0 < (n+2 : ℝ) by positivity)
        (show (n+2 : ℝ) ≤ n*3 by linarith)
      rw [Real.log_mul hn₀.ne' (by norm_num)] at hh
      rw [div_le_iff₀ (zero_lt_one.trans_le hLn),add_mul,one_mul,
        div_mul_cancel₀ _ (zero_lt_one.trans_le hLn).ne']
      exact hh
  simpa only [div_mul_div_comm,one_mul] using hratio.mul hlog

open Lean in
run_cmd do
  for decl in #[``ceilingSparsity_padding, ``padding_normalizedBudget] do
    let forbidden := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless forbidden.isEmpty do
      throwError "{decl} depends on disallowed axioms: {forbidden}"
