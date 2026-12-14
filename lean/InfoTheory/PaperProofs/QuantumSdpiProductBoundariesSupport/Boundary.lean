import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Exact scalar boundary limits for the amplitude-damping examples. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

/-- The SLD ratio evaluated on the two opposite product-basis coherences. -/
noncomputable def sldCoherenceRatio (γ p : ℝ) (n : ℕ) : ℝ :=
  (1-γ)^n * (((1-p)^n + p^n) / ((1-(1-γ)*p)^n + ((1-γ)*p)^n))

/-- The limiting fraction in the product-reference SLD witness. -/
noncomputable def sldBoundaryRatio (γ : ℝ) (n : ℕ) : ℝ :=
  (1-γ)^n / (γ^n + (1-γ)^n)

theorem sldCoherenceRatio_limit (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1)
    {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun p => sldCoherenceRatio γ p n) (𝓝[<] 1) (𝓝 (sldBoundaryRatio γ n)) := by
  have h : γ^n + (1-γ)^n ≠ 0 := (add_pos (pow_pos hγ _) (pow_pos (sub_pos.mpr hγ') _)).ne'
  have htop : ContinuousAt (fun p : ℝ => (1-p)^n + p^n) 1 := by fun_prop
  have hbot : ContinuousAt (fun p : ℝ => (1-(1-γ)*p)^n + ((1-γ)*p)^n) 1 := by fun_prop
  have hc : ContinuousAt (fun p => sldCoherenceRatio γ p n) 1 := by
    exact (htop.div hbot (by simpa only [mul_one, sub_sub_cancel] using h)).const_mul _
  simpa [sldCoherenceRatio, sldBoundaryRatio, zero_pow hn, div_eq_mul_inv] using
    hc.tendsto.mono_left nhdsWithin_le_nhds

private theorem sldBoundaryRatio_eq (γ : ℝ) (hγ' : γ < 1) (n : ℕ) :
    sldBoundaryRatio γ n = (1 + (γ / (1-γ))^n)⁻¹ := by
  have hp : (1-γ)^n ≠ 0 := (pow_pos (sub_pos.mpr hγ') _).ne'
  unfold sldBoundaryRatio
  rw [div_pow]
  rw [show 1 + γ^n / (1-γ)^n = (γ^n+(1-γ)^n) / (1-γ)^n by
    rw [add_div, div_self hp, add_comm], inv_div]

theorem sldBoundaryRatio_strict (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1/2)
    {n : ℕ} (hn : 2 ≤ n) : 1 - γ < sldBoundaryRatio γ n := by
  have hp : 0 < 1 - γ := by linarith
  let r := γ / (1-γ)
  have hr : 0 < r := div_pos hγ hp
  have hr1 : r < 1 := (div_lt_one hp).mpr (by linarith)
  have hpow : r^n < r := by
    simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ hr hr1 (show 1 < n by omega)
  rw [sldBoundaryRatio_eq γ (by linarith), ← one_div]
  apply (lt_div_iff₀ (by positivity : 0 < 1 + r^n)).mpr
  have hprod := mul_lt_mul_of_pos_left hpow hp
  have hrp : (1 - γ) * r = γ := by dsimp [r]; field_simp
  linarith

theorem sldBoundaryRatio_tendsto_one (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1/2) :
    Tendsto (fun n => sldBoundaryRatio γ n) atTop (𝓝 1) := by
  have hp : 0 < 1 - γ := by linarith
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hγ.le hp.le)
    ((div_lt_one hp).mpr (by linarith : γ < 1 - γ))
  simp_rw [sldBoundaryRatio_eq γ (by linarith : γ < 1)]
  simpa using (ht.const_add 1).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)

theorem sldCoherenceRatio_numeric :
    (0.836030 : ℝ) < sldCoherenceRatio 0.3 0.99 2 ∧
    (0.920015 : ℝ) < sldCoherenceRatio 0.3 0.99 3 ∧
    sldBoundaryRatio 0.3 2 = 49/58 ∧ (0.844827 : ℝ) < 49/58 := by
  norm_num [sldCoherenceRatio, sldBoundaryRatio]

/-- The strict two-copy Wigner--Yanase boundary comparison in Theorem 4(3). -/
theorem wy_twoCopy_boundary_strict (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1/2) :
    (1-γ) / (Real.sqrt γ + Real.sqrt (1-γ))^2 < (1-γ)^2 := by
  have hp : 0 < 1-γ := by linarith
  have h₀ := Real.sqrt_pos.mpr hγ
  have h₁ := Real.sq_sqrt hγ.le
  have h₂ := Real.sq_sqrt hp.le
  have h₃ : Real.sqrt γ < Real.sqrt (1-γ) := Real.sqrt_lt_sqrt hγ.le (by linarith)
  have h₄ : γ < Real.sqrt γ * Real.sqrt (1-γ) := by
    nlinarith [mul_lt_mul_of_pos_left h₃ h₀, sq_nonneg (Real.sqrt γ)]
  rw [div_lt_iff₀ (sq_pos_of_pos (add_pos h₀ (Real.sqrt_pos.mpr hp)))]
  have h₅ : 1 < (1-γ) * (Real.sqrt γ + Real.sqrt (1-γ))^2 := by
    nlinarith [mul_pos (show 0 < 1-2*γ by linarith)
      (mul_pos (Real.sqrt_pos.mpr hγ) (Real.sqrt_pos.mpr hp))]
  nlinarith [mul_lt_mul_of_pos_left h₅ hp]

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
