import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local Laplace criterion in Lemma 2. -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- The order-two Laplace transform with masses `1 - b`, `b - c` and `c`. -/
noncomputable def orderTwoLaplace (b c θ : ℝ) : ℝ :=
  (1 - b) + (b - c) * Real.exp (-θ) +
    (48 * c) * Real.exp (-2 * θ) / (49 - Real.exp (-θ))

theorem orderTwoLaplace_formula (b c θ : ℝ) :
    orderTwoLaplace b c θ =
      (1 - b) + (b - c) * Real.exp (-θ) +
        c * Real.exp (-2 * θ) * (48 / (49 - Real.exp (-θ))) := by
  unfold orderTwoLaplace
  ring

/-- The zero-gain objective in the Laplace criterion of Lemma 2. -/
noncomputable def laplacePhase (a₀ b c θ : ℝ) : ℝ :=
  a₀ * θ + Real.log (orderTwoLaplace b c θ)

private theorem orderTwoLaplace_zero (b c : ℝ) : orderTwoLaplace b c 0 = 1 := by
  norm_num [orderTwoLaplace]

/-- The normalization and exact right derivative at zero of Lemma 2. The
calculation also gives the two-sided derivative of the scalar formula. -/
theorem laplacePhase_at_zero (a₀ b c : ℝ) :
    laplacePhase a₀ b c 0 = 0 ∧
      HasDerivAt (laplacePhase a₀ b c) (a₀ - (b + (49 / 48) * c)) 0 := by
  refine ⟨by simp [laplacePhase, orderTwoLaplace_zero], ?_⟩
  have h₁ : HasDerivAt (fun θ : ℝ => Real.exp (-θ)) (-1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp)
  have h₂ : HasDerivAt (fun θ : ℝ => Real.exp (-2 * θ)) (-2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-2)).exp)
  have hh := (h₂.const_mul (48 * c)).div ((hasDerivAt_const (0 : ℝ) (49 : ℝ)).sub h₁)
    (by norm_num)
  have hh' := ((hasDerivAt_const (0 : ℝ) (1 - b)).add (h₁.const_mul (b - c))).add hh
  have hLap : HasDerivAt (orderTwoLaplace b c) (-(b + (49 / 48) * c)) 0 := by
    convert hh' using 1
    · rfl
    · norm_num
      ring
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul a₀).add
    (hLap.log (by simp [orderTwoLaplace_zero]))
  convert h using 1
  · rfl
  · simp [orderTwoLaplace_zero, sub_eq_add_neg]

/-- The positive-gain feasibility implication in Lemma 2, before its coding
argument. The exact analytic criterion uses any positive `L` and `q > 1`. -/
theorem laplaceCriterion_of_drift {q L a₀ b c : ℝ} (hq : 1 < q) (hL : 0 < L)
    (ha₀ : a₀ ∈ Ioo (1/3) 2) (hE : a₀ < b + (49/48) * c) :
    ∃ Δ θ : ℝ, 0 < Δ ∧ 0 < θ ∧ a₀ + Δ * (Real.log q / L) ∈ Ioo (1/3) 2 ∧
      Δ * Real.log q * (1 + θ / L) + laplacePhase a₀ b c θ < 0 := by
  have hd := laplacePhase_at_zero a₀ b c
  have hn : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ⁻¹ * laplacePhase a₀ b c θ < 0 := by
    simpa only [smul_eq_mul, zero_add, hd.1, sub_zero] using
      hd.2.tendsto_slope_zero_right.eventually (Iio_mem_nhds (sub_neg.mpr hE))
  have ht : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ := self_mem_nhdsWithin
  obtain ⟨θ, hθ, hθneg⟩ := (ht.and hn).exists
  have hφ : laplacePhase a₀ b c θ < 0 := by
    by_contra! he
    exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hθ.le) he)) hθneg
  let η := min ((2 - a₀) / 2) (-laplacePhase a₀ b c θ / (2 * (L + θ)))
  have hη : 0 < η := lt_min (half_pos (sub_pos.mpr ha₀.2))
    (div_pos (neg_pos.mpr hφ) (by positivity))
  let Δ := η * L / Real.log q
  have hlog := Real.log_pos hq
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hΔL : Δ * Real.log q = η * L := by dsimp [Δ]; field_simp
  have hΔa : Δ * (Real.log q / L) = η := by dsimp [Δ]; field_simp
  have hη₁ : η ≤ (2 - a₀) / 2 := min_le_left ..
  have hη₂ : η * (2 * (L + θ)) ≤ -laplacePhase a₀ b c θ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨Δ, θ, hΔ, hθ, ?_, ?_⟩
  · rw [hΔa]
    exact ⟨by linarith [ha₀.1], by linarith [ha₀.2]⟩
  · rw [hΔL, show η * L * (1 + θ / L) = η * (L + θ) by field_simp]
    nlinarith only [hη₂, hφ]

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
