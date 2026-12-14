import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Optimization of the scalar saddlepoint objective in Proposition 4. -/

open Set Filter
open scoped Topology

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- The scalar saddlepoint objective after the zeta asymptotic substitution. -/
noncomputable def poleObjective (a σ ρ z : ℝ) : ℝ :=
  -(a - σ) * Real.log z - ρ * Real.log (1 - z)

private theorem poleObjective_hasDerivAt (a σ ρ : ℝ) {z : ℝ} (hz : z ≠ 0) (hz₁ : 1 - z ≠ 0) :
    HasDerivAt (poleObjective a σ ρ) (-(a - σ) / z + ρ / (1 - z)) z := by
  have h := ((Real.hasDerivAt_log hz).const_mul (-(a - σ))).sub
    (((Real.hasDerivAt_log hz₁).comp z ((hasDerivAt_const z (1 : ℝ)).sub
      (hasDerivAt_id z))).const_mul ρ)
  convert h using 1
  · rfl
  · simp [div_eq_mul_inv]

/-- Under the strict pole condition, the printed objective is strictly
decreasing and its infimum on the open interval is its left limit at the pole. -/
theorem poleObjective_infimum {Q a σ ρ : ℝ} (hQ : 1 < Q) (hρ : 0 ≤ ρ)
    (hcond : σ + ρ / (Q - 1) < a) :
    let B := (a - σ) * Real.log Q - ρ * Real.log (1 - 1 / Q)
    StrictAntiOn (poleObjective a σ ρ) (Ioo 0 (1 / Q)) ∧
      Tendsto (poleObjective a σ ρ) (𝓝[<] (1 / Q)) (𝓝 B) ∧
      IsGLB (poleObjective a σ ρ '' Ioo 0 (1 / Q)) B := by
  dsimp only
  have hQ₀ : 0 < Q := zero_lt_one.trans hQ
  have hU₀ : 0 < 1 / Q := by positivity
  have hU₁ : 1 / Q < 1 := (div_lt_one hQ₀).2 hQ
  have hρD : ρ / (Q - 1) < a - σ := by linarith
  have hρE : ρ < (a - σ) * (Q - 1) := (div_lt_iff₀ (sub_pos.mpr hQ)).mp hρD
  have hD : 0 < a - σ := (div_nonneg hρ (sub_nonneg.mpr hQ.le)).trans_lt hρD
  have hcont {z : ℝ} (hz : z ∈ Ioc 0 (1 / Q)) : ContinuousAt (poleObjective a σ ρ) z :=
    (poleObjective_hasDerivAt a σ ρ hz.1.ne'
      (sub_pos.mpr (hz.2.trans_lt hU₁)).ne').continuousAt
  have hdecr : StrictAntiOn (poleObjective a σ ρ) (Ioc 0 (1 / Q)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      (fun z hz => (hcont hz).continuousWithinAt) ?_
    intro z hz
    rw [interior_Ioc] at hz
    have hz₁ : 0 < 1 - z := sub_pos.mpr (hz.2.trans hU₁)
    have hcomb : 0 ≤ ρ + (a - σ) := add_nonneg hρ hD.le
    have hmax : (ρ + (a - σ)) / Q < a - σ := (div_lt_iff₀ hQ₀).mpr (by linarith)
    have hzprod : z * (ρ + (a - σ)) < a - σ := calc
      _ ≤ (1 / Q) * (ρ + (a - σ)) := mul_le_mul_of_nonneg_right hz.2.le hcomb
      _ = (ρ + (a - σ)) / Q := by ring
      _ < _ := hmax
    rw [(poleObjective_hasDerivAt a σ ρ hz.1.ne' hz₁.ne').deriv]
    have hscalar : ρ * z < (a - σ) * (1 - z) := by nlinarith only [hzprod]
    rw [neg_div, add_comm, ← sub_eq_add_neg]
    exact sub_neg.mpr ((div_lt_div_iff₀ hz₁ hz.1).mpr hscalar)
  have hboundary : poleObjective a σ ρ (1 / Q) =
      (a - σ) * Real.log Q - ρ * Real.log (1 - 1 / Q) := by
    unfold poleObjective
    rw [Real.log_div one_ne_zero hQ₀.ne', Real.log_one]
    ring
  have hlim : Tendsto (poleObjective a σ ρ) (𝓝[<] (1 / Q))
      (𝓝 ((a - σ) * Real.log Q - ρ * Real.log (1 - 1 / Q))) := by
    rw [← hboundary]
    exact (hcont ⟨hU₀, le_rfl⟩).continuousWithinAt
  refine ⟨hdecr.mono (fun _ hz => ⟨hz.1, hz.2.le⟩), hlim, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [← hboundary]
    exact (hdecr ⟨hz.1, hz.2.le⟩ ⟨hU₀, le_rfl⟩ hz.2).le
  · intro b hb
    apply ge_of_tendsto hlim
    have hp : ∀ᶠ z in 𝓝[<] (1 / Q), 0 < z :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hU₀)
    have hl : ∀ᶠ z in 𝓝[<] (1 / Q), z < (1 / Q : ℝ) := self_mem_nhdsWithin
    filter_upwards [hp, hl] with z hzp hzl
    exact hb ⟨z, ⟨hzp, hzl⟩, rfl⟩

/-- Once the zeta, class-number and shell terms are in their scalar forms,
all dependence on the prefix profile cancels at the boundary. -/
theorem poleProfile_cancellation {Q : ℝ} (hQ : 1 < Q) (a σ ρ γ r : ℝ) :
    poleObjective a σ ρ (1 / Q) + (-γ * Real.log Q + Real.log (1 - 1 / Q)) +
      ((σ - r) * Real.log Q - (1 - ρ) * Real.log (1 - 1 / Q)) =
      (a - r - γ) * Real.log Q := by
  unfold poleObjective
  rw [Real.log_div one_ne_zero (zero_lt_one.trans hQ).ne', Real.log_one]
  ring

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
