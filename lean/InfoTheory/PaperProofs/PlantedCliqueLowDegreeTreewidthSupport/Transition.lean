import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-! Monotone extension of fixed-offset estimates in the bounded degree window. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Filter
open scoped Topology

/-- Geometric two-sided bounds at fixed offsets give both transition equivalences.
The hypotheses isolate the fixed-offset estimates used after the local profile analysis. -/
theorem transition_from_fixed_offsets (R : ℕ → ℤ → ℝ) (center degree : ℕ → ℤ)
    (mono : ∀ n, Monotone (R n)) (nonnegative : ∀ n j, 0 ≤ R n j)
    (ρ L U : ℝ) (hρ : 1 < ρ) (hL : 0 < L) (_hU : 0 < U)
    (above : ∀ m : ℕ, ∀ᶠ n in atTop,
      L * ρ^m ≤ R n (center n + m) ∧ R n (center n + m) ≤ U * ρ^m)
    (below : ∀ m : ℕ, ∀ᶠ n in atTop,
      L * ρ⁻¹^m ≤ R n (center n - m) ∧ R n (center n - m) ≤ U * ρ⁻¹^m) :
    (Tendsto (fun n => R n (degree n)) atTop atTop ↔
      Tendsto (fun n => degree n - center n) atTop atTop) ∧
    (Tendsto (fun n => R n (degree n)) atTop (𝓝 0) ↔
      Tendsto (fun n => degree n - center n) atTop atBot) := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  have hinf : Tendsto (fun m : ℕ => L * ρ^m) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hρ).const_mul_atTop hL
  have hzero : Tendsto (fun m : ℕ => U * ρ⁻¹^m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hρ₀.le)
      ((inv_lt_one₀ hρ₀).2 hρ)).const_mul U
  constructor
  · constructor
    · intro h
      apply tendsto_atTop.2
      intro b
      let m := b.toNat
      have hm : b ≤ (m:ℤ) := by dsimp [m]; omega
      filter_upwards [h.eventually (eventually_gt_atTop (U*ρ^m)), above m] with n hbig hslab
      by_contra! hn
      have hnd : degree n ≤ center n + (m:ℤ) := by omega
      exact not_lt_of_ge ((mono n hnd).trans hslab.2) hbig
    · intro h
      apply tendsto_atTop.2
      intro b
      obtain ⟨m,hm⟩ := (hinf.eventually (eventually_ge_atTop b)).exists
      filter_upwards [h.eventually (eventually_ge_atTop (m:ℤ)), above m] with n hn hslab
      exact hm.trans (hslab.1.trans (mono n (by omega)))
  · constructor
    · intro h
      apply tendsto_atBot.2
      intro b
      let m := (-b).toNat
      have hm : -(m:ℤ) ≤ b := by dsimp [m]; omega
      have hp : 0 < L * ρ⁻¹^m := by positivity
      have hsm : ∀ᶠ n in atTop, R n (degree n) < L * ρ⁻¹^m := (tendsto_order.1 h).2 _ hp
      filter_upwards [hsm,below m] with n hn hslab
      by_contra! hdiff
      have hnd : center n - (m:ℤ) ≤ degree n := by omega
      exact not_lt_of_ge (hslab.1.trans (mono n hnd)) hn
    · intro h
      apply tendsto_order.2
      constructor
      · intro b hb
        exact Eventually.of_forall fun n => hb.trans_le (nonnegative n (degree n))
      · intro b hb
        obtain ⟨m,hm⟩ := ((tendsto_order.1 hzero).2 b hb).exists
        filter_upwards [h.eventually (eventually_le_atBot (-(m:ℤ))), below m] with n hn hslab
        have hnd : degree n ≤ center n - (m:ℤ) := by omega
        exact ((mono n hnd).trans hslab.2).trans_lt hm

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
