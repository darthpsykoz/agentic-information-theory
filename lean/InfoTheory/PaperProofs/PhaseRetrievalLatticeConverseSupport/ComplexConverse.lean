import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul

/-! The complex square-design converse's deterministic phase estimates. -/

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

open Finset Matrix
open scoped BigOperators

/-- The decoder's phase, with the prescribed unit tie at zero. -/
noncomputable def decoderPhase (z : ℂ) : ℂ := if z = 0 then 1 else ‖z‖⁻¹ • z

/-- The lattice phase, including the prescribed zero phase for a zero entry. -/
noncomputable def latticePhase (z : ℂ) : ℂ := ‖z‖⁻¹ • z

/-- Equation `phase-chord`, including the zero-output tie. -/
theorem phase_chord_le (u v : ℂ) (hv : v ≠ 0) :
    ‖decoderPhase u - latticePhase v‖ ≤ 2 * ‖u-v‖ / ‖v‖ := by
  have hv' := norm_pos_iff.mpr hv
  by_cases hu : u = 0
  · subst u
    have hn : ‖latticePhase v‖ = 1 := by
      rw [latticePhase, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hv'.le)]
      exact inv_mul_cancel₀ hv'.ne'
    simp only [decoderPhase, zero_sub, norm_neg]
    calc
      ‖1 - latticePhase v‖ ≤ ‖(1 : ℂ)‖ + ‖latticePhase v‖ := norm_sub_le _ _
      _ = 2 * ‖v‖ / ‖v‖ := by rw [norm_one, hn]; field_simp; norm_num
  · have hu' := norm_pos_iff.mpr hu
    rw [decoderPhase, ite_eq_right hu, latticePhase]
    have he : (‖u‖⁻¹ • u - ‖v‖⁻¹ • v : ℂ) = ‖v‖⁻¹ • (u-v) + (‖u‖⁻¹ - ‖v‖⁻¹) • u := by
      rw [smul_sub, sub_smul]
      abel
    rw [he]
    have hn : |‖u‖⁻¹ - ‖v‖⁻¹| * ‖u‖ = |‖v‖ - ‖u‖| / ‖v‖ := by
      have eq : ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) := by
        field_simp [hu'.ne', hv'.ne']
      rw [eq, abs_div, abs_of_nonneg (mul_nonneg hu'.le hv'.le)]
      field_simp [hu'.ne', hv'.ne']
    calc
      _ ≤ ‖‖v‖⁻¹ • (u-v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • u‖ := norm_add_le _ _
      _ = ‖u-v‖ / ‖v‖ + |‖v‖ - ‖u‖| / ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hv'.le), hn, div_eq_inv_mul ‖u-v‖]
      _ ≤ _ := by
        have h := abs_norm_sub_norm_le v u
        rw [norm_sub_rev] at h
        rw [two_mul, add_div]
        exact add_le_add_right (div_le_div_of_nonneg_right h hv'.le) _

noncomputable def complexEnergy {n : ℕ} (x : Fin n → ℂ) : ℝ := ∑ i, ‖x i‖^2

/-- On the good coordinates, the exact aggregate squared chord estimate from Theorem 3. -/
theorem complex_phase_chord_energy {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℂ)
    (x xhat : Fin d → ℂ) (ω : ℂ) (hω : ‖ω‖ = 1) {τ C₀ c : ℝ} (hτ : 0 < τ)
    (hOp : ∀ v : Fin d → ℂ, complexEnergy (A *ᵥ v) ≤ C₀^2 * (d : ℝ) * complexEnergy v)
    (herr : complexEnergy (xhat - ω • x) ≤ c*d) :
    (∑ j ∈ (univ : Finset (Fin d)).filter (fun j => τ * Real.sqrt d ≤ ‖(A *ᵥ x) j‖),
      ‖decoderPhase ((A *ᵥ xhat) j) - latticePhase (ω * (A *ᵥ x) j)‖^2) ≤
      4 * C₀^2 * c / τ^2 * d := by
  let good := (univ : Finset (Fin d)).filter (fun j => τ * Real.sqrt d ≤ ‖(A *ᵥ x) j‖)
  let u := A *ᵥ xhat
  let v := ω • (A *ᵥ x)
  let t := τ * Real.sqrt d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ht : 0 < t := mul_pos hτ (Real.sqrt_pos_of_pos hd')
  have he : complexEnergy (u-v) ≤ C₀^2 * (d : ℝ) * (c*d) := by
    dsimp [u,v]
    rw [← mulVec_smul, ← mulVec_sub]
    exact (hOp _).trans (mul_le_mul_of_nonneg_left herr (by positivity))
  have hcoord (j : Fin d) (hj : j ∈ good) :
      ‖decoderPhase (u j) - latticePhase (v j)‖^2 ≤ (4/t^2) * ‖u j - v j‖^2 := by
    have hv : t ≤ ‖v j‖ := by
      dsimp [v]; rw [norm_mul, hω, one_mul]; exact (mem_filter.mp hj).2
    have hv' : 0 < ‖v j‖ := ht.trans_le hv
    have hB := (phase_chord_le (u j) (v j) (norm_pos_iff.mp hv')).trans
      (div_le_div_of_nonneg_left (by positivity) ht hv)
    have hS := pow_le_pow_left₀ (norm_nonneg _) hB 2
    convert hS using 1
    rw [div_pow, mul_pow]
    ring
  change (∑ j ∈ good, ‖decoderPhase (u j) - latticePhase (v j)‖^2) ≤ _
  calc
    _ ≤ ∑ j ∈ good, (4/t^2) * ‖u j-v j‖^2 := sum_le_sum hcoord
    _ ≤ (4/t^2) * complexEnergy (u-v) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun j _ _ => sq_nonneg ‖(u-v) j‖)) (by positivity)
    _ ≤ (4/t^2) * (C₀^2 * (d : ℝ) * (c*d)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      have ht2 : t^2 = τ^2 * d := by dsimp [t]; rw [mul_pow, Real.sq_sqrt hd'.le]
      rw [ht2]
      field_simp [hτ.ne', hd'.ne']

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
