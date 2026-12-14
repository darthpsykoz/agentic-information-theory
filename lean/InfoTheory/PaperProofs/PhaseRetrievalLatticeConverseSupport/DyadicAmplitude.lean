import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The clamped dyadic magnitude approximation from Lemma 5(a). -/

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Steps 2 and 4 use this value with the integer floor of the scaled square root. -/
noncomputable def dyadicAmplitude (B d : ℕ) (y : ℝ) : ℝ :=
  ((2 : ℝ)^B)⁻¹ * ⌊Real.sqrt ((2 : ℝ)^(2*B) * max y 0 / d)⌋

theorem dyadicAmplitude_rounding (B d : ℕ) (y : ℝ) :
    0 ≤ Real.sqrt (max y 0 / d) - dyadicAmplitude B d y ∧
    Real.sqrt (max y 0 / d) - dyadicAmplitude B d y < ((2 : ℝ)^B)⁻¹ := by
  let S : ℝ := (2 : ℝ)^B
  let a := Real.sqrt (max y 0 / d)
  have hS : 0 < S := by dsimp [S]; positivity
  have he : Real.sqrt ((2 : ℝ)^(2*B) * max y 0 / d) = S * a := by
    rw [Nat.mul_comm 2 B, pow_mul, mul_div_assoc, Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hS.le]
  have he' : dyadicAmplitude B d y = S⁻¹ * ⌊S*a⌋ := by rw [dyadicAmplitude, he]
  change 0 ≤ a - dyadicAmplitude B d y ∧ _
  rw [he']
  have h₁ := mul_le_mul_of_nonneg_left (Int.floor_le (S * a)) (inv_nonneg.mpr hS.le)
  have h₂ := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (S * a)) (inv_pos.mpr hS)
  rw [← mul_assoc, inv_mul_cancel₀ hS.ne', one_mul] at h₁ h₂
  dsimp [S] at *
  constructor <;> linarith

private theorem clamp_error {y yhat δ : ℝ} (hy : 0 ≤ y) (h : |yhat-y| ≤ δ) :
    |max yhat 0-y| ≤ δ := by
  rcases le_total 0 yhat with h₁ | h₁
  · rwa [max_eq_left h₁]
  · rw [max_eq_right h₁, zero_sub, abs_neg, abs_of_nonneg hy]
    exact (by linarith [abs_le.mp h] : y ≤ δ)

/-- The exact coordinatewise magnitude error in the real finite-precision analysis. -/
theorem dyadicAmplitude_error {m d B : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    {y yhat : ℝ} (hy : 0 ≤ y) (hD : ((m : ℝ)^2)⁻¹ ≤ Real.sqrt (y/d))
    (hobs : |yhat-y| ≤ ((2 : ℝ)^B)⁻¹) :
    |dyadicAmplitude B d yhat - Real.sqrt (y/d)| ≤ 2 * (m : ℝ)^2 * ((2 : ℝ)^B)⁻¹ := by
  let δ : ℝ := ((2 : ℝ)^B)⁻¹
  let a := Real.sqrt (max yhat 0 / d)
  let b := Real.sqrt (y/d)
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : 0 < b := (inv_pos.mpr (sq_pos_of_pos hm₀)).trans_le hD
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hden : 0 < a+b := add_pos_of_nonneg_of_pos ha hb
  have hsq : (a-b)*(a+b) = (max yhat 0-y)/(d : ℝ) := by
    rw [show (a-b)*(a+b) = a^2-b^2 by ring]
    dsimp [a,b]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), sub_div]
  have hdelta : 0 ≤ δ := by dsimp [δ]; positivity
  have hab : |a-b| ≤ (m : ℝ)^2 * δ := by
    apply (mul_le_mul_iff_of_pos_right hden).mp
    calc
      _ = |(a-b)*(a+b)| := by rw [abs_mul, abs_of_pos hden]
      _ = |max yhat 0-y| / (d : ℝ) := by rw [hsq, abs_div, abs_of_pos hd₀]
      _ ≤ δ := (div_le_div_of_nonneg_right (clamp_error hy hobs) hd₀.le).trans
        (div_le_self hdelta hd₁)
      _ ≤ _ := by
        have hScale : 1 ≤ (m : ℝ)^2 * (a+b) := by
          have hB : ((m : ℝ)^2)⁻¹ ≤ a+b := hD.trans (by linarith)
          have hmpos : 0 < (m : ℝ)^2 := sq_pos_of_pos hm₀
          have hscaled := mul_le_mul_of_nonneg_left hB hmpos.le
          rwa [mul_inv_cancel₀ hmpos.ne'] at hscaled
        have hscaled := mul_le_mul_of_nonneg_right hScale hdelta
        nlinarith only [hscaled]
  have hround : |dyadicAmplitude B d yhat - a| ≤ δ := by
    obtain ⟨h₁,h₂⟩ := dyadicAmplitude_rounding B d yhat
    change 0 ≤ a - dyadicAmplitude B d yhat at h₁
    change a - dyadicAmplitude B d yhat < δ at h₂
    rw [abs_sub_comm, abs_of_nonneg h₁]
    exact h₂.le
  calc
    _ ≤ |dyadicAmplitude B d yhat-a| + |a-b| := abs_sub_le _ _ _
    _ ≤ δ + (m : ℝ)^2 * δ := add_le_add hround hab
    _ ≤ _ := by
      have hscale := mul_le_mul_of_nonneg_right (one_le_pow₀ hm₁ : 1 ≤ (m : ℝ)^2) hdelta
      nlinarith only [hscale]

/-- The operator-norm bound for the actual magnitude diagonal in Lemma 5(a). -/
theorem dyadic_magnitude_operator_error {m d B : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (y yhat : Fin m → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hD : ∀ i, ((m : ℝ)^2)⁻¹ ≤ Real.sqrt (y i/d))
    (hobs : ∀ i, |yhat i-y i| ≤ ((2 : ℝ)^B)⁻¹) :
    ‖diagonal (fun i => dyadicAmplitude B d (yhat i)) - diagonal (fun i => Real.sqrt (y i/d))‖ ≤
      2 * (m : ℝ)^2 * ((2 : ℝ)^B)⁻¹ := by
  rw [diagonal_sub (fun i => dyadicAmplitude B d (yhat i))
    (fun i => Real.sqrt (y i/d)), l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  exact dyadicAmplitude_error hm hd (hy i) (hD i) (hobs i)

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
