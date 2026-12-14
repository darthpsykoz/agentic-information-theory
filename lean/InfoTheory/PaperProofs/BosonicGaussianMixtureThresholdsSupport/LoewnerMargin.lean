import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! The scalar margin and finite-dimensional inverse comparison in the
unified displacement-exponent converse. -/

namespace InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds

open Matrix

/-- The paired scalar bound in Theorem 1(a). The margin is exactly
epsilon times the minimum lower bound plus four times the channel slack. -/
theorem paired_scalar_margin {s ε r γ l₁ l₂ R₁ R₂ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hε : 0 ≤ ε) (hr : 0 ≤ r) (hγ : 0 ≤ γ)
    (h₁ : (1 + ε) * (1 / s - 1) ≤ l₁)
    (h₂ : (1 + ε) * (1 / (1 - s) - 1) ≤ l₂)
    (hr₁ : r ≤ R₁) (hr₂ : r ≤ R₂) :
    (1 + l₁) * (r / 2 - γ) - l₁ * R₁ + ((1 + l₂) * (r / 2 - γ) - l₂ * R₂) ≤
      -(ε * r + 4 * γ) := by
  have hp : 0 < 1 - s := sub_pos.mpr hs₁
  have hone₁ : 1 ≤ 1 / s := (le_div_iff₀ hs).mpr (by linarith)
  have hone₂ : 1 ≤ 1 / (1 - s) := (le_div_iff₀ hp).mpr (by linarith)
  have hsum : 4 ≤ 1 / s + 1 / (1 - s) := by
    have he :
        1 / s + 1 / (1 - s) - 4 = (2 * s - 1) ^ 2 / (s * (1 - s)) := by
      field_simp
      ring
    linarith [show 0 ≤ (2 * s - 1) ^ 2 / (s * (1 - s)) by positivity]
  have hl₁ : 0 ≤ l₁ := (mul_nonneg (by linarith) (sub_nonneg.mpr hone₁)).trans h₁
  have hl₂ : 0 ≤ l₂ := (mul_nonneg (by linarith) (sub_nonneg.mpr hone₂)).trans h₂
  have hlsum : 2 * (1 + ε) ≤ l₁ + l₂ := by
    have hh := mul_le_mul_of_nonneg_left (show 2 ≤ 1 / s - 1 + (1 / (1 - s) - 1) by linarith)
      (show 0 ≤ 1 + ε by linarith)
    rw [mul_add] at hh
    linarith
  have hlin : 0 ≤ l₁ + l₂ - 2 := by linarith
  have hlin' : 0 ≤ l₁ + l₂ - 2 * (1 + ε) := sub_nonneg.mpr hlsum
  nlinarith only [mul_le_mul_of_nonneg_left hr₁ hl₁, mul_le_mul_of_nonneg_left hr₂ hl₂,
    mul_nonneg hlin hγ, mul_nonneg hlin' hr]

private theorem rotated_diagonal_upper {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (d : n → ℝ) (c : ℝ) (hK : K * Kᵀ = 1) (hd : ∀ i, d i ≤ c) :
    (c • (1 : Matrix n n ℝ) - K * diagonal d * Kᵀ).PosSemidef := by
  have hD : (diagonal fun i => c - d i).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_diagonal_of_self_adjoint _ ?_) ?_
    · funext i
      simp
    · intro x
      simp only [star_trivial, Matrix.mulVec_diagonal, dotProduct]
      exact Finset.sum_nonneg fun i _ => by
        nlinarith only [mul_nonneg (sub_nonneg.mpr (hd i)) (mul_self_nonneg (x i))]
  have he : diagonal (fun i => c - d i) = c • (1 : Matrix n n ℝ) - diagonal d := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
  have hh := hD.mul_mul_conjTranspose_same K
  simpa only [he, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hK] using hh

/-- Scalar diagonal bounds for two components add after their separate
orthogonal conjugations, without requiring a common eigenbasis. -/
theorem rotated_diagonal_sum_upper {n : Type*} [Fintype n] [DecidableEq n]
    (K₁ K₂ : Matrix n n ℝ) (d₁ d₂ : n → ℝ) (c₁ c₂ : ℝ)
    (hK₁ : K₁ * K₁ᵀ = 1) (hK₂ : K₂ * K₂ᵀ = 1)
    (hd₁ : ∀ i, d₁ i ≤ c₁) (hd₂ : ∀ i, d₂ i ≤ c₂) :
    ((c₁ + c₂) • (1 : Matrix n n ℝ) - (K₁ * diagonal d₁ * K₁ᵀ + K₂ * diagonal d₂ * K₂ᵀ)).PosSemidef := by
  have h := (rotated_diagonal_upper K₁ d₁ c₁ hK₁ hd₁).add
    (rotated_diagonal_upper K₂ d₂ c₂ hK₂ hd₂)
  convert h using 1
  rw [add_smul]
  abel

private theorem recovery_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : M.PosDef) (x : n → ℝ) :
    M *ᵥ (M⁻¹ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit),
    Matrix.one_mulVec]

private theorem inverse_variational_bound {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : M.PosDef) (x y : n → ℝ) :
    2 * (y ⬝ᵥ x) - y ⬝ᵥ (M *ᵥ y) ≤ x ⬝ᵥ (M⁻¹ *ᵥ x) := by
  let z := M⁻¹ *ᵥ x
  have hz : M *ᵥ z = x := recovery_mulVec M hM x
  have hsym : M.IsSymm := by
    show Mᵀ = M
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have he : z ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ x := by
    rw [hsym.dotProduct_mulVec_comm, hz]
  have hpos : 0 ≤ (z - y) ⬝ᵥ (M *ᵥ (z - y)) := by
    simpa using hM.posSemidef.dotProduct_mulVec_nonneg (z - y)
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, he, hz] at hpos
  rw [dotProduct_comm z x] at hpos
  change _ ≤ x ⬝ᵥ z
  linarith

/-- A strict Loewner margin together with the exact displacement
intertwining implies strict dominance of Eve's displacement exponent.
The signed channel multiplier c may be negative, as in attenuation. -/
theorem displacement_exponent_dominance {B E : Type*}
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (C_B : Matrix B B ℝ) (C_E : Matrix E E ℝ) (L : Matrix B E ℝ)
    (hB : C_B.PosDef) (hE : C_E.PosDef)
    (dB : B → ℝ) (dE : E → ℝ) (hdB : dB ≠ 0) {c Γ : ℝ}
    (hc : c ≠ 0) (hΓ : 0 < Γ) (hL : L *ᵥ dE = c • dB)
    (hgap : (c ^ 2 • C_B - L * C_E * Lᵀ - Γ • (1 : Matrix B B ℝ)).PosSemidef) :
    (dB ⬝ᵥ (C_B⁻¹ *ᵥ dB)) / 2 < (dE ⬝ᵥ (C_E⁻¹ *ᵥ dE)) / 2 := by
  let u := C_B⁻¹ *ᵥ dB
  let v := c⁻¹ • u
  let y := Lᵀ *ᵥ v
  have hu : C_B *ᵥ u = dB := recovery_mulVec C_B hB dB
  have huv : v ≠ 0 := by
    intro hv
    have hu0 : u = 0 := by
      change c⁻¹ • u = 0 at hv
      exact (smul_eq_zero.mp hv).resolve_left (inv_ne_zero hc)
    exact hdB (by simpa [hu0] using hu.symm)
  have hself : 0 < v ⬝ᵥ v := by
    have hnonneg : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
    exact lt_of_le_of_ne hnonneg (Ne.symm (fun h => huv (dotProduct_self_eq_zero.mp h)))
  have hdot : y ⬝ᵥ dE = dB ⬝ᵥ u := by
    dsimp [y]
    rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec, hL]
    change (c⁻¹ • u) ⬝ᵥ (c • dB) = dB ⬝ᵥ u
    rw [smul_dotProduct, dotProduct_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, dotProduct_comm]
  have htest : c ^ 2 * (v ⬝ᵥ (C_B *ᵥ v)) = dB ⬝ᵥ u := by
    change c ^ 2 * ((c⁻¹ • u) ⬝ᵥ (C_B *ᵥ (c⁻¹ • u))) = _
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hu, dotProduct_comm u dB]
    change c ^ 2 * (c⁻¹ * (c⁻¹ * (dB ⬝ᵥ u))) = _
    field_simp
  have htransform : v ⬝ᵥ ((L * C_E * Lᵀ) *ᵥ v) = y ⬝ᵥ (C_E *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [← Matrix.dotProduct_transpose_mulVec L (C_E *ᵥ (Lᵀ *ᵥ v)) v]
    exact dotProduct_comm _ _
  have h := hgap.dotProduct_mulVec_nonneg v
  have hv : 0 ≤ c ^ 2 * (v ⬝ᵥ (C_B *ᵥ v)) - y ⬝ᵥ (C_E *ᵥ y) - Γ * (v ⬝ᵥ v) := by
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, htransform] using h
  have hbnd := inverse_variational_bound C_E hE dE y
  rw [hdot] at hbnd
  rw [htest] at hv
  change (dB ⬝ᵥ u) / 2 < _
  linarith [mul_pos hΓ hself]

end InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds
