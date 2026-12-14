import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Scalar identities and bounds for the inverse coefficient decomposition. -/

namespace InfoTheory.PaperProofs.SingleDuplicationStickyCapacity

noncomputable def inverseD (b : ℝ) : ℝ := b^2/(1+2*b)
noncomputable def inverseJ (b : ℝ) : ℝ := 2*(1+b)/(1+2*b)

/-- The rationalization that separates the inverse generating function into
its pole and square-root terms. -/
theorem inverse_rationalization (b x s : ℂ) (hs : s^2 = 1+x)
    (hneg : 1+b-b*s ≠ 0) (hpos : 1+b+b*s ≠ 0) :
    1/(1+b-b*s) = 2*(1+b)/(1+2*b-b^2*x) - 1/(1+b+b*s) := by
  have he : 1+2*b-b^2*x = (1+b-b*s)*(1+b+b*s) := by
    calc
      _ = (1+b)^2 - b^2*(1+x) := by ring
      _ = _ := by rw [← hs]; ring
  rw [he]
  field_simp
  ring

theorem inverseD_scale (b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t^2 * inverseD b ≤ inverseD (b*t) ∧ inverseD (b*t) ≤ t * inverseD b := by
  have hp : 0 < 1+2*b := by positivity
  have ht0 : 0 < 1+2*(b*t) := by positivity
  have hbt : b*t ≤ b := by nlinarith [mul_nonneg hb (sub_nonneg.mpr ht')]
  constructor
  · calc
      _ = (b*t)^2/(1+2*b) := by unfold inverseD; ring
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) ht0 (by linarith)
  · unfold inverseD
    rw [mul_div_assoc']
    apply (div_le_div_iff₀ ht0 hp).mpr
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg b) ht) (sub_nonneg.mpr ht')]

theorem inverseJ_bounds (b : ℝ) (hb : 0 ≤ b) : 1 ≤ inverseJ b ∧ inverseJ b ≤ 2 := by
  unfold inverseJ
  have hp : 0 < 1+2*b := by positivity
  exact ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr (by linarith)⟩

/-- The pointwise integrand bounds that give the moment inequalities in
Lemma 2(1). -/
theorem inversePole_integrand_bounds (n : ℕ) (b t : ℝ)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t^(2*n)*(inverseD b)^n ≤ inverseJ (b*t) * (inverseD (b*t))^n ∧
      inverseJ (b*t) * (inverseD (b*t))^n ≤ 2*t^n*(inverseD b)^n := by
  have hd₀ : 0 ≤ inverseD b := by unfold inverseD; positivity
  have hd : 0 ≤ inverseD (b*t) := by unfold inverseD; positivity
  obtain ⟨hl, hu⟩ := inverseD_scale b t hb ht ht'
  obtain ⟨hjl, hju⟩ := inverseJ_bounds (b*t) (mul_nonneg hb ht)
  constructor
  · calc
      _ = (t^2 * inverseD b)^n := by rw [mul_pow, ← pow_mul]
      _ ≤ (inverseD (b*t))^n := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hd₀) hl _
      _ ≤ _ := le_mul_of_one_le_left (pow_nonneg hd _) hjl
  · calc
      _ ≤ 2*(inverseD (b*t))^n := mul_le_mul_of_nonneg_right hju (pow_nonneg hd _)
      _ ≤ 2*(t * inverseD b)^n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hu _) (by norm_num)
      _ = _ := by rw [mul_pow, mul_assoc]

end InfoTheory.PaperProofs.SingleDuplicationStickyCapacity
