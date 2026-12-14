import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.Shadow
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.PoissonCells

/-! One step and finite composition of the conditional scan drift. -/

open Real

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

/-- The normalized coefficients for a cell with reveal probabilities
q₀ and q₁ and expected potential changes g₀ and g₁. -/
def scanA (c q₀ q₁ g₀ : ℝ) : ℝ := (g₀ + c*q₁) / (1-q₀)

def scanB (c q₀ g₁ : ℝ) : ℝ := c - g₁ / (1-q₀)

def scanC (c β q₀ q₁ : ℝ) : ℝ := c * (1-q₀*exp (-β*(q₁/q₀))) / (1-q₀)

private theorem scanC_nonneg {c β q₀ q₁ : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (hq₀ : q₀ ∈ Set.Ico (0 : ℝ) 1) (hq₁ : 0 ≤ q₁) : 0 ≤ scanC c β q₀ q₁ := by
  have he : exp (-β * (q₁ / q₀)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (div_nonneg hq₁ hq₀.1))
  have hq := mul_le_mul_of_nonneg_left he hq₀.1
  unfold scanC
  exact div_nonneg (mul_nonneg hc (by linarith [hq₀.2])) (sub_nonneg.mpr hq₀.2.le)

/-- Exact normalization of the one-step increase. This includes q₀=0,
where the perspective of the new state is linear. -/
theorem scanStep_normalization {c β q₀ q₁ g₀ g₁ p₀ p₁ : ℝ}
    (hq₀ : q₀ ∈ Set.Ico (0 : ℝ) 1) (hp₀ : 0 < p₀) :
    let z := p₁ / p₀
    p₀*g₀ + p₁*g₁ + perspective c β (q₀*p₀) (q₁*p₀+q₀*p₁) - perspective c β p₀ p₁ =
      p₀*(1-q₀) * (scanA c q₀ q₁ g₀ - scanB c q₀ g₁*z - scanC c β q₀ q₁*exp (-β*z)) := by
  intro z
  have h1q : 0 < 1-q₀ := sub_pos.mpr hq₀.2
  have hC : scanC c β q₀ q₁ * (1-q₀) = c * (1-q₀*exp (-β*(q₁/q₀))) := by
    unfold scanC
    exact div_mul_cancel₀ _ h1q.ne'
  have hA : scanA c q₀ q₁ g₀ * (1-q₀) = g₀+c*q₁ := by
    unfold scanA
    exact div_mul_cancel₀ _ h1q.ne'
  have hB : scanB c q₀ g₁ * (1-q₀) = c * (1-q₀) - g₁ := by
    unfold scanB
    rw [sub_mul, div_mul_cancel₀ _ h1q.ne']
  have hpz : p₀*z = p₁ := by dsimp [z]; rw [mul_div_cancel₀ _ hp₀.ne']
  have hrhs :
      p₀*(1-q₀) * (scanA c q₀ q₁ g₀ - scanB c q₀ g₁*z - scanC c β q₀ q₁*exp (-β*z)) =
        p₀*(g₀+c*q₁) - p₁*(c*(1-q₀)-g₁) -
          p₀*(c*(1-q₀*exp (-β*(q₁/q₀))))*exp (-β*z) := by
    rw [show p₀*(1-q₀) * (scanA c q₀ q₁ g₀ - scanB c q₀ g₁*z -
        scanC c β q₀ q₁*exp (-β*z)) = p₀*(scanA c q₀ q₁ g₀ * (1-q₀)) -
        (p₀*z)*(scanB c q₀ g₁*(1-q₀)) -
        p₀*(scanC c β q₀ q₁*(1-q₀))*exp (-β*z) by ring, hA, hB, hC, hpz]
  rw [hrhs]
  by_cases hzq : q₀ = 0
  · rw [hzq]
    simp [perspective_zero, perspective, z]
    ring
  · have he : (q₁*p₀+q₀*p₁) / (q₀*p₀) = q₁/q₀ + z := by
      dsimp [z]
      field_simp
    unfold perspective
    rw [he, show -β * (q₁/q₀+z) = -β*(q₁/q₀)+ -β*z by ring, exp_add]
    change _ = p₀ * (g₀ + c * q₁) - p₁ * (c * (1 - q₀) - g₁) -
      p₀ * (c * (1 - q₀ * exp (-β * (q₁ / q₀)))) * exp (-β * (p₁ / p₀))
    ring

/-- Lemma 6's numerical implication for normalized coefficients.
Zero count-zero mass and a full-piece transmission are included. -/
theorem scanStep_perspective_le {c β q₀ q₁ g₀ g₁ p₀ p₁ : ℝ}
    (hc : 0 ≤ c) (hβ : 0 ≤ β) (hq₀ : q₀ ∈ Set.Ico (0 : ℝ) 1)
    (hq₁ : 0 ≤ q₁) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hB : 0 ≤ scanB c q₀ g₁)
    (hS : shadowSup β (scanA c q₀ q₁ g₀) (scanB c q₀ g₁) (scanC c β q₀ q₁) ≤ 0) :
    p₀*g₀ + p₁*g₁ + perspective c β (q₀*p₀) (q₁*p₀+q₀*p₁) ≤ perspective c β p₀ p₁ := by
  rcases hp₀.eq_or_lt with hzero | hp₀
  · subst p₀
    have h := mul_nonneg hB (show 0 ≤ 1-q₀ by linarith [hq₀.2])
    unfold scanB at h
    rw [sub_mul, div_mul_cancel₀ _ (sub_pos.mpr hq₀.2).ne'] at h
    simp only [zero_mul, mul_zero, zero_add, perspective_zero]
    nlinarith only [mul_nonneg h hp₁]
  have hC := scanC_nonneg hc hβ hq₀ hq₁
  have h := (shadowTerm_le_sup β (scanA c q₀ q₁ g₀) hB hC (div_nonneg hp₁ hp₀.le)).trans hS
  apply sub_nonpos.mp
  rw [scanStep_normalization hq₀ hp₀]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp₀.le (sub_nonneg.mpr hq₀.2.le)) h

/-- The terminal fresh-slice expected gain at count zero. -/
def freshT₀ (ψ₂ : ℝ → ℝ) (x : ℝ) : ℝ := x * exp (-x) + poissonAtLeastTwo x * ψ₂ x

/-- The coefficient of surviving count-one mass in condition (F). -/
def freshB (c : ℝ) (ψ₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  poissonAtLeastOne x * (c - ψ₁ x)

/-- The terminal fresh-slice expected gain at count one. -/
def freshT₁ (c : ℝ) (ψ₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  c * exp (-x) + poissonAtLeastOne x * ψ₁ x

theorem freshT₁_eq (c : ℝ) (ψ₁ : ℝ → ℝ) (x : ℝ) :
    freshT₁ c ψ₁ x = c - freshB c ψ₁ x := by
  unfold freshT₁ freshB poissonAtLeastOne
  ring

/-- The exact terminal inequality of Theorem 1, including a zero-measure
fresh slice. -/
theorem fresh_drift_le {c β x p₀ p₁ : ℝ} (ψ₁ ψ₂ : ℝ → ℝ)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hψ : ψ₁ x ≤ c) (hF : 0 < x → shadowSup β (freshT₀ ψ₂ x) (freshB c ψ₁ x) c ≤ 0) :
    p₀ * freshT₀ ψ₂ x + p₁ * freshT₁ c ψ₁ x ≤ perspective c β p₀ p₁ := by
  rcases hx.eq_or_lt with hx | hx
  · subst x
    simp [freshT₀, freshT₁, poissonAtLeastOne, poissonAtLeastTwo, perspective]
    rw [mul_comm p₁ c]
    exact le_add_of_nonneg_right (by positivity)
  have hBF : 0 ≤ freshB c ψ₁ x :=
    mul_nonneg (poissonAtLeastOne_pos hx).le (sub_nonneg.mpr hψ)
  rw [freshT₁_eq]
  rcases hp₀.eq_or_lt with hzero | hp₀
  · subst p₀
    simp only [zero_mul, zero_add, perspective_zero]
    nlinarith only [mul_nonneg hp₁ hBF]
  have h := (shadowTerm_le_sup β (freshT₀ ψ₂ x) hBF hc (div_nonneg hp₁ hp₀.le)).trans (hF hx)
  have hd : p₀ * (p₁/p₀) = p₁ := mul_div_cancel₀ _ hp₀.ne'
  unfold perspective
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos hp₀.le h, congrArg (fun t => freshB c ψ₁ x * t) hd]

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
