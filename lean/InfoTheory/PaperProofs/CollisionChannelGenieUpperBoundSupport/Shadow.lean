import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! The exact scalar supremum and perspective bounds in the reduction. -/

open Set Real

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

/-- The supremum in the certificate conditions (F), (G1), and (G2). -/
def shadowSup (β A B C : ℝ) : ℝ :=
  sSup ((fun z => A - B * z - C * exp (-β * z)) '' Ici 0)

def clippedLogCost (y : ℝ) : ℝ :=
  if y = 0 then 0 else if y < 1 then y * (1 - log y) else 1

private theorem shadowRange_bdd (β A : ℝ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    BddAbove ((fun z => A - B * z - C * exp (-β * z)) '' Ici 0) := by
  refine ⟨A, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact sub_le_self _ (mul_nonneg hC (exp_nonneg _)) |>.trans
    (sub_le_self _ (mul_nonneg hB hz))

theorem shadowTerm_le_sup (β A : ℝ) {B C z : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hz : 0 ≤ z) :
    A - B * z - C * exp (-β * z) ≤ shadowSup β A B C :=
  le_csSup (shadowRange_bdd β A hB hC) ⟨z, hz, rfl⟩

theorem shadowSup_le_of_forall (β A B C M : ℝ)
    (h : ∀ z ≥ 0, A - B * z - C * exp (-β * z) ≤ M) :
    shadowSup β A B C ≤ M := by
  apply csSup_le
  · exact ⟨_, 0, show (0 : ℝ) ∈ Ici 0 by simp, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact h z hz

/-- Lemma 4's closed form, including the unattained supremum at B=0. -/
theorem shadowSup_eq {β A B C : ℝ} (hβ : 0 < β) (hB : 0 ≤ B) (hC : 0 < C) :
    shadowSup β A B C = A - C * clippedLogCost (B / (β * C)) := by
  have hβC := mul_pos hβ hC
  by_cases hzB : B = 0
  · rw [hzB, zero_div, clippedLogCost, if_pos rfl, mul_zero, sub_zero]
    refine le_antisymm (shadowSup_le_of_forall _ _ _ _ _ fun z _ => ?_) ?_
    · rw [zero_mul, sub_zero]
      exact sub_le_self _ (mul_nonneg hC.le (exp_nonneg _))
    by_contra! h
    let δ := (A - shadowSup β A 0 C) / (2 * C)
    have hδ : 0 < δ := div_pos (sub_pos.mpr h) (by positivity)
    let z := max 0 (- log δ / β)
    have hz : 0 ≤ z := le_max_left _ _
    have he : exp (-β * z) ≤ δ := by
      rw [← exp_log hδ]
      apply exp_le_exp.mpr
      have hzq : -log δ / β ≤ z := le_max_right _ _
      have h := (div_le_iff₀ hβ).mp hzq
      nlinarith only [h]
    have ht := shadowTerm_le_sup β A (le_refl (0 : ℝ)) hC.le hz
    have hh := mul_le_mul_of_nonneg_left he hC.le
    have hprod : C * δ = (A - shadowSup β A 0 C) / 2 := by
      dsimp [δ]
      field_simp
    rw [hprod] at hh
    simp only [zero_mul, sub_zero] at ht
    linarith
  have hBp := lt_of_le_of_ne hB (Ne.symm hzB)
  by_cases hlarge : β * C ≤ B
  · have hy : 1 ≤ B / (β * C) := (le_div_iff₀ hβC).mpr (by simpa using hlarge)
    rw [clippedLogCost, if_neg (div_ne_zero hzB hβC.ne'), if_neg (not_lt_of_ge hy), mul_one]
    refine le_antisymm (shadowSup_le_of_forall _ _ _ _ _ ?_) ?_
    · intro z hz
      have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-β * z)) hC.le
      have hh := mul_le_mul_of_nonneg_right hlarge hz
      nlinarith only [h, hh]
    · simpa using shadowTerm_le_sup β A hB hC.le (le_refl (0 : ℝ))
  · let y := B / (β * C)
    have hy₀ : 0 < y := div_pos hBp hβC
    have hy₁ : y < 1 := (div_lt_iff₀ hβC).mpr (by simpa using lt_of_not_ge hlarge)
    let z₀ := -log y / β
    have hz₀ : 0 ≤ z₀ := div_nonneg (neg_nonneg.mpr (log_nonpos hy₀.le hy₁.le)) hβ.le
    have he₀ : exp (-β * z₀) = y := by
      have he : -β * z₀ = log y := by dsimp [z₀]; field_simp
      rw [he, exp_log hy₀]
    have hBy : B = β * C * y := by dsimp [y]; field_simp
    rw [clippedLogCost, if_neg hy₀.ne', if_pos hy₁]
    have heq : A - B * z₀ - C * exp (-β * z₀) = A - C * (y * (1 - log y)) := by
      rw [he₀, hBy]
      dsimp [z₀]
      field_simp
      ring
    refine le_antisymm (shadowSup_le_of_forall _ _ _ _ _ ?_) ?_
    · intro z hz
      have h₁ : exp (-β * z) = y * exp (-β * (z - z₀)) := by
        rw [← he₀, ← exp_add]
        congr 1
        ring
      have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (-β * (z - z₀)))
        (mul_nonneg hC.le hy₀.le)
      rw [← heq, h₁, he₀, hBy]
      nlinarith only [h₂]
    · rw [← heq]
      exact shadowTerm_le_sup β A hB hC.le hz₀

/-- The enclosure direction used by the ball certificate. -/
theorem shadowSup_le_of_box {β A B C Ahi Blo Clo : ℝ}
    (hA : A ≤ Ahi) (hBlo : 0 ≤ Blo) (hB : Blo ≤ B) (hClo : 0 ≤ Clo) (hC : Clo ≤ C) :
    shadowSup β A B C ≤ shadowSup β Ahi Blo Clo := by
  apply shadowSup_le_of_forall
  intro z hz
  refine le_trans ?_ (shadowTerm_le_sup β Ahi hBlo hClo hz)
  linarith only [hA, mul_le_mul_of_nonneg_right hB hz, mul_le_mul_of_nonneg_right hC (exp_nonneg (-β*z))]

/-- Endpoint evaluation of the clipped logarithmic cost uses the
nondecreasing direction on its entire nonnegative domain. -/
theorem clippedLogCost_mono : MonotoneOn clippedLogCost (Ici 0) := by
  intro x hx y hy hxy
  have h := shadowSup_le_of_box (β := 1) (A := 0) (B := y) (C := 1)
    (Ahi := 0) (Blo := x) (Clo := 1) le_rfl (mem_Ici.mp hx) hxy (by norm_num) le_rfl
  rw [shadowSup_eq (by norm_num) (mem_Ici.mp hy) (by norm_num),
    shadowSup_eq (by norm_num) (mem_Ici.mp hx) (by norm_num)] at h
  simpa using h

/-- The perspective used for the two surviving scan counts. The formula
also gives the specified linear boundary value when p₀=0. -/
def perspective (c β p₀ p₁ : ℝ) : ℝ :=
  c * p₁ + c * p₀ * exp (-β * (p₁ / p₀))

theorem perspective_zero (c β p : ℝ) : perspective c β 0 p = c * p := by
  simp [perspective]

theorem perspective_initial (c β : ℝ) : perspective c β 1 0 = c := by
  simp [perspective]

/-- Lemma 5. A known-singleton piece does not increase the perspective. -/
theorem perspective_singleton_le {c β p₀ p₁ q : ℝ} (hc : 0 ≤ c) (hβ : β ∈ Icc (0 : ℝ) 1)
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hq : q ∈ Icc (0 : ℝ) 1) :
    perspective c β ((1-q)*p₀) (q*p₀+(1-q)*p₁) ≤ perspective c β p₀ p₁ := by
  rcases hp₀.eq_or_lt with hzero | hpos
  · subst p₀
    simp [perspective]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hp₁ (by linarith [hq.1])) hc
  let z := p₁ / p₀
  have hz : 0 ≤ z := div_nonneg hp₁ hp₀
  have hbase : 0 ≤ z + exp (-β*z) - 1 := by
    have h := add_one_le_exp (-β*z)
    have hh := mul_le_of_le_one_left hz hβ.2
    linarith
  by_cases hq1 : q = 1
  · subst q
    simp only [sub_self, zero_mul, one_mul, add_zero, perspective_zero]
    have hx : c * p₀ * z = c * p₁ := by dsimp [z]; field_simp
    unfold perspective
    nlinarith only [hx, mul_nonneg (mul_nonneg hc hp₀) hbase]
  have hqpos : 0 < 1 - q := sub_pos.mpr (lt_of_le_of_ne hq.2 hq1)
  let s := q / (1-q)
  have hs : 0 ≤ s := div_nonneg hq.1 hqpos.le
  have he : (q*p₀+(1-q)*p₁) / ((1-q)*p₀) = z+s := by
    dsimp [z,s]
    field_simp
    ring
  have hsc : c * p₀ * z = c * p₁ := by dsimp [z]; field_simp
  have hd :
      perspective c β p₀ p₁ - perspective c β ((1-q)*p₀) (q*p₀+(1-q)*p₁) =
        c * p₀ * (q * (z + exp (-β*z) - 1) + (1-q) * exp (-β*z) * (1 - exp (-β*s))) := by
    unfold perspective
    rw [he, show -β * (z+s) = -β*z + -β*s by ring, exp_add]
    change c*p₁ + c*p₀*exp (-β*z) -
      (c*(q*p₀+(1-q)*p₁) + c*((1-q)*p₀)*(exp (-β*z)*exp (-β*s))) = _
    nlinarith only [congrArg (fun x => q*x) hsc]
  apply sub_nonneg.mp
  rw [hd]
  have htail : 0 ≤ 1 - exp (-β*s) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [mul_nonneg hβ.1 hs]))
  exact mul_nonneg (mul_nonneg hc hp₀) (add_nonneg (mul_nonneg hq.1 hbase)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) (exp_nonneg _)) htail))

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
