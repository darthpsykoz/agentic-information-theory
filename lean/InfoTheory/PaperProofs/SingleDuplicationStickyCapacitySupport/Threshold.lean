import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Exact pole and inverse identities for the duplication threshold. -/

namespace InfoTheory.PaperProofs.SingleDuplicationStickyCapacity

noncomputable section

def duplicationPGF (p z : ℝ) : ℝ := (1-p)*z + p*z^2

def branchRadius (p : ℝ) : ℝ := (1-p)^2 / (4*p)

def criticalRoot (p : ℝ) : ℝ := 2*(1+Real.sqrt 2)*p/(1-p)

def poleRadius (p ρ : ℝ) : ℝ := duplicationPGF p ρ⁻¹

def principalInverse (p z : ℝ) : ℝ :=
  (1-p)/(2*p) * (Real.sqrt (1+z/branchRadius p)-1)

theorem duplicationPGF_principalInverse (p z : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hz : -branchRadius p ≤ z) : duplicationPGF p (principalInverse p z) = z := by
  have hq : 0 < 1-p := sub_pos.mpr hp'
  have hA : 0 < branchRadius p := div_pos (sq_pos_of_pos hq) (by positivity)
  have hr : 0 ≤ 1+z/branchRadius p := by
    have h := (le_div_iff₀ hA).mpr (show -1 * branchRadius p ≤ z by linarith)
    linarith
  let s := Real.sqrt (1+z/branchRadius p)
  have hs : s^2 = 1+z/branchRadius p := Real.sq_sqrt hr
  have he : duplicationPGF p (principalInverse p z) = branchRadius p * (s^2-1) := by
    unfold duplicationPGF principalInverse branchRadius
    change (1-p)*((1-p)/(2*p)*(s-1)) + p*((1-p)/(2*p)*(s-1))^2 =
      (1-p)^2/(4*p)*(s^2-1)
    field_simp
    ring
  rw [he, hs, add_sub_cancel_left]
  field_simp

theorem criticalRoot_pos (p : ℝ) (hp : 0 < p) (hp' : p < 1) : 0 < criticalRoot p := by
  unfold criticalRoot
  exact div_pos (by positivity) (sub_pos.mpr hp')

theorem poleRadius_at_criticalRoot (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    poleRadius p (criticalRoot p) = branchRadius p := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hq : 0 < 1-p := sub_pos.mpr hp'
  unfold poleRadius duplicationPGF criticalRoot branchRadius
  field_simp [show 1 + Real.sqrt 2 ≠ 0 by positivity]
  nlinarith

theorem poleRadius_strictAnti (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    StrictAntiOn (poleRadius p) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hr := (inv_lt_inv₀ hy hx).mpr hxy
  have hs : 0 ≤ y⁻¹ := inv_nonneg.mpr hy.le
  have ht : y⁻¹^2 < x⁻¹^2 := by
    nlinarith [mul_pos (sub_pos.mpr hr) (add_pos_of_nonneg_of_pos hs (inv_pos.mpr hx))]
  unfold poleRadius duplicationPGF
  exact add_lt_add (mul_lt_mul_of_pos_left hr (sub_pos.mpr hp'))
    (mul_lt_mul_of_pos_left ht hp)

theorem poleRadius_le_branch_iff (p ρ : ℝ) (hp : 0 < p) (hp' : p < 1) (hρ : 0 < ρ) :
    poleRadius p ρ ≤ branchRadius p ↔ criticalRoot p ≤ ρ := by
  rw [← poleRadius_at_criticalRoot p hp hp']
  exact (poleRadius_strictAnti p hp hp').le_iff_ge hρ (criticalRoot_pos p hp hp')

theorem criticalRoot_lt_one (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    criticalRoot p < 1 ↔ p < 3-2*Real.sqrt 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hmul : (3 - 2*Real.sqrt 2)*(3 + 2*Real.sqrt 2) = 1 := by nlinarith
  have hpos : 0 < 3 + 2*Real.sqrt 2 := by positivity
  unfold criticalRoot
  rw [div_lt_one (sub_pos.mpr hp')]
  constructor
  · intro h
    apply (lt_of_mul_lt_mul_right _ hpos.le)
    nlinarith
  · intro h
    nlinarith [mul_lt_mul_of_pos_right h hpos]

/-- The scalar strict comparison used in the threshold derivative. -/
theorem threshold_log_strict (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    1 + Real.log ((1-p)/p) < 1/(p*(1-p)) := by
  have hq : 0 < 1-p := sub_pos.mpr hp'
  have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp)
  have hleft : ((1-p)/p) * (p*(1-p)) < 1 := by
    have he : ((1-p)/p)*(p*(1-p)) = (1-p)^2 := by field_simp
    rw [he]
    nlinarith [mul_pos hp hq]
  exact (by linarith [hlog] : 1+Real.log ((1-p)/p) ≤ (1-p)/p).trans_lt
    ((lt_div_iff₀ (mul_pos hp hq)).2 hleft)

end

end InfoTheory.PaperProofs.SingleDuplicationStickyCapacity
