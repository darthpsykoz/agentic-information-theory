import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Exact edge-budget and continuous optimization for the hub construction. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Real

def hubEdgeCount (v w : ℕ) : ℕ := v.choose 2 - (v-w).choose 2

theorem real_choose_two (v : ℕ) : (v.choose 2 : ℝ) = (v:ℝ)*((v:ℝ)-1)/2 := by
  induction v with
  | zero => norm_num
  | succ v ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, Nat.cast_succ, ih]
    ring

theorem hub_count_ge_width {v w : ℕ} (h : w ≤ v) :
    (hubEdgeCount v w : ℝ) = (w:ℝ)*v - (w:ℝ)*((w:ℝ)+1)/2 := by
  have hc : (v-w).choose 2 ≤ v.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le _ _)
  rw [hubEdgeCount, Nat.cast_sub hc, real_choose_two, real_choose_two, Nat.cast_sub h]
  ring

noncomputable def hubParameter (b : ℝ) (v w : ℕ) : ℝ :=
  (v:ℝ)^2 * (2:ℝ) ^ (b - (hubEdgeCount v w : ℝ)/v)

noncomputable def hubContinuous (b w v : ℝ) : ℝ :=
  v^2 * (2:ℝ) ^ (b-w+w*(w+1)/(2*v))

noncomputable def optimalHubSize (w : ℝ) : ℝ := log 2 / 4 * w * (w+1)

private theorem exp_ge_e_mul {x : ℝ} (hx : 0 < x) : exp 1*x ≤ exp x := by
  have h : 1 + log x ≤ x := by linarith [log_le_sub_one_of_pos hx]
  simpa only [exp_add, exp_log hx] using Real.exp_le_exp.mpr h

private theorem exp_gt_e_mul {x : ℝ} (hx : 0 < x) (hn : x ≠ 1) : exp 1*x < exp x := by
  have h : 1 + log x < x := by linarith [log_lt_sub_one_of_pos hx hn]
  simpa only [exp_add, exp_log hx] using Real.exp_lt_exp.mpr h

private theorem hubContinuous_factor (b w v : ℝ) :
    hubContinuous b w v = (v * exp (optimalHubSize w/v))^2 * (2:ℝ)^(b-w) := by
  unfold hubContinuous optimalHubSize
  rw [rpow_add (by norm_num : (0:ℝ) < 2), rpow_def_of_pos (by norm_num : (0:ℝ) < 2)
    (w*(w+1)/(2*v)), mul_pow, ← exp_nat_mul]
  push_cast
  ring_nf

theorem hubContinuous_minimum (b : ℝ) {w v : ℝ} (hw : 0 < w) (hv : 0 < v) :
    (exp 1 * optimalHubSize w)^2 * (2:ℝ)^(b-w) ≤ hubContinuous b w v ∧
    (hubContinuous b w v = (exp 1 * optimalHubSize w)^2 * (2:ℝ)^(b-w) ↔
      v = optimalHubSize w) := by
  have hlog : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  have hc : 0 < optimalHubSize w := by unfold optimalHubSize; positivity
  have hx : 0 < optimalHubSize w/v := div_pos hc hv
  have hmul : v * (exp 1 * (optimalHubSize w / v)) = exp 1 * optimalHubSize w := by
    field_simp [hv.ne']
  have hbase : 0 < (2:ℝ)^(b-w) := rpow_pos_of_pos (by norm_num) _
  have hmin : exp 1 * optimalHubSize w ≤ v * exp (optimalHubSize w/v) := by
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left (exp_ge_e_mul hx) hv.le
  rw [hubContinuous_factor]
  constructor
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmin 2) hbase.le
  · constructor
    · intro he
      by_contra hne
      have hnx : optimalHubSize w / v ≠ 1 := by
        intro h
        apply hne
        symm
        simpa using (div_eq_iff hv.ne').1 h
      have hs : exp 1 * optimalHubSize w < v * exp (optimalHubSize w/v) := by
        rw [← hmul]
        exact mul_lt_mul_of_pos_left (exp_gt_e_mul hx hnx) hv
      exact (mul_lt_mul_of_pos_right ((sq_lt_sq₀ (by positivity) (by positivity)).2 hs)
        hbase).ne he.symm
    · rintro rfl
      rw [div_self hc.ne', mul_comm (optimalHubSize w)]

theorem hubParameter_lower (b : ℝ) {v w : ℕ} (hw : 1 ≤ w) (hvw : w ≤ v) :
    hubParameter b v w = hubContinuous b w v ∧
      (exp 1 * optimalHubSize w)^2 * (2:ℝ)^(b-w) ≤ hubParameter b v w := by
  have hw₀ : (0:ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hv₀ : (0:ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have he : hubParameter b v w = hubContinuous b w v := by
    unfold hubParameter hubContinuous
    rw [hub_count_ge_width hvw]
    congr 2
    field_simp [hv₀.ne']
    ring
  exact ⟨he, he ▸ (hubContinuous_minimum b hw₀ hv₀).1⟩

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
