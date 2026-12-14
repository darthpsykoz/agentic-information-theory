import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-! Strict improvement from adding a row with an exclusive output atom. -/

namespace InfoTheory.PaperProofs.SingleDuplicationStickyCapacity

variable {Y : Type*} [Fintype Y]

noncomputable def finiteEntropy (Q : Y → ℝ) : ℝ :=
  ∑ y, Real.negMulLog (Q y)

private theorem entropy_mix_new_atom [DecidableEq Y] (Q W : Y → ℝ)
    (hQ : ∀ y, 0 ≤ Q y) (hW : ∀ y, 0 ≤ W y)
    (y₀ : Y) (hQ₀ : Q y₀ = 0) (hW₀ : 0 < W y₀)
    (u : ℝ) (hu : 0 < u) (hu' : u < 1) :
    (1-u)*finiteEntropy Q + u*finiteEntropy W + u*W y₀*(-Real.log u) ≤
      finiteEntropy (fun y => (1-u)*Q y+u*W y) := by
  have hlocal (y : Y) : (1-u)*Real.negMulLog (Q y) + u*Real.negMulLog (W y) +
      (if y = y₀ then u*W y₀*(-Real.log u) else 0) ≤
      Real.negMulLog ((1-u)*Q y+u*W y) := by
    by_cases hy : y = y₀
    · subst y
      simp only [ite_eq_left rfl, hQ₀, mul_zero, zero_add, Real.negMulLog_zero]
      unfold Real.negMulLog
      rw [Real.log_mul hu.ne' hW₀.ne']
      exact le_of_eq (by simp only [ite_true]; ring)
    · rw [ite_eq_right hy, add_zero]
      exact Real.concaveOn_negMulLog.2 (hQ y) (hW y) (by linarith) hu.le (by ring)
  have h := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hlocal y)
  simpa only [finiteEntropy, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

/-- For every old finite mixture, adding a new row with fresh output mass
strictly increases information per unit cost for a suitable mixing weight. -/
theorem strict_rate_of_exclusive_atom [DecidableEq Y] (Q W : Y → ℝ)
    (hQ : ∀ y, 0 ≤ Q y) (hW : ∀ y, 0 ≤ W y)
    (y₀ : Y) (hQ₀ : Q y₀ = 0) (hW₀ : 0 < W y₀)
    (condH mean cost : ℝ) (hm : 0 < mean) (hc : 0 < cost) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1,
      (finiteEntropy (fun y => (1-u)*Q y+u*W y) -
        ((1-u)*condH + u*finiteEntropy W)) / ((1-u)*mean + u*cost) >
        (finiteEntropy Q-condH)/mean := by
  let r := (finiteEntropy Q-condH)/mean
  let a := max 0 (r * cost / W y₀)
  let u := Real.exp (-(a+1))
  have ha : 0 ≤ a := le_max_left _ _
  have hu : 0 < u := Real.exp_pos _
  have hu' : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hU : -Real.log u = a+1 := by simp [u]
  have hrate : r * mean = finiteEntropy Q-condH := div_mul_cancel₀ _ hm.ne'
  have hWlog : r*cost < W y₀*(-Real.log u) := by
    rw [hU]
    have hall : r*cost / W y₀ < a+1 := lt_of_le_of_lt (le_max_right _ _) (by linarith)
    simpa only [mul_comm (a+1) (W y₀)] using (div_lt_iff₀ hW₀).mp hall
  refine ⟨u, ⟨hu, hu'⟩, ?_⟩
  change r < _
  have hp : 0 < (1-u)*mean + u*cost :=
    add_pos (mul_pos (sub_pos.mpr hu') hm) (mul_pos hu hc)
  apply (lt_div_iff₀ hp).mpr
  have hl := entropy_mix_new_atom Q W hQ hW y₀ hQ₀ hW₀ u hu hu'
  calc
    _ = (1-u)*(finiteEntropy Q-condH) + u*(r*cost) := by
      linear_combination (1-u)*hrate
    _ < (1-u)*(finiteEntropy Q-condH) + u*(W y₀*(-Real.log u)) := by
      linarith [mul_lt_mul_of_pos_left hWlog hu]
    _ ≤ _ := by nlinarith [hl]

end InfoTheory.PaperProofs.SingleDuplicationStickyCapacity
