import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IidThreshold

/-! From an exponential score to measurable acceptance sets with the
message counts required for operational achievability. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory Filter Set
open scoped Topology

/-- For every sufficiently long block, rounding up the message count
preserves the rate and keeps the union bound below the error budget.
A nonpositive rate needs only one message. -/
theorem eventually_rate_test {T : Type} [MeasurableSpace T] (P Q : Measure T)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (R ε : ℝ) (hε : 0 < ε)
    (hs : 0 < R → ∃ f : T → ℝ, Measurable f ∧ Integrable f P ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂Q) ≤ 1 ∧ R < ∫ x, f x ∂P) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ Real.exp ((n : ℝ) * R) ≤ m ∧
      ∃ S : Set (Fin n → T), MeasurableSet S ∧
        (Measure.pi (fun _ : Fin n => P)).real Sᶜ +
          ((m - 1 : ℕ) : ℝ) * (Measure.pi (fun _ : Fin n => Q)).real S < ε := by
  by_cases hR : 0 < R
  · obtain ⟨f, hf, hi, he, hmean⟩ := hs hR
    obtain ⟨r, hRr, hr⟩ := exists_between hmean
    have ht : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * (R - r))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg
        (sub_neg.mpr hRr))
    have hlim := (iid_threshold_P P f hf hi r hr).add ht
    rw [zero_add] at hlim
    filter_upwards [hlim.eventually_lt_const hε] with n hn
    let m := ⌈Real.exp ((n : ℝ) * R)⌉₊
    have hm : 0 < m := Nat.ceil_pos.mpr (Real.exp_pos _)
    let S := {x : Fin n → T | (n : ℝ) * r ≤ ∑ i, f (x i)}
    refine ⟨m, hm, Nat.le_ceil _, S, measurableSet_le measurable_const
      (Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))), ?_⟩
    have hcomp : Sᶜ = {x : Fin n → T | ∑ i, f (x i) < (n : ℝ) * r} := by
      ext x
      simp [S]
    have hm' : ((m - 1 : ℕ) : ℝ) ≤ Real.exp ((n : ℝ) * R) := by
      rw [Nat.cast_sub hm, Nat.cast_one]
      exact (sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (Real.exp_nonneg _)).le)
    rw [hcomp]
    refine lt_of_le_of_lt (add_le_add le_rfl ?_) hn
    calc
      _ ≤ Real.exp ((n : ℝ) * R) * Real.exp (-(n : ℝ) * r) :=
        mul_le_mul hm' (iid_threshold_Q Q f hf he n r) measureReal_nonneg (Real.exp_nonneg _)
      _ = Real.exp ((n : ℝ) * (R - r)) := by rw [← Real.exp_add, neg_mul, mul_sub, sub_eq_add_neg]
  · refine Eventually.of_forall fun n => ⟨1, Nat.one_pos, ?_, univ, MeasurableSet.univ, ?_⟩
    · rw [Nat.cast_one, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hR)
    · simpa using hε

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``eventually_rate_test).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do
    throwError "eventually_rate_test depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
