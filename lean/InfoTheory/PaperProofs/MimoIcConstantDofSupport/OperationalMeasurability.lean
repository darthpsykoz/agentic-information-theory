import InfoTheory.PaperProofs.MimoIcConstantDofSupport.OperationalDof
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.OperationalRateBound

/-! The real operational sum capacity and both real degrees of freedom are Borel. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Filter MeasureTheory
open scoped ENNReal

private theorem mimoExtendedSumCapacity_le {K M N : ℕ} {H : ConstantMimoChannel K M N}
    {P : ℝ} (hP : 0 ≤ P) : mimoExtendedSumCapacity H P ≤
      ENNReal.ofReal (1 + Real.log 2 + (K : ℝ)*N*Real.log (2*(mimoEnvelopeVariance H P : ℝ))) := by
  classical
  unfold mimoExtendedSumCapacity
  apply iSup_le
  intro R
  split_ifs with h
  · exact ENNReal.ofReal_le_ofReal (mimoRateAchievable_sum_le hP h.2)
  · exact zero_le

theorem mimoExtendedNormalizedCapacity_eventually_bounded {K M N : ℕ}
    (H : ConstantMimoChannel K M N) : ∃ B : ℝ≥0∞, B ≠ ∞ ∧
      ∀ᶠ P : ℝ in atTop, mimoExtendedNormalizedCapacity H P ≤ B := by
  let A := 2 + 2*mimoGainEnergy H
  let B := 1 + Real.log 2 + (K : ℝ)*N*(Real.log A + 1)
  have hE := mimoGainEnergy_nonneg H
  have hA : 2 ≤ A := by dsimp [A]; linarith
  refine ⟨ENNReal.ofReal B,ENNReal.ofReal_ne_top,?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with P hP
  have hP₀ : 0 < P := (Real.exp_pos _).trans_le hP
  have hP₁ : 1 ≤ P := ((Real.one_lt_exp_iff.mpr zero_lt_one).le).trans hP
  have hlog : 1 ≤ Real.log P := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hP
  have hpos : 0 < Real.log P := zero_lt_one.trans_le hlog
  have hv : (mimoEnvelopeVariance H P : ℝ) = 1 + mimoGainEnergy H * P := mimoEnvelopeVariance_val H hP₀.le
  have hlog' : Real.log (2*(mimoEnvelopeVariance H P : ℝ)) ≤ Real.log A + Real.log P := by
    rw [hv,← Real.log_mul (by linarith : A ≠ 0) hP₀.ne']
    apply Real.log_le_log (by positivity)
    dsimp [A]
    nlinarith
  have hbound : 1 + Real.log 2 + (K : ℝ)*N*Real.log (2*(mimoEnvelopeVariance H P : ℝ)) ≤ B * Real.log P := by
    calc
      _ ≤ 1 + Real.log 2 + (K : ℝ)*N*(Real.log A + Real.log P) := by gcongr
      _ ≤ B * Real.log P := by
        have hB : 0 ≤ 1 + Real.log 2 + (K : ℝ)*N*Real.log A := by
          have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
          have hLA := Real.log_nonneg (show 1 ≤ A by linarith)
          positivity
        dsimp [B]
        nlinarith only [mul_nonneg hB (sub_nonneg.mpr hlog)]
  unfold mimoExtendedNormalizedCapacity
  calc
    _ ≤ ENNReal.ofReal (1 + Real.log 2 + (K : ℝ)*N*Real.log (2*(mimoEnvelopeVariance H P : ℝ))) /
        ENNReal.ofReal (Real.log P) := ENNReal.div_le_div (mimoExtendedSumCapacity_le hP₀.le) le_rfl
    _ ≤ ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_div_of_pos hpos]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hpos).mpr hbound)

/-- Lemma 10 for the physical channel and the operational capacity. -/
theorem mimoOperationalCapacityDoF_measurable {K M N : ℕ} :
    (∀ P > (0 : ℝ), Measurable (fun H : ConstantMimoChannel K M N => mimoSumCapacity H P)) ∧
    Measurable (fun H : ConstantMimoChannel K M N =>
      liminf (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop) ∧
    Measurable (fun H : ConstantMimoChannel K M N =>
      limsup (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop) :=
  ⟨fun P hP => mimoSumCapacity_measurable hP.le,
    mimoDof_measurable_of_eventual_bound mimoExtendedNormalizedCapacity_eventually_bounded⟩

open Lean in
run_cmd do
  for decl in #[``mimoExtendedNormalizedCapacity_eventually_bounded, ``mimoOperationalCapacityDoF_measurable] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
