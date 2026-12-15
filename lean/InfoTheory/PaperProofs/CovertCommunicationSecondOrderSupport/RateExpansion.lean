import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.WeightShortfall

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

open InfoTheory.Problems.CovertCommunicationSecondOrder

noncomputable section

/-- The first three orders of the binary rate at square-root weight. -/
def thirdOrderRate (D V ε a n : ℝ) : ℝ :=
  a * D * Real.sqrt n + Real.sqrt (a * V) * gaussQinv (1 - ε) * n^((1 : ℝ)/4) +
    (if 0 < V then (1 : ℝ)/4 else 0) * Real.log n

/-- Exact scalar expansion, including the constant logarithmic term. -/
theorem binaryRate_expand {D V ε a n : ℝ} (ha : 0 < a) (hn : 0 < n) :
    binaryRate D V ε (a * Real.sqrt n) = thirdOrderRate D V ε a n +
      (if 0 < V then (1 : ℝ)/2 else 0) * Real.log a := by
  have hroot : Real.sqrt (Real.sqrt n) = n ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le]
    norm_num
  have hlog : Real.log (a * Real.sqrt n) = Real.log a + Real.log n / 2 := by
    rw [Real.log_mul ha.ne' (Real.sqrt_pos.mpr hn).ne', Real.log_sqrt hn.le]
  unfold binaryRate thirdOrderRate
  rw [Real.sqrt_mul ha.le, hroot, Real.sqrt_mul ha.le, hlog]
  by_cases hV : 0 < V <;> simp only [hV, ite_true, ite_false] <;> ring

end

run_cmd do
  for result in #[``binaryRate_expand] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
