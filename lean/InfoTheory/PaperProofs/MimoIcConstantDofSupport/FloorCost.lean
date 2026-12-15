import InfoTheory.PaperProofs.MimoIcConstantDofSupport.Quantization

open MeasureTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.MimoIcConstantDof

/-- Entropy of a countable quantizer is nonnegative, even without bounded support. -/
theorem floorCost_entropy_nonneg {n : ℕ} (scale : ℝ)
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν] :
    0 ≤ floorQuantizedEntropy scale ν := by
  let q : (Fin n → ℝ) → (Fin n → ℤ) := fun x i => ⌊scale * x i⌋
  have hq : Measurable q := measurable_pi_iff.mpr fun i =>
    Int.measurable_floor.comp (measurable_const.mul (measurable_pi_apply i))
  let p := ν.map q
  haveI : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr inferInstance
  unfold floorQuantizedEntropy
  change 0 ≤ ∑' z, -(p {z}).toReal * Real.log (p {z}).toReal
  apply tsum_nonneg
  intro z
  exact Real.negMulLog_nonneg ENNReal.toReal_nonneg
    ((ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one)

/-- The information cost of the actual floor cell is integrable and averages to its entropy. -/
theorem floorCost_integrable_and_integral {n : ℕ} (scale : ℝ)
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (R : ℝ) (hR : ∀ᵐ x ∂ν, ∀ i, |x i| ≤ R) :
    let q : (Fin n → ℝ) → (Fin n → ℤ) := fun x i => ⌊scale * x i⌋
    let p := ν.map q
    Integrable (fun x => -Real.log ((p {q x}).toReal)) ν ∧
      (∫ x, -Real.log ((p {q x}).toReal) ∂ν) = floorQuantizedEntropy scale ν := by
  classical
  dsimp only
  let q : (Fin n → ℝ) → (Fin n → ℤ) := fun x i => ⌊scale * x i⌋
  let p := ν.map q
  let cost : (Fin n → ℤ) → ℝ := fun z => -Real.log (p {z}).toReal
  have hq : Measurable q := measurable_pi_iff.mpr fun i =>
    Int.measurable_floor.comp (measurable_const.mul (measurable_pi_apply i))
  obtain ⟨B, hB⟩ := exists_nat_gt (|scale| * R + 1)
  have hbox : ∀ᵐ x ∂ν, ∀ i, -(B : ℤ) ≤ ⌊scale * x i⌋ ∧ ⌊scale * x i⌋ ≤ (B : ℤ) := by
    filter_upwards [hR] with x hx
    intro i
    have hab : |scale * x i| ≤ |scale| * R := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg scale)
    have hlo : -(B : ℝ) ≤ (⌊scale * x i⌋ : ℝ) := by
      linarith [Int.lt_floor_add_one (scale * x i), neg_abs_le (scale * x i)]
    have hhi : (⌊scale * x i⌋ : ℝ) ≤ (B : ℝ) := by
      linarith [Int.floor_le (scale * x i), le_abs_self (scale * x i)]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  let c : (Fin n → ℝ) → (Fin n → QuantizerBox B) := clippedQuantizer B scale
  have hcl : Measurable (clippedFloor B) := by
    refine Measurable.subtype_mk ?_
    exact measurable_const.max (measurable_const.min Int.measurable_floor)
  have hc : Measurable c := measurable_pi_iff.mpr fun i =>
    hcl.comp (measurable_const.mul (measurable_pi_apply i))
  let val : (Fin n → QuantizerBox B) → (Fin n → ℤ) := fun z i => (z i).val
  have heq : ∀ᵐ x ∂ν, val (c x) = q x := by
    filter_upwards [hbox] with x hx
    funext i
    simp [val, c, clippedQuantizer, clippedFloor, min_eq_right (hx i).2, max_eq_right (hx i).1, q]
  haveI : IsProbabilityMeasure (ν.map c) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  have hi : Integrable (fun x => cost (val (c x))) ν := by
    apply (integrable_map_measure (g := fun z => cost (val z))
      (measurable_of_countable _).aestronglyMeasurable hc.aemeasurable).mp
    exact Integrable.of_finite
  have hiq : Integrable (fun x => cost (q x)) ν := hi.congr (heq.mono fun x hx => congrArg cost hx)
  have hip : Integrable cost p := (integrable_map_measure (g := cost)
    (measurable_of_countable _).aestronglyMeasurable hq.aemeasurable).mpr hiq
  constructor
  · exact hiq
  · change (∫ x, cost (q x) ∂ν) = floorQuantizedEntropy scale ν
    rw [← integral_map hq.aemeasurable (measurable_of_countable cost).aestronglyMeasurable]
    rw [integral_countable hip]
    unfold floorQuantizedEntropy
    change (∑' z, (p {z}).toReal • cost z) = ∑' z, -(p {z}).toReal * Real.log (p {z}).toReal
    congr 1
    funext z
    simp [cost, smul_eq_mul]

open Lean in
run_cmd do
  for decl in #[``floorCost_entropy_nonneg, ``floorCost_integrable_and_integral] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
