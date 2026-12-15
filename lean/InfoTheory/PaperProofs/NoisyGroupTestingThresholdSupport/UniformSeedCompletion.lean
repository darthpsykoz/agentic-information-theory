import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.CompletionBackground

/-! Conditioning the uniform fixed-size sample on its first draw. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

private theorem firstDraw_conditional_point (U : Finset V) {k : ℕ} (hk₀ : 0 < k)
    {a : V} (ha : a ∈ U) (S : Finset V) :
    completionGiven U k {a} {S} =
      if S ∈ U.powersetCard k ∧ a ∈ S then
        ((U.card-1).choose (k-1) : ℝ≥0∞)⁻¹ else 0 := by
  have hA : ({a} : Finset V) ⊆ U := Finset.singleton_subset_iff.mpr ha
  have hAk : ({a} : Finset V).card ≤ k := by simpa using Nat.succ_le_of_lt hk₀
  rw [completionGiven, if_pos ⟨hA,hAk⟩, Measure.uniformOfFinset_apply_singleton,
    card_sample_contains U {a} k hA hAk]
  simp only [Finset.card_singleton, Finset.mem_filter, Finset.singleton_subset_iff]

/-- Uniform first draw followed by uniform completion conditional on that
draw, on the exact finite population. -/
noncomputable def sampleByFirstDraw (U : Finset V) (k : ℕ) : Measure (Finset V) :=
  (U.card : ℝ≥0∞)⁻¹ • ∑ a ∈ U, completionGiven U k {a}

theorem sampleByFirstDraw_probability (U : Finset V) {k : ℕ} (hk₀ : 0 < k) (hk : k ≤ U.card) :
    IsProbabilityMeasure (sampleByFirstDraw U k) := by
  refine ⟨?_⟩
  rw [sampleByFirstDraw, Measure.smul_apply, smul_eq_mul, sum_apply]
  have hh : (∑ a ∈ U, completionGiven U k {a} univ) = (U.card : ℝ≥0∞) := by
    have h (a : V) : completionGiven U k {a} univ = 1 := (completionGiven_probability U hk {a}).measure_univ
    simp [h, nsmul_eq_mul]
  rw [hh]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (hk₀.trans_le hk).ne') (ENNReal.natCast_ne_top _)

/-- Uniform subset sampling equals first drawing one item and then adjoining
a sample from the remaining population. -/
theorem sampleByFirstDraw_eq (U : Finset V) {k : ℕ} (hk₀ : 0 < k) (hk : k ≤ U.card) :
    sampleByFirstDraw U k = completionSample U k := by
  classical
  letI := sampleByFirstDraw_probability U hk₀ hk
  letI := completionSample_probability U hk
  apply Measure.ext_of_singleton
  intro S
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [measureReal_def, sampleByFirstDraw, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, sum_apply]
  have hh :
      (∑ a ∈ U, completionGiven U k {a} {S}) =
      ∑ a ∈ U, if S ∈ U.powersetCard k ∧ a ∈ S then
        ((U.card-1).choose (k-1) : ℝ≥0∞)⁻¹ else 0 :=
    Finset.sum_congr rfl fun a ha => firstDraw_conditional_point U hk₀ ha S
  rw [hh, measureReal_def, completionSample, Measure.uniformOfFinset_apply_singleton]
  by_cases hS : S ∈ U.powersetCard k
  · obtain ⟨hSU,hSc⟩ := Finset.mem_powersetCard.mp hS
    simp only [hS, true_and, ite_true]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSU,
      Finset.sum_const, nsmul_eq_mul, hSc, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      Finset.card_powersetCard]
    have hchoose : U.card*((U.card-1).choose (k-1)) = U.card.choose k*k := by
      have h := Nat.add_one_mul_choose_eq (U.card-1) (k-1)
      rwa [Nat.sub_add_cancel (hk₀.trans_le hk), Nat.sub_add_cancel hk₀] at h
    have hc : (U.card : ℝ)*((U.card-1).choose (k-1) : ℝ) = (U.card.choose k : ℝ)*(k : ℝ) := by
      exact_mod_cast hchoose
    have hN : (0 : ℝ) < U.card := by exact_mod_cast (hk₀.trans_le hk)
    have hB : (0 : ℝ) < (U.card-1).choose (k-1) := by exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hk 1)
    have hC : (0 : ℝ) < U.card.choose k := by exact_mod_cast Nat.choose_pos hk
    field_simp [hN.ne',hB.ne',hC.ne']
    linarith only [hc]
  · simp [hS]

/-- Average a statistic over first draws and the exact conditional
completion law, without any independence assumption on the final bits. -/
theorem completionSample_integral_firstDraw (U : Finset V) {k : ℕ} (hk₀ : 0 < k) (hk : k ≤ U.card)
    (f : Finset V → ℝ) :
    (∫ S, f S ∂completionSample U k) = (∑ a ∈ U, ∫ S, f S ∂completionGiven U k {a})/U.card := by
  rw [← sampleByFirstDraw_eq U hk₀ hk, sampleByFirstDraw, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [integral_finsetSum_measure (fun a _ => by
    letI := completionGiven_probability U hk {a}
    exact Integrable.of_finite), div_eq_inv_mul]

/-- Transposing two items of the population sends the completion conditional
on the first to the completion conditional on the second. -/
theorem completionGiven_swap (U : Finset V) {k : ℕ} (hk₀ : 0 < k)
    {a b : V} (ha : a ∈ U) (hb : b ∈ U) :
    Measure.map (Equiv.finsetCongr (Equiv.swap a b)) (completionGiven U k {a}) =
      completionGiven U k {b} := by
  classical
  let e := Equiv.swap a b
  let f := Equiv.finsetCongr e
  have hU : U.map e.toEmbedding = U := by
    ext i
    rw [Finset.mem_map_equiv]
    change e.symm i ∈ U ↔ _
    by_cases h₁ : i = a
    · subst i
      simp [e,ha,hb]
    · by_cases h₂ : i = b
      · subst i
        simp [e,ha,hb]
      · simp [e, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  apply Measure.ext_of_singleton
  intro S
  change (Measure.map f (completionGiven U k {a})) {S} = _
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton S)]
  have he : f ⁻¹' {S} = {f.symm S} := by ext x; simp [Equiv.eq_symm_apply]
  rw [he, firstDraw_conditional_point U hk₀ ha, firstDraw_conditional_point U hk₀ hb]
  have hf : f.symm S = S.map e.toEmbedding := by simp [f, e, Equiv.finsetCongr_symm]
  have hm : f.symm S ∈ U.powersetCard k ↔ S ∈ U.powersetCard k := by
    rw [hf, Finset.mem_powersetCard, Finset.mem_powersetCard, Finset.card_map]
    have hsub : S.map e.toEmbedding ⊆ U ↔ S ⊆ U := by
      calc
        _ ↔ S.map e.toEmbedding ⊆ U.map e.toEmbedding := by rw [hU]
        _ ↔ _ := Finset.map_subset_map
    rw [hsub]
  have hmem : a ∈ f.symm S ↔ b ∈ S := by
    rw [hf, Finset.mem_map_equiv]
    simp [e]
  simp [hm,hmem]

open Lean in
run_cmd do
  for decl in #[``sampleByFirstDraw, ``sampleByFirstDraw_probability, ``sampleByFirstDraw_eq,
      ``completionSample_integral_firstDraw, ``completionGiven_swap] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
