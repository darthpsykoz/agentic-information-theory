import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PoissonPrefixCounts

/-! The converse channel uniformly shuffles an actual histogram and keeps a fixed prefix. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

open InfoTheory.PaperProofs.RenewalCtwRedundancy (histogram_prod)

private def entropyCountFibre {A : Type*} [Fintype A] [DecidableEq A] (k : ℕ) (v : A → ℕ) :
    Finset (Fin k → A) := Finset.univ.filter (fun z => entropyWordCounts z = v)

private noncomputable def entropyFibrePrefixAverage {A : Type*} [Fintype A] [DecidableEq A]
    {n k : ℕ} (h : n ≤ k) (v : A → ℕ) (f : (Fin n → A) → ℝ) : ℝ :=
  (∑ z ∈ entropyCountFibre k v, f (entropyWordPrefix h z))/ (entropyCountFibre k v).card

/-- The expected value of a test after a uniform shuffle of the multiset and
retention of the first `n` symbols. On count deficit, the channel returns the fixed word. -/
noncomputable def entropyShufflePrefixExpectation {A : Type*} [Fintype A] [DecidableEq A]
    {n : ℕ} (defaultWord : Fin n → A) (v : A → ℕ) (f : (Fin n → A) → ℝ) : ℝ :=
  if h : n ≤ ∑ a, v a then entropyFibrePrefixAverage h v f else f defaultWord

private theorem entropyShufflePrefixExpectation_eq_of_total {A : Type*} [Fintype A] [DecidableEq A]
    {n k : ℕ} (h : n ≤ k) (defaultWord : Fin n → A) (v : A → ℕ) (hv : ∑ a, v a = k)
    (f : (Fin n → A) → ℝ) :
    entropyShufflePrefixExpectation defaultWord v f = entropyFibrePrefixAverage h v f := by
  subst k
  rw [entropyShufflePrefixExpectation, dif_pos h]

private theorem entropyShufflePrefixExpectation_abs_le {A : Type*} [Fintype A] [DecidableEq A]
    {n : ℕ} (defaultWord : Fin n → A) (v : A → ℕ) (f : (Fin n → A) → ℝ) {C : ℝ}
    (hC : ∀ z, |f z| ≤ C) : |entropyShufflePrefixExpectation defaultWord v f| ≤ C := by
  unfold entropyShufflePrefixExpectation
  split
  · rename_i h
    unfold entropyFibrePrefixAverage
    by_cases h0 : (entropyCountFibre (∑ a, v a) v).card = 0
    · simpa [h0] using (abs_nonneg (f defaultWord)).trans (hC defaultWord)
    · have hc0 : (0 : ℝ) ≤ (entropyCountFibre (∑ a, v a) v).card := Nat.cast_nonneg _
      rw [abs_div, abs_of_nonneg hc0]
      apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))).mpr
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      calc
        _ ≤ ∑ z ∈ entropyCountFibre (∑ a, v a) v, C := Finset.sum_le_sum fun z _ => hC _
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · exact hC _

/-- A test with values in the unit interval keeps that range after shuffling. -/
theorem entropyShufflePrefixExpectation_mem_Icc {A : Type*} [Fintype A] [DecidableEq A]
    {n : ℕ} (defaultWord : Fin n → A) (v : A → ℕ) (f : (Fin n → A) → ℝ)
    (hf : ∀ z, f z ∈ Icc 0 1) : entropyShufflePrefixExpectation defaultWord v f ∈ Icc 0 1 := by
  have hnonneg : 0 ≤ entropyShufflePrefixExpectation defaultWord v f := by
    unfold entropyShufflePrefixExpectation
    split
    · unfold entropyFibrePrefixAverage
      exact div_nonneg (Finset.sum_nonneg fun z _ => (hf _).1) (Nat.cast_nonneg _)
    · exact (hf _).1
  refine ⟨hnonneg, ?_⟩
  have habs := entropyShufflePrefixExpectation_abs_le defaultWord v f
    (fun z => (abs_of_nonneg (hf z).1).trans_le (hf z).2)
  simpa only [abs_of_nonneg hnonneg] using habs

private theorem entropyWord_atom_from_counts {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : A → ℝ≥0) (hp : ∑ a, p a = 1)
    {k : ℕ} (z : Fin k → A) :
    (entropyIidWordMeasure (entropyAlphabetMeasure p hp) k).real {z} =
      ∏ a, (p a : ℝ)^(entropyWordCounts z a) := by
  rw [measureReal_def, entropyIidWordMeasure, Measure.pi_singleton, ENNReal.toReal_prod]
  unfold entropyAlphabetMeasure
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.ofFintype_apply,
    ENNReal.coe_toReal]
  exact (histogram_prod z (fun a => (p a : ℝ))).symm

/-- Conditional on the total count, a shuffle followed by prefix selection
has exactly the fixed-size i.i.d. word law whenever the count is sufficient. -/
theorem entropyShufflePrefix_iid_integral {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : A → ℝ≥0) (hp : ∑ a, p a = 1)
    {n k : ℕ} (h : n ≤ k) (defaultWord : Fin n → A) (f : (Fin n → A) → ℝ) :
    (∫ z : Fin k → A, entropyShufflePrefixExpectation defaultWord (entropyWordCounts z) f
      ∂entropyIidWordMeasure (entropyAlphabetMeasure p hp) k) =
    (∫ z : Fin n → A, f z ∂entropyIidWordMeasure (entropyAlphabetMeasure p hp) n) := by
  let F (z : Fin k → A) := f (entropyWordPrefix h z)
  let G (z : Fin k → A) := entropyShufflePrefixExpectation defaultWord (entropyWordCounts z) f
  let μ := entropyIidWordMeasure (entropyAlphabetMeasure p hp) k
  let ν := entropyIidWordMeasure (entropyAlphabetMeasure p hp) n
  have hm := entropyWordPrefix_measurePreserving (entropyAlphabetMeasure p hp) h
  have hmap : (∫ z, F z ∂μ) = ∫ z, f z ∂ν := by
    change MeasurePreserving (entropyWordPrefix h) μ ν at hm
    rw [← hm.map_eq]
    exact (integral_map hm.measurable.aemeasurable (measurable_of_finite f).aestronglyMeasurable).symm
  refine (show (∫ z, G z ∂μ) = ∫ z, F z ∂μ from ?_).trans hmap
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  let s : Finset (A → ℕ) := Finset.univ.image (entropyWordCounts : (Fin k → A) → A → ℕ)
  have hmaps (z : Fin k → A) (_ : z ∈ Finset.univ) : entropyWordCounts z ∈ s :=
    Finset.mem_image_of_mem _ (Finset.mem_univ z)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun z => μ.real {z} * G z),
    ← Finset.sum_fiberwise_of_maps_to hmaps (fun z => μ.real {z} * F z)]
  apply Finset.sum_congr rfl
  intro v hv
  let B := entropyCountFibre k v
  let a := ∏ i, (p i : ℝ)^v i
  obtain ⟨z,hz,hzv⟩ := Finset.mem_image.mp hv
  have htot : ∑ i, v i = k := hzv ▸ entropyWordCounts_sum z
  have hB : B.Nonempty := ⟨z,Finset.mem_filter.mpr ⟨hz,hzv⟩⟩
  have hAtom (w : Fin k → A) (hw : w ∈ B) : μ.real {w} = a := by
    change (entropyIidWordMeasure (entropyAlphabetMeasure p hp) k).real {w} = a
    rw [entropyWord_atom_from_counts p hp]
    change w ∈ Finset.univ.filter (fun z : Fin k → A => entropyWordCounts z = v) at hw
    rw [(Finset.mem_filter.mp hw).2]
  have hG (w : Fin k → A) (hw : w ∈ B) : G w = (∑ u ∈ B, F u)/B.card := by
    change w ∈ Finset.univ.filter (fun z : Fin k → A => entropyWordCounts z = v) at hw
    unfold G
    rw [(Finset.mem_filter.mp hw).2, entropyShufflePrefixExpectation_eq_of_total h _ _ htot]
    rfl
  change (∑ w ∈ B, μ.real {w} * G w) = ∑ w ∈ B, μ.real {w} * F w
  calc
    _ = ∑ w ∈ B, a * ((∑ u ∈ B, F u)/B.card) :=
      Finset.sum_congr rfl (fun w hw => by rw [hAtom w hw,hG w hw])
    _ = ∑ w ∈ B, a * F w := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp [(Nat.cast_pos.mpr (Finset.card_pos.mpr hB) : 0 < (B.card : ℝ)).ne']
    _ = _ := Finset.sum_congr rfl (fun w hw => by rw [hAtom w hw])

/-- The full count-to-fixed-word channel for actual Poisson counts exactly
mixes the desired i.i.d. word law with the fixed fallback word. -/
theorem entropyShufflePrefix_productPoisson_integral {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : A → ℝ≥0) (hp : ∑ a, p a = 1)
    (m : ℝ≥0) {n : ℕ} (defaultWord : Fin n → A) (f : (Fin n → A) → ℝ) :
    (∫ v, entropyShufflePrefixExpectation defaultWord v f ∂Measure.pi (fun a => poissonMeasure (m*p a))) =
      (poissonMeasure m).real (Ici n) * (∫ z, f z ∂entropyIidWordMeasure (entropyAlphabetMeasure p hp) n) +
      (poissonMeasure m).real (Iio n) * f defaultWord := by
  let g (v : A → ℕ) := entropyShufflePrefixExpectation defaultWord v f
  let P := entropyAlphabetMeasure p hp
  let D := ∫ z, f z ∂entropyIidWordMeasure P n
  let C := ∑ z : Fin n → A, |f z|
  have hC (z : Fin n → A) : |f z| ≤ C :=
    Finset.single_le_sum (fun w _ => abs_nonneg (f w)) (Finset.mem_univ z)
  have hg (v : A → ℕ) : |g v| ≤ C := entropyShufflePrefixExpectation_abs_le _ _ _ hC
  rw [← entropyPoissonClock_histogram_integral p hp m g hg]
  have hsplit (k : ℕ) : (∫ z, g (entropyWordCounts z) ∂entropyIidWordMeasure P k) =
      (Ici n).indicator (fun _ => D) k + (Iio n).indicator (fun _ => f defaultWord) k := by
    by_cases h : n ≤ k
    · rw [Set.indicator_of_mem (show k ∈ Ici n from h), Set.indicator_of_notMem (show k ∉ Iio n from not_lt.mpr h), add_zero]
      exact entropyShufflePrefix_iid_integral p hp h defaultWord f
    · rw [Set.indicator_of_notMem (show k ∉ Ici n from h), Set.indicator_of_mem (show k ∈ Iio n from lt_of_not_ge h), zero_add]
      have he (z : Fin k → A) : g (entropyWordCounts z) = f defaultWord := by
        unfold g entropyShufflePrefixExpectation
        have hz : ¬ n ≤ ∑ a, entropyWordCounts z a := by rw [entropyWordCounts_sum]; exact h
        rw [dite_eq_right hz]
      simp_rw [he]
      rw [integral_const, probReal_univ, one_smul]
  change (∫ k, ∫ z, g (entropyWordCounts z) ∂entropyIidWordMeasure P k ∂poissonMeasure m) =
    (poissonMeasure m).real (Ici n) * D + (poissonMeasure m).real (Iio n) * f defaultWord
  simp_rw [hsplit]
  have hI : MeasurableSet (Ici n) := measurableSet_Ici
  have hJ : MeasurableSet (Iio n) := measurableSet_Iio
  rw [integral_add ((integrable_const D).indicator hI) ((integrable_const (f defaultWord)).indicator hJ),
    integral_indicator_const D hI, integral_indicator_const _ hJ, smul_eq_mul, smul_eq_mul]

run_cmd do
  for declaration in #[``entropyShufflePrefixExpectation, ``entropyShufflePrefixExpectation_mem_Icc,
      ``entropyShufflePrefix_iid_integral,
      ``entropyShufflePrefix_productPoisson_integral] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
