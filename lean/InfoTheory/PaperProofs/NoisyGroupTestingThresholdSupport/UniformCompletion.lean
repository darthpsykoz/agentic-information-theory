import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Moments.Variance
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! The without-replacement conditional sampling law in the uniform completion. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

/-- Count the fixed-size samples containing a prescribed subset. -/
theorem card_sample_contains {V : Type*} [DecidableEq V] (s a : Finset V) (m : ℕ)
    (ha : a ⊆ s) (ham : a.card ≤ m) :
    ((s.powersetCard m).filter fun t => a ⊆ t).card =
      (s.card-a.card).choose (m-a.card) := by
  rw [← Finset.card_sdiff_of_subset ha, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun t _ => t \ a) ?_ ?_ ?_
  · intro t ht
    obtain ⟨hT, hA⟩ := Finset.mem_filter.mp ht
    obtain ⟨hs, hcard⟩ := Finset.mem_powersetCard.mp hT
    apply Finset.mem_powersetCard.mpr
    refine ⟨fun x hx => ?_, by rw [Finset.card_sdiff_of_subset hA, hcard]⟩
    obtain ⟨hxt, hxa⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hs hxt, hxa⟩
  · intro t ht u hu h
    have ht₁ := (Finset.mem_filter.mp ht).2
    have hu₁ := (Finset.mem_filter.mp hu).2
    rw [← Finset.sdiff_union_of_subset ht₁, ← Finset.sdiff_union_of_subset hu₁, h]
  · intro u hu
    obtain ⟨hus, hcard⟩ := Finset.mem_powersetCard.mp hu
    have hd : Disjoint u a := Finset.disjoint_left.mpr
      (fun x hx => (Finset.mem_sdiff.mp (hus hx)).2)
    have hUs : u ∪ a ⊆ s := Finset.union_subset
      (fun x hx => (Finset.mem_sdiff.mp (hus hx)).1) ha
    have hUcard : (u ∪ a).card = m := by
      rw [Finset.card_union_of_disjoint hd, hcard, Nat.sub_add_cancel ham]
    exact ⟨u ∪ a, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hUs, hUcard⟩, Finset.subset_union_right⟩,
      Finset.union_sdiff_cancel_right hd⟩

section

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Uniform sampling of a fixed number of sites without replacement. -/
noncomputable def completionSample (s : Finset V) (m : ℕ) : Measure (Finset V) :=
  Measure.uniformOfFinset (s.powersetCard m)

theorem completionSample_probability (s : Finset V) {m : ℕ} (hm : m ≤ s.card) :
    IsProbabilityMeasure (completionSample s m) := by
  refine ⟨?_⟩
  classical
  rw [completionSample, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self
    (by simpa [Finset.card_powersetCard] using (Nat.choose_pos hm).ne')
    (ENNReal.natCast_ne_top _)

/-- Exact probability that the sampled subset contains a prescribed subset
of the available population. -/
theorem completionSample_contains (s a : Finset V) {m : ℕ} (hm : m ≤ s.card) (ha : a ⊆ s) :
    (completionSample s m).real {t | a ⊆ t} =
      (m.choose a.card : ℝ) / (s.card.choose a.card : ℝ) := by
  classical
  rw [measureReal_def, completionSample, Measure.uniformOfFinset_apply, ENNReal.toReal_div]
  simp only [Set.mem_setOf_eq, ENNReal.toReal_natCast, Finset.card_powersetCard]
  by_cases h : a.card ≤ m
  · rw [card_sample_contains s a m ha h]
    have hsm : (s.card.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
    have hsa : (s.card.choose a.card : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Finset.card_le_card ha)).ne'
    have hnat := Nat.choose_mul (n := s.card) h
    apply (div_eq_div_iff hsm hsa).mpr
    exact_mod_cast (mul_comm _ _).trans (hnat.symm.trans (mul_comm _ _))
  · have hz : (s.powersetCard m).filter (fun t => a ⊆ t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨ht, ha'⟩ := Finset.mem_filter.mp ht
      exact h ((Finset.card_le_card ha').trans_eq (Finset.mem_powersetCard.mp ht).2)
    simp [hz, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

theorem completionSample_single (s : Finset V) (i : V) {m : ℕ}
    (hm : m ≤ s.card) (hi : i ∈ s) :
    (completionSample s m).real {t | i ∈ t} = (m : ℝ) / s.card := by
  have ha : ({i} : Finset V) ⊆ s := Finset.singleton_subset_iff.mpr hi
  simpa using completionSample_contains s {i} hm ha

private theorem chooseTwo_real (n : ℕ) :
    (2 : ℝ)*(n.choose 2 : ℝ) = (n : ℝ)*(n-1) := by
  by_cases h : n = 0
  · simp [h]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero h
  calc
    _ = (n.descFactorial 2 : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n 2).symm
    _ = _ := by
      rw [show n.descFactorial 2 = (n-1)*n by rw [Nat.descFactorial_succ, Nat.descFactorial_one],
        Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one, mul_comm]

/-- Pair inclusion probability for the actual without-replacement law. -/
theorem completionSample_pair (s : Finset V) {i j : V} {m : ℕ}
    (hm : m ≤ s.card) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    (completionSample s m).real {t | i ∈ t ∧ j ∈ t} =
      (m : ℝ)*(m-1) / ((s.card : ℝ)*(s.card-1)) := by
  let a : Finset V := {i,j}
  have ha : a ⊆ s := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  have ha2 : a.card = 2 := by simp [a, hij]
  have hs2 : 2 ≤ s.card := ha2 ▸ Finset.card_le_card ha
  have hs2' : (2 : ℝ) ≤ s.card := by exact_mod_cast hs2
  have hSet : {t : Finset V | i ∈ t ∧ j ∈ t} = {t | a ⊆ t} := by
    ext t
    simp only [a, mem_setOf_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  rw [hSet, completionSample_contains s a hm ha, ha2, ← chooseTwo_real, ← chooseTwo_real]
  have hpos : (0 : ℝ) < s.card.choose 2 := by exact_mod_cast Nat.choose_pos hs2
  field_simp

/-- The indicator that an item is included in the sampled subset. -/
def completionIndicator (i : V) (T : Finset V) : ℝ :=
  if i ∈ T then 1 else 0

private theorem completionIndicator_mean (μ : Measure (Finset V)) (i : V) :
    (∫ T, completionIndicator i T ∂μ) = μ.real {T | i ∈ T} := by
  have h : completionIndicator i = ({T : Finset V | i ∈ T} : Set (Finset V)).indicator 1 := by
    funext T
    by_cases hi : i ∈ T <;> simp [completionIndicator, hi, Set.indicator]
  rw [h]
  exact integral_indicator_one (Set.to_countable _).measurableSet

private theorem completionIndicator_memLp (μ : Measure (Finset V)) [IsFiniteMeasure μ] (i : V) :
    MemLp (completionIndicator i) 2 μ := by
  apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro T
  unfold completionIndicator
  split_ifs <;> norm_num

/-- Exact off-diagonal covariance for inclusion indicators under sampling
without replacement. -/
theorem completionSample_covariance (s : Finset V) {i j : V} {m : ℕ}
    (hm : m ≤ s.card) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    covariance (completionIndicator i) (completionIndicator j) (completionSample s m) =
      -(m : ℝ)*((s.card : ℝ)-m) / ((s.card : ℝ)^2*(s.card-1)) := by
  let μ := completionSample s m
  letI : IsProbabilityMeasure μ := completionSample_probability s hm
  have hproduct : completionIndicator i * completionIndicator j =
      ({T : Finset V | i ∈ T ∧ j ∈ T} : Set (Finset V)).indicator 1 := by
    funext T
    by_cases hiT : i ∈ T <;> by_cases hjT : j ∈ T <;>
      simp [completionIndicator, hiT, hjT, Set.indicator]
  change covariance (completionIndicator i) (completionIndicator j) μ = _
  rw [covariance_eq_sub (completionIndicator_memLp μ i) (completionIndicator_memLp μ j),
    hproduct, integral_indicator_one (Set.to_countable _).measurableSet,
    completionIndicator_mean, completionIndicator_mean]
  change (completionSample s m).real {T | i ∈ T ∧ j ∈ T} -
      (completionSample s m).real {T | i ∈ T} * (completionSample s m).real {T | j ∈ T} = _
  rw [completionSample_pair s hm hi hj hij, completionSample_single s i hm hi,
    completionSample_single s j hm hj]
  have hs2 : 2 ≤ s.card := by
    have ha : ({i,j} : Finset V) ⊆ s := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
    simpa [hij] using Finset.card_le_card ha
  have hs2' : (2 : ℝ) ≤ s.card := by exact_mod_cast hs2
  have h0 : (s.card : ℝ) ≠ 0 := by linarith
  have h1 : (s.card : ℝ)-1 ≠ 0 := by linarith
  field_simp [h0, h1]
  ring

/-- The conditional mean of the sampled weight and its variance upper bound
for weights in the unit interval. -/
theorem completionSample_weight_stats (s : Finset V) {m : ℕ} (hm : m ≤ s.card)
    (w : V → ℝ) (hw : ∀ i ∈ s, w i ∈ Icc (0 : ℝ) 1) :
    let μ := completionSample s m
    let W := fun T => ∑ i ∈ s, w i * completionIndicator i T
    (∫ T, W T ∂μ) = ((m : ℝ)/s.card) * ∑ i ∈ s, w i ∧
      variance W μ ≤ ∫ T, W T ∂μ := by
  dsimp only
  classical
  let μ := completionSample s m
  letI : IsProbabilityMeasure μ := completionSample_probability s hm
  let X (i : V) (T : Finset V) := w i * completionIndicator i T
  let W (T : Finset V) := ∑ i ∈ s, X i T
  let a : ℝ := (m : ℝ)/s.card
  have ha : 0 ≤ a := by positivity
  have hX (i : V) : MemLp (X i) 2 μ := (completionIndicator_memLp μ i).const_mul (w i)
  have hmean : ∫ T, W T ∂μ = a * ∑ i ∈ s, w i := by
    rw [show (∫ T, W T ∂μ) = ∑ i ∈ s, ∫ T, X i T ∂μ from
      integral_finsetSum s fun _ _ => Integrable.of_finite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    change (∫ T, w i * completionIndicator i T ∂μ) = a*w i
    rw [integral_const_mul, completionIndicator_mean,
      show μ.real {T | i ∈ T} = a from completionSample_single s i hm hi, mul_comm]
  refine ⟨hmean, ?_⟩
  rw [hmean, variance_fun_sum' (fun i _ => hX i), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hrest (j : V) (hj : j ∈ s.erase i) : covariance (X i) (X j) μ ≤ 0 := by
    obtain ⟨hji, hj'⟩ := Finset.mem_erase.mp hj
    unfold X
    rw [covariance_const_mul_left, covariance_const_mul_right,
      show covariance (completionIndicator i) (completionIndicator j) μ =
        -(m : ℝ)*((s.card : ℝ)-m)/((s.card : ℝ)^2*(s.card-1)) from
        completionSample_covariance s hm hi hj' hji.symm]
    refine mul_nonpos_of_nonneg_of_nonpos (hw i hi).1
      (mul_nonpos_of_nonneg_of_nonpos (hw j hj').1 ?_)
    have hs1 : (1 : ℝ) ≤ s.card := by exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
        (sub_nonneg.mpr (by exact_mod_cast hm))) (by positivity)
  rw [← Finset.sum_erase_add _ _ hi]
  apply (add_le_of_nonpos_left (Finset.sum_nonpos hrest)).trans
  rw [covariance_self (hX i).aemeasurable]
  unfold X
  rw [variance_const_mul]
  have hind :
      (fun T => (completionIndicator i T)^2) = completionIndicator i := by
    funext T
    by_cases h : i ∈ T <;> simp [completionIndicator, h]
  have hvar : variance (completionIndicator i) μ ≤ a := by
    have h := variance_le_expectation_sq (completionIndicator_memLp μ i).aestronglyMeasurable
    simpa only [Pi.pow_apply, hind, completionIndicator_mean,
      show μ.real {T | i ∈ T} = a from completionSample_single s i hm hi] using h
  calc
    _ ≤ (w i)^2*a := mul_le_mul_of_nonneg_left hvar (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_comm a]
      apply mul_le_mul_of_nonneg_right _ ha
      nlinarith [mul_nonneg (hw i hi).1 (sub_nonneg.mpr (hw i hi).2)]

end

open Lean in
run_cmd do
  for decl in #[``card_sample_contains, ``completionSample, ``completionSample_probability, ``completionSample_contains,
      ``completionSample_single, ``completionSample_pair, ``completionIndicator,
      ``completionSample_covariance, ``completionSample_weight_stats] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
