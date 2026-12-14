import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.UniformCompletion
import Mathlib.Data.Nat.Choose.Sum

/-! Exact uniform marginal for Bernoulli background followed by uniform completion. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- When the background fits, choose a uniform completion containing it.
When it does not, sample a uniform subset independently of the background. -/
noncomputable def completionGiven (U : Finset V) (k : ℕ) (A : Finset V) :
    Measure (Finset V) :=
  if A ⊆ U ∧ A.card ≤ k then
    Measure.uniformOfFinset ((U.powersetCard k).filter fun S => A ⊆ S)
  else completionSample U k

private theorem uniformFinset_probability {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (s : Finset X) (hs : 0 < s.card) :
    IsProbabilityMeasure (Measure.uniformOfFinset s) := by
  classical
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by exact_mod_cast hs.ne') (ENNReal.natCast_ne_top _)

theorem completionGiven_probability (U : Finset V) {k : ℕ} (hk : k ≤ U.card)
    (A : Finset V) : IsProbabilityMeasure (completionGiven U k A) := by
  unfold completionGiven
  split_ifs with h
  · apply uniformFinset_probability
    rw [card_sample_contains U A k h.1 h.2]
    exact Nat.choose_pos (Nat.sub_le_sub_right hk _)
  · exact completionSample_probability U hk

/-- Conditional sampling is precisely sampling the remaining sites without
replacement and adjoining them to the given background. -/
theorem completionGiven_eq_map (U A : Finset V) {k : ℕ} (hAU : A ⊆ U)
    (hAk : A.card ≤ k) :
    completionGiven U k A =
      Measure.map (fun S : Finset V => S ∪ A) (completionSample (U \ A) (k-A.card)) := by
  classical
  apply Measure.ext_of_singleton
  intro S
  rw [completionGiven, if_pos ⟨hAU,hAk⟩, Measure.uniformOfFinset_apply_singleton,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton S),
    completionSample, Measure.uniformOfFinset_apply]
  let B := (U.powersetCard k).filter fun T => A ⊆ T
  let R := (U \ A).powersetCard (k-A.card)
  have hcard : B.card = R.card := by
    simp only [B, R, card_sample_contains U A k hAU hAk, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset hAU]
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  have hforward (T : Finset V) (hT : T ∈ R) : T ∪ A ∈ B := by
    obtain ⟨hTs,hTc⟩ := Finset.mem_powersetCard.mp hT
    have hd : Disjoint T A := Finset.disjoint_left.mpr
      (fun x hx => (Finset.mem_sdiff.mp (hTs hx)).2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.union_subset (fun x hx => (Finset.mem_sdiff.mp (hTs hx)).1) hAU,
        by rw [Finset.card_union_of_disjoint hd, hTc, Nat.sub_add_cancel hAk]⟩,
      Finset.subset_union_right⟩
  by_cases hS : S ∈ B
  · have hAS := (Finset.mem_filter.mp hS).2
    obtain ⟨hSU,hSc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1
    have hfilter : R.filter (fun T => T ∪ A = S) = {S \ A} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hT,rfl⟩
        exact (Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr
          (fun x hx => (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hT).1 hx)).2))).symm
      · rintro rfl
        exact ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset_sdiff_left A hSU,
            by rw [Finset.card_sdiff_of_subset hAS, hSc]⟩,
          Finset.sdiff_union_of_subset hAS⟩
    rw [if_pos hS]
    simpa [B, R, hfilter, one_div] using congrArg (fun q : ℕ => (q : ℝ≥0∞)⁻¹) hcard
  · have hfilter : R.filter (fun T => T ∪ A = S) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro T hT
      obtain ⟨hTr, rfl⟩ := Finset.mem_filter.mp hT
      exact hS (hforward T hTr)
    rw [if_neg hS]
    have hh : ((U \ A).powersetCard (k-A.card)).filter (fun T => T ∪ A = S) = ∅ := hfilter
    simp [hh]

private noncomputable def backgroundCardMass (N : ℕ) (ρ : ℝ) (a : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (ρ^a * (1-ρ)^(N-a))

private theorem backgroundCardMass_sum (U : Finset V) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    (∑ A ∈ U.powerset, backgroundCardMass U.card ρ A.card) = 1 := by
  unfold backgroundCardMass
  rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ => mul_nonneg (pow_nonneg hρ.1 _)
    (pow_nonneg (sub_nonneg.mpr hρ.2) _))]
  rw [Finset.sum_powerset_apply_card (fun a => ρ^a * (1-ρ)^(U.card-a))]
  simp only [nsmul_eq_mul, mul_comm (↑(_ : ℕ) : ℝ)]
  rw [← add_pow, show ρ+(1-ρ) = 1 by ring, one_pow, ENNReal.ofReal_one]

/-- The law of the completed subset, integrating out the independent Bernoulli
background on the finite population. -/
noncomputable def completedMarginal (U : Finset V) (k : ℕ) (ρ : ℝ) : Measure (Finset V) :=
  ∑ A ∈ U.powerset, backgroundCardMass U.card ρ A.card • completionGiven U k A

theorem completedMarginal_probability (U : Finset V) {k : ℕ} (hk : k ≤ U.card)
    {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) : IsProbabilityMeasure (completedMarginal U k ρ) := by
  refine ⟨?_⟩
  rw [completedMarginal, sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  calc
    _ = ∑ A ∈ U.powerset, backgroundCardMass U.card ρ A.card := by
      apply Finset.sum_congr rfl
      intro A _
      letI := completionGiven_probability U hk A
      rw [measure_univ, mul_one]
    _ = 1 := backgroundCardMass_sum U hρ

private theorem completionGiven_point (U A S : Finset V) (k : ℕ) (hAU : A ⊆ U) :
    completionGiven U k A {S} =
      if S ∈ U.powersetCard k then
        if A.card ≤ k then
          if A ⊆ S then ((U.card-A.card).choose (k-A.card) : ℝ≥0∞)⁻¹ else 0
        else (U.card.choose k : ℝ≥0∞)⁻¹
      else 0 := by
  by_cases hAk : A.card ≤ k
  · rw [completionGiven, if_pos ⟨hAU,hAk⟩, Measure.uniformOfFinset_apply_singleton,
      card_sample_contains U A k hAU hAk]
    by_cases hS : S ∈ U.powersetCard k <;> simp [hS, hAk]
  · rw [completionGiven, if_neg (fun h => hAk h.2), completionSample,
      Measure.uniformOfFinset_apply_singleton, Finset.card_powersetCard]
    simp [hAk]

private theorem completedMarginal_point_const (U : Finset V) (k : ℕ) (ρ : ℝ) :
    ∃ c : ℝ≥0∞, ∀ S : Finset V,
      completedMarginal U k ρ {S} = if S ∈ U.powersetCard k then c else 0 := by
  let goodMass (a : ℕ) := backgroundCardMass U.card ρ a *
    ((U.card-a).choose (k-a) : ℝ≥0∞)⁻¹
  let overflow := ∑ A ∈ U.powerset, if k < A.card then
    backgroundCardMass U.card ρ A.card * (U.card.choose k : ℝ≥0∞)⁻¹ else 0
  refine ⟨(∑ a ∈ Finset.range (k+1), k.choose a • goodMass a) + overflow, ?_⟩
  intro S
  rw [completedMarginal, sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  by_cases hS : S ∈ U.powersetCard k
  · rw [if_pos hS]
    obtain ⟨hSU,hSc⟩ := Finset.mem_powersetCard.mp hS
    have hsums (A : Finset V) (hA : A ∈ U.powerset) :
        backgroundCardMass U.card ρ A.card * completionGiven U k A {S} =
          (if A ⊆ S then goodMass A.card else 0) +
          (if k < A.card then backgroundCardMass U.card ρ A.card *
            (U.card.choose k : ℝ≥0∞)⁻¹ else 0) := by
      rw [completionGiven_point U A S k (Finset.mem_powerset.mp hA), if_pos hS]
      by_cases hAk : A.card ≤ k
      · by_cases hAS : A ⊆ S <;> simp [hAk, hAS, goodMass, Nat.not_lt.mpr hAk]
      · have hnAS : ¬ A ⊆ S := fun h => hAk ((Finset.card_le_card h).trans_eq hSc)
        simp [hAk, hnAS, Nat.lt_of_not_ge hAk]
    rw [Finset.sum_congr rfl hsums, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_filter]
    have hf : U.powerset.filter (fun A => A ⊆ S) = S.powerset := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans hSU,h⟩⟩
    rw [hf, Finset.sum_powerset_apply_card, hSc]
  · rw [if_neg hS]
    apply Finset.sum_eq_zero
    intro A hA
    rw [completionGiven_point U A S k (Finset.mem_powerset.mp hA), if_neg hS, mul_zero]

/-- The Bernoulli background and the paper's completion rule give the exact
uniform law on k-subsets, including the overflow branch. -/
theorem completedMarginal_uniform (U : Finset V) {k : ℕ} (hk : k ≤ U.card)
    {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    completedMarginal U k ρ = completionSample U k := by
  classical
  let μ := completedMarginal U k ρ
  let B := U.powersetCard k
  obtain ⟨c,hc⟩ := completedMarginal_point_const U k ρ
  letI := completedMarginal_probability U hk hρ
  have hout : μ (B : Set (Finset V))ᶜ = 0 := by
    rw [← Finset.coe_compl, ← sum_measure_singleton]
    apply Finset.sum_eq_zero
    intro T hT
    exact (hc T).trans (if_neg (Finset.mem_compl.mp hT))
  have htotal : μ B = 1 := by
    have h := prob_add_prob_compl (μ := μ) (Set.to_countable (B : Set (Finset V))).measurableSet
    simpa only [hout, add_zero] using h
  have hnorm : (B.card : ℝ≥0∞) * c = 1 := by
    rw [← htotal, ← sum_measure_singleton]
    have hsum : (∑ T ∈ B, μ {T}) = ∑ _T ∈ B, c := by
      exact Finset.sum_congr rfl fun T hT => (hc T).trans (if_pos hT)
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
  have hpos : 0 < B.card := by simpa [B, Finset.card_powersetCard] using Nat.choose_pos hk
  have hne : (B.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
  have hc' : c = (B.card : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_left_inj hne (ENNReal.natCast_ne_top _), mul_comm c, hnorm,
      ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _)]
  apply Measure.ext_of_singleton
  intro S
  rw [hc S, hc', completionSample, Measure.uniformOfFinset_apply_singleton]
  split_ifs <;> rfl

open Lean in
run_cmd do
  for decl in #[``completionGiven, ``completionGiven_probability, ``completionGiven_eq_map,
      ``completedMarginal, ``completedMarginal_probability, ``completedMarginal_uniform] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
