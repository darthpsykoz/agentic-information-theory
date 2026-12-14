import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.Poissonization
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! Exact normalization at the boundary of the envelope class and the regret saddle point. -/

open Filter MeasureTheory InformationTheory ProbabilityTheory Set
open scoped Topology
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.EnvelopeUniversalRedundancy

/-- Source laws dominated coordinatewise by the envelope. The Lean alphabet index
`k : ℕ` represents symbol `k + 1` in the manuscript. -/
def envelopeClass (f : ℕ → ℝ≥0∞) : Set (PMF ℕ) :=
  {P | ∀ k, P k ≤ f k}

/-- The i.i.d. source measure on words of length `n`. -/
noncomputable def wordMeasure (n : ℕ) (P : PMF ℕ) : Measure (Fin n → ℕ) :=
  Measure.pi (fun _ => P.toMeasure)

instance wordMeasure_probability (n : ℕ) (P : PMF ℕ) :
    IsProbabilityMeasure (wordMeasure n P) := by
  unfold wordMeasure
  infer_instance

/-- The probability mass of the i.i.d. source measure on words. -/
noncomputable def wordLaw (n : ℕ) (P : PMF ℕ) : PMF (Fin n → ℕ) :=
  (wordMeasure n P).toPMF

theorem wordLaw_apply (n : ℕ) (P : PMF ℕ) (x : Fin n → ℕ) :
    wordLaw n P x = ∏ i, P (x i) := by
  simp only [wordLaw, Measure.toPMF_apply, wordMeasure, Measure.pi_singleton]
  simp [PMF.toMeasure_apply_singleton P _ (measurableSet_singleton _)]

/-- The actual distribution of the count vector of an iid word. -/
noncomputable def envelopeHistogramMeasure (n : ℕ) (P : PMF ℕ) : Measure (ℕ → ℕ) :=
  (wordMeasure n P).map envelopeWordCounts

theorem wordLaw_eq_of_envelopeWordCounts_eq {n : ℕ} (P : PMF ℕ)
    {x y : Fin n → ℕ} (h : envelopeWordCounts x = envelopeWordCounts y) :
    wordLaw n P x = wordLaw n P y := by
  simp only [wordLaw_apply]
  exact wordProd_eq_of_envelopeWordCounts_eq h P

/-- The actual fixed-length histogram mass is the multinomial probability. -/
theorem envelopeHistogramMeasure_real_singleton (n : ℕ) (P : PMF ℕ)
    (A : Finset ℕ) (y : ℕ → ℕ) (hA : ∀ j ∉ A, y j = 0) (hy : ∑ j ∈ A, y j = n) :
    (envelopeHistogramMeasure n P).real {y} =
      (Nat.multinomial A y : ℝ) * ∏ j ∈ A, (P j).toReal ^ y j := by
  classical
  let F := {x : Fin n → ℕ // envelopeWordCounts x = y}
  have hcard : Nat.card F = Nat.multinomial A y := envelopeCountFiber_card A y hA hy
  letI : Finite F := Nat.finite_of_card_ne_zero (hcard ▸ (Nat.multinomial_pos A y).ne')
  letI : Fintype F := Fintype.ofFinite F
  have hunion : (fun x : Fin n → ℕ => envelopeWordCounts x) ⁻¹' {y} =
      ⋃ z : F, ({z.val} : Set (Fin n → ℕ)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
    exact ⟨fun h => ⟨⟨z, h⟩, rfl⟩, by rintro ⟨⟨_, h⟩, rfl⟩; exact h⟩
  have hdisj : Pairwise fun x z : F => Disjoint ({x.val} : Set (Fin n → ℕ)) {z.val} := by
    intro x z hxz
    simpa using (show x.val ≠ z.val from fun h => hxz (Subtype.ext h))
  unfold envelopeHistogramMeasure
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    hunion, ← measureReal_def, measureReal_iUnion_fintype hdisj (fun _ => measurableSet_singleton _)]
  have hw (x : F) : (wordMeasure n P).real {x.val} = ∏ j ∈ A, (P j).toReal ^ y j := by
    have hi (i : Fin n) : x.val i ∈ A := by
      by_contra h
      apply envelopeWordCounts_ne_zero x.val i
      rw [x.property, hA _ h]
    rw [measureReal_def, wordMeasure, Measure.pi_singleton, ENNReal.toReal_prod]
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rw [← envelopeWordCounts_prod x.val A hi (fun j => (P j).toReal), x.property]
  simp only [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  exact_mod_cast ((Nat.card_eq_fintype_card (α := F)).symm.trans hcard)

/-- For the actual iid count law, multiplying by the scalar Poisson clock mass
is exactly the corresponding point mass in the product of Poisson counts. -/
theorem poissonCountMass_eq_clock_mul_histogram (n : ℕ) (P : PMF ℕ) (t : ℝ≥0)
    (A : Finset ℕ) (y : ℕ → ℕ) (hA : ∀ j ∉ A, y j = 0) (hy : ∑ j ∈ A, y j = n) :
    (∏' j, (poissonMeasure (t * (P j).toNNReal)).real {y j}) =
      (poissonMeasure t).real {n} * (envelopeHistogramMeasure n P).real {y} := by
  rw [envelopeHistogramMeasure_real_singleton n P A y hA hy]
  have hs : HasSum (fun j => ((P j).toNNReal : ℝ)) 1 := by
    have h := ENNReal.hasSum_toReal P.tsum_coe_ne_top
    rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, P.tsum_coe, ENNReal.toReal_one] at h
    exact h
  exact poissonCountMass_eq_clock_mul_multinomial (fun j => (P j).toNNReal) hs t A y hA hy

/-- Expected minimax redundancy with the actual KL divergence in nats. -/
noncomputable def expectedRedundancy (f : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ⨅ Q : {Q : Measure (Fin n → ℕ) // IsProbabilityMeasure Q},
    ⨆ P : envelopeClass f, klDiv (wordMeasure n P.val) Q.val

/-- The Shtarkov sum over all words of length `n`. -/
noncomputable def shtarkovSum (f : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑' x : Fin n → ℕ, ⨆ P : envelopeClass f, wordLaw n P.val x

/-- Worst-case Shtarkov regret with natural logarithm. -/
noncomputable def shtarkovRegret (f : ℕ → ℝ≥0∞) (n : ℕ) : EReal :=
  ENNReal.log (shtarkovSum f n)

private theorem envelopeClass_eq_singleton {f : ℕ → ℝ≥0∞} (hf : ∑' k, f k = 1) :
    ∃ P₀ : PMF ℕ, (∀ k, P₀ k = f k) ∧ envelopeClass f = {P₀} := by
  let P₀ : PMF ℕ := ⟨f, hf ▸ CompleteLattice.summable.hasSum⟩
  have hP₀ (k : ℕ) : P₀ k = f k := rfl
  refine ⟨P₀, hP₀, ?_⟩
  ext P
  constructor
  · intro hP
    apply Set.mem_singleton_iff.mpr
    ext k
    apply le_antisymm (hP k)
    by_contra! hlt
    have hsum := ENNReal.tsum_lt_tsum P.tsum_coe_ne_top (fun j => hP j)
      (show P k < f k by simpa only [hP₀] using hlt)
    rw [P.tsum_coe, hf] at hsum
    exact (lt_irrefl 1) hsum
  · rintro rfl
    exact fun k => (hP₀ k).le

/-- Any envelope of total mass one is a singleton, and both fixed-length
redundancies vanish for every block length. -/
theorem unit_mass_envelope (f : ℕ → ℝ≥0∞) (hf : ∑' k, f k = 1) :
    ∃ P₀ : PMF ℕ, (∀ k, P₀ k = f k) ∧ envelopeClass f = {P₀} ∧
      ∀ n, expectedRedundancy f n = 0 ∧ shtarkovRegret f n = 0 := by
  obtain ⟨P₀, hm, he⟩ := envelopeClass_eq_singleton hf
  have hP₀ : P₀ ∈ envelopeClass f := by simp [he]
  have hval (P : envelopeClass f) : (P : PMF ℕ) = P₀ :=
    Set.mem_singleton_iff.mp (he ▸ P.property)
  let _ : Nonempty (envelopeClass f) := ⟨⟨P₀, hP₀⟩⟩
  refine ⟨P₀, hm, he, fun n => ⟨?_, ?_⟩⟩
  · apply le_antisymm _ zero_le
    refine (iInf_le _ ⟨wordMeasure n P₀, inferInstance⟩).trans ?_
    simp only [hval, klDiv_self, iSup_const, le_refl]
  · simp only [shtarkovRegret, shtarkovSum, hval, iSup_const, PMF.tsum_coe, ENNReal.log_one]

/-- The power-law envelope as a real-valued function, using symbol `k + 1`. -/
noncomputable def powerLaw (C α : ℝ) (k : ℕ) : ℝ :=
  C * ((k + 1 : ℕ) : ℝ) ^ (-α)

/-- Part 1 of Theorem 1, with its critical hypothesis written as the power-law sum. -/
theorem critical_powerLaw (C α : ℝ) (hC : 0 < C) (hα : 1 < α)
    (h : ∑' k, powerLaw C α k = 1) :
    let f := fun k => ENNReal.ofReal (powerLaw C α k)
    ∃ P₀ : PMF ℕ, (∀ k, P₀ k = f k) ∧ envelopeClass f = {P₀} ∧
      ∀ n, expectedRedundancy f n = 0 ∧ shtarkovRegret f n = 0 := by
  apply unit_mass_envelope
  have hs : Summable (powerLaw C α) := by
    have hp : Summable (fun k : ℕ => (k : ℝ) ^ (-α)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact ((summable_nat_add_iff 1).mpr hp).mul_left C
  have hnonneg (k : ℕ) : 0 ≤ powerLaw C α k := by unfold powerLaw; positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hs, h, ENNReal.ofReal_one]

/-- The regret saddle equation has a unique positive solution for each
positive length, whenever the exponent and leading constant are positive. -/
theorem existsUnique_regret_saddle {β A n : ℝ} (hβ : 0 < β) (hA : 0 < A) (hn : 0 < n) :
    ∃! t : ℝ, 0 < t ∧ t + β * A * t ^ β = n := by
  let F := fun t : ℝ => t + β * A * t ^ β
  have hFmono : StrictMonoOn F (Ici 0) := by
    intro x hx y _ hxy
    exact add_lt_add hxy (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy hβ) (mul_pos hβ hA))
  have hFc : Continuous F := by
    exact continuous_id.add (continuous_const.mul (Real.continuous_rpow_const hβ.le))
  have hzero : F 0 = 0 := by simp [F, Real.zero_rpow hβ.ne']
  have hleft : F 0 ≤ n := by rw [hzero]; exact hn.le
  have hright : n ≤ F n := le_add_of_nonneg_right (mul_nonneg (mul_pos hβ hA).le (by positivity))
  obtain ⟨t, ht, htF⟩ := intermediate_value_Icc hn.le hFc.continuousOn ⟨hleft, hright⟩
  have htpos : 0 < t := by
    by_contra! h'
    have ht0 := le_antisymm h' ht.1
    rw [ht0, hzero] at htF
    exact hn.ne' htF.symm
  refine ⟨t, ⟨htpos, htF⟩, ?_⟩
  intro s hs
  exact hFmono.injOn hs.1.le ht.1 (hs.2.trans htF.symm)

/-- The saddle solution is asymptotic to the block length for the exponent
range of Theorem 3. -/
theorem regret_saddle_ratio_tendsto {β A : ℝ} (hβ : β ∈ Ioo 0 1) (hA : 0 < A)
    (t : ℕ → ℝ) (ht : ∀ n : ℕ, 0 < n → 0 < t n ∧ t n + β * A * t n ^ β = n) :
    Tendsto (fun n : ℕ => t n / (n : ℝ)) atTop (𝓝 1) := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (β - 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_sub] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hβ.2)).comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ => 1 - (β * A) * (n : ℝ) ^ (β - 1)) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hpow.const_mul (β * A))
  have hbound : ∀ n : ℕ, 0 < n →
      1 - (β * A) * (n : ℝ) ^ (β - 1) ≤ t n / (n : ℝ) ∧ t n / (n : ℝ) ≤ 1 := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨htpos, hteq⟩ := ht n hn
    have hcoef := (mul_pos hβ.1 hA).le
    have htn : t n ≤ n := by linarith [mul_nonneg hcoef (Real.rpow_nonneg htpos.le β)]
    have hp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow htpos.le htn hβ.1.le) hcoef
    refine ⟨?_, (div_le_iff₀ hnpos).mpr (by simpa using htn)⟩
    calc
      _ = ((n : ℝ) - (β * A) * (n : ℝ) ^ β) / n := by
        rw [Real.rpow_sub hnpos, Real.rpow_one]
        field_simp
      _ ≤ _ := (div_le_div_iff_of_pos_right hnpos).mpr (by linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    ((eventually_gt_atTop (0 : ℕ)).mono fun n hn => (hbound n hn).1)
    ((eventually_gt_atTop (0 : ℕ)).mono fun n hn => (hbound n hn).2)

run_cmd do
  for result in #[``envelopeClass, ``wordMeasure, ``wordLaw, ``wordLaw_apply,
      ``envelopeHistogramMeasure, ``wordLaw_eq_of_envelopeWordCounts_eq,
      ``envelopeHistogramMeasure_real_singleton, ``poissonCountMass_eq_clock_mul_histogram,
      ``expectedRedundancy, ``shtarkovSum, ``shtarkovRegret, ``unit_mass_envelope,
      ``powerLaw, ``critical_powerLaw, ``existsUnique_regret_saddle,
      ``regret_saddle_ratio_tendsto] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EnvelopeUniversalRedundancy
