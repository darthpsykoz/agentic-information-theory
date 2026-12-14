import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.Poissonization
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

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

instance envelopeHistogramMeasure_probability (n : ℕ) (P : PMF ℕ) :
    IsProbabilityMeasure (envelopeHistogramMeasure n P) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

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

/-- The decision factor is the supremum of the actual Poisson likelihood
products divided coordinatewise by their capped maxima. -/
noncomputable def envelopeDecisionFactor (f : ℕ → ℝ≥0) (t : ℝ≥0) (y : ℕ → ℕ) : ℝ≥0∞ :=
  ⨆ P : envelopeClass (fun j => (f j : ℝ≥0∞)),
    ENNReal.ofReal (∏' j, (poissonMeasure (t * (P.val j).toNNReal)).real {y j} /
      (cappedPoissonMass (t * f j) (y j)).toReal)

private theorem pmf_toNNReal_hasSum_one (P : PMF ℕ) :
    HasSum (fun j => ((P j).toNNReal : ℝ)) 1 := by
  have h := ENNReal.hasSum_toReal P.tsum_coe_ne_top
  rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, P.tsum_coe, ENNReal.toReal_one] at h
  exact h

private theorem cappedCountMass_hasProd (a : ℕ → ℝ≥0)
    (ha : Summable fun j => (a j : ℝ)) (ha₀ : ∀ j, 0 < a j)
    {A : Finset ℕ} {y : ℕ → ℕ} (hA : ∀ j ∉ A, y j = 0) :
    ∃ B : ℝ, 0 < B ∧ HasProd (fun j => (cappedPoissonMass (a j) (y j)).toReal) B := by
  let r (j : ℕ) := min (y j : ℝ≥0) (a j)
  have hr : Summable fun j => (r j : ℝ) :=
    Summable.of_nonneg_of_le (fun j => (r j).property) (fun j => min_le_right _ _) ha
  refine ⟨_, ?_, poissonCountMass_hasProd r hr A y hA⟩
  apply mul_pos (Real.exp_pos _)
  refine Finset.prod_pos fun j _ => div_pos ?_ (by positivity)
  by_cases hy : y j = 0
  · simp [hy]
  · exact pow_pos (by
      change 0 < (r j : ℝ)
      exact_mod_cast (lt_min (by exact_mod_cast (Nat.pos_of_ne_zero hy)) (ha₀ j))) _

/-- The pointwise count-slice identity before summing over the count vector. -/
theorem envelopeDecisionFactor_point (f : ℕ → ℝ≥0) (t : ℝ≥0)
    (hf : Summable fun j => (f j : ℝ)) (hf₀ : ∀ j, 0 < f j) (ht : 0 < t)
    {n : ℕ} (A : Finset ℕ) (y : ℕ → ℕ) (hA : ∀ j ∉ A, y j = 0)
    (hy : ∑ j ∈ A, y j = n) :
    envelopeDecisionFactor f t y ≤ 1 ∧
      (poissonMeasure t) {n} *
        (⨆ P : envelopeClass (fun j => (f j : ℝ≥0∞)), envelopeHistogramMeasure n P.val {y}) =
      (ENNReal.ofReal (∏' j, (poissonShtarkovSum (t * f j)).toReal) *
        tiltedCountMeasure (fun j => t * f j) {y}) * envelopeDecisionFactor f t y := by
  let a (j : ℕ) := t * f j
  have ha : Summable fun j => (a j : ℝ) := by
    simpa only [a, NNReal.coe_mul] using hf.mul_left (t : ℝ)
  obtain ⟨B, hB, hBprod⟩ := cappedCountMass_hasProd a ha
    (fun j => mul_pos ht (hf₀ j)) hA
  have hmass := tiltedCountMeasure_real_singleton_mul_normalizer a ha A y hA
  rw [hBprod.tprod_eq] at hmass
  let Z := ∏' j, (poissonShtarkovSum (a j)).toReal
  have hZ := (poissonShtarkovSum_product a ha).2
  have hBmeasure : ENNReal.ofReal B = ENNReal.ofReal Z * tiltedCountMeasure a {y} := by
    change (tiltedCountMeasure a).real {y} * Z = B at hmass
    rw [← hmass, mul_comm, ENNReal.ofReal_mul hZ.le, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  let C := envelopeClass (fun j => (f j : ℝ≥0∞))
  let q (P : C) (j : ℕ) := (poissonMeasure (t * (P.val j).toNNReal)).real {y j} /
    (cappedPoissonMass (a j) (y j)).toReal
  have hq (P : C) : HasProd (q P)
      ((poissonMeasure t).real {n} * (envelopeHistogramMeasure n P.val).real {y} / B) := by
    let r (j : ℕ) := t * (P.val j).toNNReal
    have hr : Summable fun j => (r j : ℝ) := by
      simpa only [r, NNReal.coe_mul] using (pmf_toNNReal_hasSum_one P.val).summable.mul_left (t : ℝ)
    have hp := poissonCountMass_hasProd r hr A y hA
    rw [← hp.tprod_eq, poissonCountMass_eq_clock_mul_histogram n P.val t A y hA hy] at hp
    exact hp.div₀ hBprod hB.ne'
  have hone (P : C) : ∏' j, q P j ≤ 1 := by
    apply (hq P).multipliable.tprod_le_of_prod_le
    intro s
    apply Finset.prod_le_one₀ (fun j _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    intro j hj
    have hP : (P.val j).toNNReal ≤ f j := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (P.val.apply_ne_top j)]
      exact P.property j
    have hm := poissonMeasure_singleton_le_cappedPoissonMass (mul_le_mul_of_nonneg_left hP (zero_le : 0 ≤ t)) (y j)
    have hfin : cappedPoissonMass (a j) (y j) ≠ ∞ := measure_ne_top _ _
    exact div_le_one_of_le₀ (ENNReal.toReal_mono hfin hm) ENNReal.toReal_nonneg
  change (⨆ P : C, ENNReal.ofReal (∏' j, q P j)) ≤ 1 ∧ _
  refine ⟨iSup_le fun P => by simpa using ENNReal.ofReal_le_ofReal (hone P), ?_⟩
  change (poissonMeasure t) {n} * (⨆ P : C, envelopeHistogramMeasure n P.val {y}) =
    (ENNReal.ofReal Z * tiltedCountMeasure a {y}) *
      (⨆ P : C, ENNReal.ofReal (∏' j, q P j))
  rw [← hBmeasure, ENNReal.mul_iSup, ENNReal.mul_iSup]
  congr 1
  funext P
  rw [(hq P).tprod_eq, ← ENNReal.ofReal_mul hB.le]
  rw [mul_comm B, div_mul_cancel₀ _ hB.ne']
  simp only [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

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

/-- The event that the count vector has total exactly the word length. -/
def envelopeCountSlice (n : ℕ) : Set (ℕ → ℕ) :=
  {y | (∑' j, (y j : ℝ≥0∞)) = n}

private theorem finite_countSlice {n : ℕ} {y : ℕ → ℕ} (hy : y ∈ envelopeCountSlice n) :
    ∃ A : Finset ℕ, (∀ j ∉ A, y j = 0) ∧ ∑ j ∈ A, y j = n := by
  change (∑' j, (y j : ℝ≥0∞)) = n at hy
  have hfin := ENNReal.finite_const_le_of_tsum_ne_top
    (hy.trans_ne (ENNReal.natCast_ne_top n)) (ε := 1) one_ne_zero
  let A := hfin.toFinset
  have hz : ∀ j ∉ A, y j = 0 := by
    intro j hj
    by_contra h
    apply hj
    exact hfin.mem_toFinset.mpr (by
      change (1 : ℝ≥0∞) ≤ (y j : ℝ≥0∞)
      exact_mod_cast Nat.pos_of_ne_zero h)
  refine ⟨A, hz, ?_⟩
  rw [tsum_eq_sum (s := A) (fun j hj => by simp [hz j hj]), ← Nat.cast_sum] at hy
  exact_mod_cast hy

theorem envelopeCountSlice_eq_range (n : ℕ) :
    envelopeCountSlice n = range (envelopeWordCounts (n := n)) := by
  ext y
  constructor
  · intro hy
    obtain ⟨A, hA, hsum⟩ := finite_countSlice hy
    have hcard := envelopeCountFiber_card A y hA hsum
    have hne : Nat.card {x : Fin n → ℕ // envelopeWordCounts x = y} ≠ 0 :=
      hcard ▸ (Nat.multinomial_pos A y).ne'
    letI : Nonempty {x : Fin n → ℕ // envelopeWordCounts x = y} :=
      Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hne) |>.1
    exact ⟨(Classical.choice inferInstance : {x : Fin n → ℕ // envelopeWordCounts x = y}).val,
      (Classical.choice inferInstance : {x : Fin n → ℕ // envelopeWordCounts x = y}).property⟩
  · rintro ⟨x, rfl⟩
    let A := Finset.univ.image x
    have hz (j : ℕ) (hj : j ∉ A) : envelopeWordCounts x j = 0 := by
      unfold envelopeWordCounts
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      exact fun h => hj (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))
    have hN : ∑ j ∈ A, envelopeWordCounts x j = n := by
      simp only [envelopeWordCounts, Finset.card_eq_sum_ones]
      calc
        (∑ j ∈ A, ∑ i ∈ Finset.univ.filter (fun i => x i = j), (1 : ℕ)) =
            ∑ i : Fin n, (1 : ℕ) :=
          Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem x (Finset.mem_univ i)) _
        _ = n := by simp
    change (∑' j, (envelopeWordCounts x j : ℝ≥0∞)) = n
    rw [tsum_eq_sum (s := A) (fun j hj => by simp [hz j hj]), ← Nat.cast_sum, hN]

private theorem countSlice_fiber_mass (n : ℕ) (P : PMF ℕ) (y : ℕ → ℕ) :
    envelopeHistogramMeasure n P {y} =
      ∑' x : (envelopeWordCounts (n := n)) ⁻¹' {y}, wordLaw n P x := by
  let U := (envelopeWordCounts (n := n)) ⁻¹' {y}
  have h := lintegral_countable (μ := wordMeasure n P) (fun _ => 1) (s := U)
    (Set.to_countable _)
  rw [lintegral_const, Measure.restrict_apply_univ] at h
  rw [envelopeHistogramMeasure, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  simpa only [one_mul, wordLaw, Measure.toPMF_apply] using h

/-- Shtarkov optimization over iid words can be grouped by the actual histogram. -/
theorem shtarkovSum_eq_tsum_histogram (f : ℕ → ℝ≥0∞) (n : ℕ) :
    shtarkovSum f n = ∑' y : envelopeCountSlice n,
      ⨆ P : envelopeClass f, envelopeHistogramMeasure n P {y.val} := by
  classical
  let g := envelopeWordCounts (n := n)
  let F (y : ℕ → ℕ) := ⨆ P : envelopeClass f, envelopeHistogramMeasure n P {y}
  have hfiber (y : ℕ → ℕ) :
      (∑' x : g ⁻¹' {y}, ⨆ P : envelopeClass f, wordLaw n P x.val) = F y := by
    by_cases hy : y ∈ range g
    · obtain ⟨x₀, hx₀⟩ := hy
      have heq (P : PMF ℕ) (x : g ⁻¹' {y}) : wordLaw n P x.val = wordLaw n P x₀ :=
        wordLaw_eq_of_envelopeWordCounts_eq P ((Set.mem_singleton_iff.mp x.property).trans hx₀.symm)
      unfold F
      simp only [countSlice_fiber_mass]
      calc
        _ = ∑' _ : g ⁻¹' {y}, ⨆ P : envelopeClass f, wordLaw n P x₀ := by
          apply tsum_congr
          intro x
          simp only [heq]
        _ = ⨆ P : envelopeClass f, ∑' _ : g ⁻¹' {y}, wordLaw n P x₀ := by
          simp only [ENNReal.tsum_const, ENNReal.mul_iSup]
        _ = _ := by
          congr 1
          funext P
          exact tsum_congr fun x => (heq P.val x).symm
    · have hzero : IsEmpty (g ⁻¹' {y}) :=
        ⟨fun x => hy ⟨x.val, Set.mem_singleton_iff.mp x.property⟩⟩
      simp [F, countSlice_fiber_mass]
  change (∑' x, ⨆ P : envelopeClass f, wordLaw n P x) = ∑' y : envelopeCountSlice n, F y.val
  rw [← tsum_fiberwise _ g]
  simp_rw [hfiber]
  rw [tsum_subtype]
  apply tsum_congr
  intro y
  by_cases hy : y ∈ envelopeCountSlice n
  · simp [hy]
  · have hy' : y ∉ range g := by simpa only [envelopeCountSlice_eq_range] using hy
    have hzero : IsEmpty (g ⁻¹' {y}) :=
        ⟨fun x => hy' ⟨x.val, Set.mem_singleton_iff.mp x.property⟩⟩
    rw [← hfiber y, Set.indicator_of_notMem hy]
    simp

theorem envelopeCountSlice_countable (n : ℕ) : (envelopeCountSlice n).Countable := by
  rw [envelopeCountSlice_eq_range]
  exact Set.countable_range _

private theorem poissonClock_ne_zero (t : ℝ≥0) (ht : 0 < t) (n : ℕ) :
    (poissonMeasure t) {n} ≠ 0 := by
  have h : 0 < (poissonMeasure t).real {n} := by
    rw [poissonMeasure_real_singleton]
    exact div_pos (mul_pos (Real.exp_pos _) (pow_pos (by exact_mod_cast ht) _)) (by positivity)
  exact (ENNReal.toReal_pos_iff.mp h).1.ne'

/-- Exact fixed-length Shtarkov count-slice identity, with the conditional
expectation written as the integral of a nonnegative decision factor. -/
theorem tilted_count_slice_identity (f : ℕ → ℝ≥0) (t : ℝ≥0)
    (hf : Summable fun j => (f j : ℝ)) (hf₀ : ∀ j, 0 < f j) (ht : 0 < t) (n : ℕ) :
    let a := fun j => t * f j
    let μ := tiltedCountMeasure a
    let S := envelopeCountSlice n
    let M := envelopeDecisionFactor f t
    let Z := ENNReal.ofReal (∏' j, (poissonShtarkovSum (a j)).toReal)
    (∀ y ∈ S, M y ≤ 1) ∧ 0 < μ S ∧
      shtarkovSum (fun j => (f j : ℝ≥0∞)) n =
        Z / (poissonMeasure t) {n} * μ S * (∫⁻ y, M y ∂(ProbabilityTheory.cond μ S)) := by
  dsimp only
  let a (j : ℕ) := t * f j
  let μ := tiltedCountMeasure a
  let S := envelopeCountSlice n
  let M := envelopeDecisionFactor f t
  let Z := ENNReal.ofReal (∏' j, (poissonShtarkovSum (a j)).toReal)
  let p := (poissonMeasure t) {n}
  let C := envelopeClass (fun j => (f j : ℝ≥0∞))
  have ha : Summable fun j => (a j : ℝ) := by
    simpa only [a, NNReal.coe_mul] using hf.mul_left (t : ℝ)
  have hpoint (y : S) :
      M y ≤ 1 ∧ p * (⨆ P : C, envelopeHistogramMeasure n P.val {y.val}) =
        (Z * μ {y.val}) * M y := by
    obtain ⟨A, hA, hy⟩ := finite_countSlice y.property
    exact envelopeDecisionFactor_point f t hf hf₀ ht A y.val hA hy
  have hμS : 0 < μ S := by
    let y := envelopeWordCounts (fun _ : Fin n => 0)
    have hy : y ∈ S := by
      change y ∈ envelopeCountSlice n
      rw [envelopeCountSlice_eq_range]
      exact ⟨_, rfl⟩
    obtain ⟨A, hA, _⟩ := finite_countSlice hy
    obtain ⟨B, hB, hprod⟩ := cappedCountMass_hasProd a ha (fun j => mul_pos ht (hf₀ j)) hA
    have hμ := tiltedCountMeasure_real_singleton_mul_normalizer a ha A y hA
    rw [hprod.tprod_eq] at hμ
    have hpos : 0 < μ {y} := by
      by_contra! h
      have hz : μ {y} = 0 := le_antisymm h zero_le
      simp [μ, measureReal_def, hz] at hμ
      exact hB.ne' hμ.symm
    exact hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr hy))
  refine ⟨fun y hy => (hpoint ⟨y, hy⟩).1, hμS, ?_⟩
  have hsum : p * shtarkovSum (fun j => (f j : ℝ≥0∞)) n =
      Z * (∫⁻ y in S, M y ∂μ) := by
    rw [shtarkovSum_eq_tsum_histogram, lintegral_countable M (envelopeCountSlice_countable n),
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun y => (hpoint y).2.trans (by ac_rfl)
  have hcond : μ S * (∫⁻ y, M y ∂(ProbabilityTheory.cond μ S)) = ∫⁻ y in S, M y ∂μ := by
    rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hμS.ne' (measure_ne_top _ _), one_mul]
  change shtarkovSum _ n = Z / p * μ S * _
  calc
    _ = p⁻¹ * (p * shtarkovSum (fun j => (f j : ℝ≥0∞)) n) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (poissonClock_ne_zero t ht n) (measure_ne_top _ _),
        one_mul]
    _ = _ := by rw [hsum, ← hcond, ENNReal.div_eq_inv_mul]; ac_rfl

/-- Summability and almost sure finiteness, together with the exact conditional
identity on the count slices in the manuscript. -/
theorem tilted_count_slice (f : ℕ → ℝ≥0) (t : ℝ≥0)
    (hf : Summable fun j => (f j : ℝ)) (hf₀ : ∀ j, 0 < f j) (ht : 0 < t) :
    let a := fun j => t * f j
    let μ := tiltedCountMeasure a
    let z := ∏' j, (poissonShtarkovSum (a j)).toReal
    Multipliable (fun j => (poissonShtarkovSum (a j)).toReal) ∧ 0 < z ∧
      (∀ᵐ y ∂μ, (∑' j, (y j : ℝ≥0∞)) < ∞) ∧ ∀ n : ℕ,
        let S := envelopeCountSlice n
        let M := envelopeDecisionFactor f t
        (∀ y ∈ S, M y ≤ 1) ∧ 0 < μ S ∧
          shtarkovSum (fun j => (f j : ℝ≥0∞)) n =
            ENNReal.ofReal z / (poissonMeasure t) {n} * μ S *
              (∫⁻ y, M y ∂(ProbabilityTheory.cond μ S)) := by
  have ha : Summable fun j => ((t * f j : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_mul] using hf.mul_left (t : ℝ)
  exact ⟨(poissonShtarkovSum_product _ ha).1, (poissonShtarkovSum_product _ ha).2,
    tiltedCountMeasure_ae_finite_total _ ha, tilted_count_slice_identity f t hf hf₀ ht⟩

/-- The count-slice identity written with the exponential of the manuscript's
natural-log fixed-length regret. -/
theorem exp_shtarkovRegret_eq_count_slice (f : ℕ → ℝ≥0) (t : ℝ≥0)
    (hf : Summable fun j => (f j : ℝ)) (hf₀ : ∀ j, 0 < f j) (ht : 0 < t)
    (hmass : 1 ≤ ∑' j, (f j : ℝ)) (n : ℕ) :
    let a := fun j => t * f j
    let μ := tiltedCountMeasure a
    let S := envelopeCountSlice n
    let M := envelopeDecisionFactor f t
    let Z := ENNReal.ofReal (∏' j, (poissonShtarkovSum (a j)).toReal)
    ENNReal.ofReal (Real.exp (shtarkovRegret (fun j => (f j : ℝ≥0∞)) n).toReal) =
      Z / (poissonMeasure t) {n} * μ S * (∫⁻ y, M y ∂(ProbabilityTheory.cond μ S)) := by
  dsimp only
  let e : ℕ → ℝ≥0∞ := fun j => f j
  let μ := tiltedCountMeasure (fun j => t * f j)
  let S := envelopeCountSlice n
  let M := envelopeDecisionFactor f t
  obtain ⟨hM, hμS, hidentity⟩ := tilted_count_slice_identity f t hf hf₀ ht n
  have hmassEq : (∑' j, e j) = ENNReal.ofReal (∑' j, (f j : ℝ)) := by
    simpa only [e, ENNReal.ofReal_coe_nnreal] using
      (ENNReal.ofReal_tsum_of_nonneg (f := fun j => (f j : ℝ)) (fun j => (f j).property) hf).symm
  have he : 1 ≤ ∑' j, e j := by simpa [hmassEq] using ENNReal.ofReal_le_ofReal hmass
  have hp₀ : (∑' j, e j) ≠ 0 := ne_of_gt (zero_lt_one.trans_le he)
  let P : PMF ℕ := PMF.normalize e hp₀ (hmassEq.trans_ne ENNReal.ofReal_ne_top)
  have hP : P ∈ envelopeClass e := by
    intro j
    rw [PMF.normalize_apply]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (ENNReal.inv_le_one.mpr he) (zero_le : 0 ≤ e j)
  have hpos : 0 < shtarkovSum e n := by
    apply zero_lt_one.trans_le
    rw [← (wordLaw n P).tsum_coe]
    exact tsum_le_tsum fun x => le_iSup_of_le ⟨P, hP⟩ le_rfl
  have hI : (∫⁻ y, M y ∂(ProbabilityTheory.cond μ S)) ≤ 1 := by
    letI := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) hμS.ne'
    have hae : ∀ᵐ y ∂(ProbabilityTheory.cond μ S), M y ≤ 1 := by
      rw [ProbabilityTheory.cond]
      exact Measure.ae_smul_measure ((ae_restrict_mem (envelopeCountSlice_countable n).measurableSet).mono hM) _
    simpa using (lintegral_mono_ae (f := M) (g := fun _ => (1 : ℝ≥0∞)) hae)
  have hfinite : shtarkovSum e n < ∞ := by
    rw [hidentity]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.div_lt_top ENNReal.ofReal_ne_top (poissonClock_ne_zero t ht n))
      (measure_lt_top μ S)) (hI.trans_lt ENNReal.one_lt_top)
  change ENNReal.ofReal (Real.exp (shtarkovRegret e n).toReal) = _
  rw [shtarkovRegret, ENNReal.log_pos_real hpos.ne' hfinite.ne, EReal.toReal_coe,
    Real.exp_log ((ENNReal.toReal_pos_iff).mpr ⟨hpos, hfinite⟩), ENNReal.ofReal_toReal hfinite.ne]
  exact hidentity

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

/-- Lemma 5 for the manuscript's power-law envelope with strict slack. -/
theorem powerLaw_tilted_count_slice (C α : ℝ) (hC : 0 < C) (hα : 1 < α)
    (hmass : 1 < ∑' j, powerLaw C α j) (t : ℝ≥0) (ht : 0 < t) :
    let f := fun j => (powerLaw C α j).toNNReal
    let a := fun j => t * f j
    let μ := tiltedCountMeasure a
    let z := ∏' j, (poissonShtarkovSum (a j)).toReal
    Multipliable (fun j => (poissonShtarkovSum (a j)).toReal) ∧ 0 < z ∧
      iIndepFun (fun (j : ℕ) (y : ℕ → ℕ) => y j) μ ∧
      (∀ᵐ y ∂μ, (∑' j, (y j : ℝ≥0∞)) < ∞) ∧ ∀ n : ℕ,
        let S := envelopeCountSlice n
        let M := envelopeDecisionFactor f t
        (∀ y ∈ S, M y ≤ 1) ∧ 0 < μ S ∧
          ENNReal.ofReal (Real.exp (shtarkovRegret (fun j => ENNReal.ofReal (powerLaw C α j)) n).toReal) =
            ENNReal.ofReal z / (poissonMeasure t) {n} * μ S *
              (∫⁻ y, M y ∂(ProbabilityTheory.cond μ S)) := by
  dsimp only
  let f : ℕ → ℝ≥0 := fun j => (powerLaw C α j).toNNReal
  have hpos (j : ℕ) : 0 < powerLaw C α j := by
    unfold powerLaw
    positivity
  have hco (j : ℕ) : (f j : ℝ) = powerLaw C α j :=
    Real.coe_toNNReal _ (hpos j).le
  have hsum : Summable fun j => (f j : ℝ) := by
    simp_rw [hco]
    have hp : Summable (fun j : ℕ => (j : ℝ) ^ (-α)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact ((summable_nat_add_iff 1).mpr hp).mul_left C
  have hf₀ (j : ℕ) : 0 < f j := by exact_mod_cast (hco j ▸ hpos j)
  have hfEquiv : (fun j => (f j : ℝ≥0∞)) = fun j => ENNReal.ofReal (powerLaw C α j) := by
    funext j
    rw [← ENNReal.ofReal_coe_nnreal, hco]
  obtain ⟨hm, hz, hae, hslice⟩ := tilted_count_slice f t hsum hf₀ ht
  refine ⟨hm, hz, tiltedCountMeasure_independent _, hae, fun n => ⟨(hslice n).1, (hslice n).2.1, ?_⟩⟩
  have hh : 1 ≤ ∑' j, (f j : ℝ) := by simpa only [hco] using hmass.le
  rw [← hfEquiv]
  exact exp_shtarkovRegret_eq_count_slice f t hsum hf₀ ht hh n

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
      ``envelopeHistogramMeasure, ``envelopeHistogramMeasure_probability,
      ``wordLaw_eq_of_envelopeWordCounts_eq,
      ``envelopeHistogramMeasure_real_singleton, ``poissonCountMass_eq_clock_mul_histogram,
      ``envelopeDecisionFactor, ``envelopeDecisionFactor_point,
      ``expectedRedundancy, ``shtarkovSum, ``shtarkovRegret, ``unit_mass_envelope,
      ``envelopeCountSlice, ``envelopeCountSlice_eq_range, ``shtarkovSum_eq_tsum_histogram,
      ``envelopeCountSlice_countable, ``tilted_count_slice_identity, ``tilted_count_slice,
      ``exp_shtarkovRegret_eq_count_slice, ``powerLaw_tilted_count_slice,
      ``powerLaw, ``critical_powerLaw, ``existsUnique_regret_saddle,
      ``regret_saddle_ratio_tendsto] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EnvelopeUniversalRedundancy
