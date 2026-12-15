import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.InformationRowMean

/-! Actual joint law and conditional moments of the test information density. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

variable {n k : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]

/-- The paper's test information density with the true row marginals. -/
noncomputable def testInformation (k : ℕ) (p : ℝ) (pool : Test → Finset (Fin n))
    (S : Finset (Fin n)) (y : Test → Bool) : ℝ :=
  ∑ j, Real.log (noisyRowMass p (pool j) S (y j)/testReferenceMass k p (pool j) (y j))

private theorem conditionalTestLaw_point {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (pool : Test → Finset (Fin n)) (S : Finset (Fin n)) (j : Test) (b : Bool) :
    (conditionalTestLaw p hp.1.le (by linarith [hp.2]) pool S j).real {b} =
      noisyRowMass p (pool j) S b := by
  classical
  unfold conditionalTestLaw noisyRowMass
  rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  cases h : decide (pool j ∩ S).Nonempty <;> cases b <;> simp [h, unitInterval.symm] <;> ring

/-- The actual joint law of the defective support and all independent noisy
tests conditional on the support. -/
noncomputable def supportTestLaw (k : ℕ) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (pool : Test → Finset (Fin n)) : Measure (Finset (Fin n) × (Test → Bool)) :=
  ∑ S : Finset (Fin n), completionSample Finset.univ k {S} •
    Measure.map (fun y => (S,y))
      (Measure.infinitePi (conditionalTestLaw p hp.1.le (by linarith [hp.2]) pool S))

theorem supportTestLaw_probability (hk : k ≤ n) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (pool : Test → Finset (Fin n)) :
    IsProbabilityMeasure (supportTestLaw k p hp pool) := by
  letI := completionSample_probability (Finset.univ : Finset (Fin n)) (m := k) (by simpa using hk)
  refine ⟨?_⟩
  rw [supportTestLaw, sum_apply]
  have h (S : Finset (Fin n)) :
      (Measure.map (fun y : Test → Bool => (S,y)) (Measure.infinitePi
        (conditionalTestLaw p hp.1.le (by linarith [hp.2]) pool S))) univ = 1 := by
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]
    simp
  simp only [Measure.smul_apply, smul_eq_mul, h, mul_one]
  rw [sum_measure_singleton, Finset.coe_univ, measure_univ]

theorem supportTestLaw_integral (hk : k ≤ n) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (pool : Test → Finset (Fin n)) (f : Finset (Fin n) × (Test → Bool) → ℝ) :
    (∫ z, f z ∂supportTestLaw k p hp pool) =
      ∫ S, (∫ y, f (S,y) ∂Measure.infinitePi
        (conditionalTestLaw p hp.1.le (by linarith [hp.2]) pool S)) ∂completionSample Finset.univ k := by
  let P := completionSample (Finset.univ : Finset (Fin n)) k
  letI : IsProbabilityMeasure P := completionSample_probability Finset.univ (m := k) (by simpa using hk)
  let Q (S : Finset (Fin n)) := Measure.infinitePi (conditionalTestLaw p hp.1.le
    (by linarith [hp.2]) pool S)
  unfold supportTestLaw
  rw [integral_finsetSum_measure (fun S _ => Integrable.of_finite.smul_measure
    (measure_ne_top P {S})), integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro S _
  rw [integral_smul_measure, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  rfl

private theorem rowConditionalTestMean_integral {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (pool : Test → Finset (Fin n)) (S : Finset (Fin n)) (j : Test) (f : Bool → ℝ) :
    (∫ y, f (y j) ∂Measure.infinitePi (conditionalTestLaw p hp.1.le
      (by linarith [hp.2]) pool S)) = ∑ b, noisyRowMass p (pool j) S b*f b := by
  have he := Measure.infinitePi_map_eval (conditionalTestLaw p hp.1.le (by linarith [hp.2]) pool S) j
  rw [← integral_map (measurable_pi_apply j).aemeasurable (measurable_of_countable _).aestronglyMeasurable,
    he, integral_fintype Integrable.of_finite]
  simp only [conditionalTestLaw_point hp, smul_eq_mul]

/-- Expected information of one row conditional on the actual support. -/
noncomputable def rowConditionalTestMean (k : ℕ) (p : ℝ) (R S : Finset (Fin n)) : ℝ :=
  ∑ b : Bool, noisyRowMass p R S b * Real.log (noisyRowMass p R S b/testReferenceMass k p R b)

/-- Conditional expectation of the test term for a fixed support. -/
theorem testInformation_conditional_mean {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (pool : Test → Finset (Fin n)) (S : Finset (Fin n)) :
    (∫ y, testInformation k p pool S y ∂Measure.infinitePi
      (conditionalTestLaw p hp.1.le (by linarith [hp.2]) pool S)) =
      ∑ j, rowConditionalTestMean k p (pool j) S := by
  unfold testInformation
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  exact Finset.sum_congr rfl fun j _ => rowConditionalTestMean_integral hp pool S j
    (fun b => Real.log (noisyRowMass p (pool j) S b/testReferenceMass k p (pool j) b))

/-- The exact joint expectation of the test information is the sum of the
true row entropy differences. -/
theorem testInformation_mean (hk : k ≤ n) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (pool : Test → Finset (Fin n)) :
    (∫ z, testInformation k p pool z.1 z.2 ∂supportTestLaw k p hp pool) =
    ∑ j, (binaryEntropy (testReferenceZero k p (pool j))-binaryEntropy p) := by
  letI := completionSample_probability (Finset.univ : Finset (Fin n)) (m := k) (by simpa using hk)
  rw [supportTestLaw_integral hk hp]
  simp_rw [testInformation_conditional_mean hp]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  exact Finset.sum_congr rfl fun j _ => rowInformationDensity_mean hk hp (pool j)

/-- Bounded row information under a fixed support. -/
theorem rowConditionalTestMean_abs_le (hk : k ≤ n) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (R S : Finset (Fin n)) :
    |rowConditionalTestMean k p R S| ≤ logLikelihoodStep p := by
  unfold rowConditionalTestMean
  have hm (b : Bool) : 0 ≤ noisyRowMass p R S b := by unfold noisyRowMass; split <;> linarith [hp.1,hp.2]
  have hs : ∑ b : Bool, noisyRowMass p R S b = 1 := by
    rw [Fintype.sum_bool]
    cases h : decide (R ∩ S).Nonempty <;> simp [noisyRowMass,h]
  calc
    _ ≤ ∑ b : Bool, |noisyRowMass p R S b * Real.log (noisyRowMass p R S b/testReferenceMass k p R b)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b : Bool, noisyRowMass p R S b * logLikelihoodStep p :=
      Finset.sum_le_sum fun b _ => by
        rw [abs_mul, abs_of_nonneg (hm b)]
        exact mul_le_mul_of_nonneg_left (test_logRatio_abs_le hk hp R S b) (hm b)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

/-- Under each fixed defective support, the independent test noise contributes
at most (Tlambda^2) to the variance. -/
theorem testInformation_conditional_variance_le (hk : k ≤ n) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (pool : Test → Finset (Fin n)) (S : Finset (Fin n)) :
    variance (testInformation k p pool S)
      (Measure.infinitePi (conditionalTestLaw p hp.1.le (by linarith [hp.2]) pool S)) ≤
      (Fintype.card Test : ℝ)*(logLikelihoodStep p)^2 := by
  let q := conditionalTestLaw p hp.1.le (by linarith [hp.2]) pool S
  let A (j : Test) (b : Bool) := Real.log (noisyRowMass p (pool j) S b/testReferenceMass k p (pool j) b)
  have he : testInformation k p pool S = ∑ j : Test, fun y => A j (y j) := by
    funext y
    simp only [testInformation, A, Finset.sum_apply]
  rw [he, Measure.infinitePi_eq_pi, variance_sum_pi (X := A) fun _ => completion_memLp_two _]
  calc
    _ ≤ ∑ _j : Test, (logLikelihoodStep p)^2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [variance_eq_sub (completion_memLp_two (A j))]
      refine (sub_le_self _ (sq_nonneg _)).trans ?_
      have h (b : Bool) : (A j b)^2 ≤ (logLikelihoodStep p)^2 := by
        rw [← sq_abs (A j b)]
        exact pow_le_pow_left₀ (abs_nonneg _) (test_logRatio_abs_le hk hp (pool j) S b) _
      calc
        _ ≤ ∫ _b, (logLikelihoodStep p)^2 ∂q j := integral_mono Integrable.of_finite Integrable.of_finite h
        _ = _ := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

open Lean in
run_cmd do
  for decl in #[``supportTestLaw, ``supportTestLaw_probability, ``supportTestLaw_integral,
      ``rowConditionalTestMean, ``testInformation_conditional_mean, ``testInformation_mean, ``rowConditionalTestMean_abs_le,
      ``testInformation_conditional_variance_le] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
