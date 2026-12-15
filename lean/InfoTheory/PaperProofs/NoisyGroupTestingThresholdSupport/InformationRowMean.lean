import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.InformationSpectrum

/-! Exact expected row information under the uniform defective support. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

/-- Actual empty-pool probability under a uniformly sampled support. -/
noncomputable def rowAvoidProbability {n : ℕ} (k : ℕ) (R : Finset (Fin n)) : ℝ :=
  (completionSample Finset.univ k).real {S | Disjoint S R}

/-- The zero-output probability of the reference marginal in Proposition 2. -/
noncomputable def testReferenceZero {n : ℕ} (k : ℕ) (p : ℝ) (R : Finset (Fin n)) : ℝ :=
  p+(1-2*p)*rowAvoidProbability k R

/-- Both atoms of the actual output marginal. -/
noncomputable def testReferenceMass {n : ℕ} (k : ℕ) (p : ℝ) (R : Finset (Fin n)) (b : Bool) : ℝ :=
  if b then 1-testReferenceZero k p R else testReferenceZero k p R

private theorem uniformPiecewise_integral {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (E : Set Ω) (f : Ω → ℝ) (a b : ℝ)
    (ha : ∀ x ∈ E, f x = a) (hb : ∀ x ∉ E, f x = b) :
    (∫ x, f x ∂P) = P.real E*a+(1-P.real E)*b := by
  have hE := (Set.to_countable E).measurableSet
  rw [← integral_add_compl hE Integrable.of_finite,
    setIntegral_congr_fun hE (g := fun _ => a) ha,
    setIntegral_congr_fun hE.compl (g := fun _ => b) hb,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, probReal_compl_eq_one_sub hE]

/-- The reference test law equals the true output marginal of each row. -/
theorem noisyRowMass_integral {n k : ℕ} (hk : k ≤ n) (p : ℝ) (R : Finset (Fin n)) (b : Bool) :
    (∫ S, noisyRowMass p R S b ∂completionSample Finset.univ k) = testReferenceMass k p R b := by
  let P := completionSample (Finset.univ : Finset (Fin n)) k
  letI : IsProbabilityMeasure P := completionSample_probability Finset.univ (m := k) (by simpa using hk)
  let E : Set (Finset (Fin n)) := {S | Disjoint S R}
  have h₀ (S : Finset (Fin n)) (hS : S ∈ E) : ¬ (R ∩ S).Nonempty := by
    intro h
    exact h.not_disjoint (show Disjoint S R from hS).symm
  have h₁ (S : Finset (Fin n)) (hS : S ∉ E) : (R ∩ S).Nonempty :=
    Finset.not_disjoint_iff_nonempty_inter.mp (fun h => hS h.symm)
  cases b
  · rw [uniformPiecewise_integral E _ (1-p) p]
    · change P.real E*(1-p)+(1-P.real E)*p = p+(1-2*p)*P.real E
      ring
    · intro S hS
      simp [noisyRowMass, h₀ S hS]
    · intro S hS
      simp [noisyRowMass, h₁ S hS]
  · rw [uniformPiecewise_integral E _ p (1-p)]
    · change P.real E*p+(1-P.real E)*(1-p) = 1-(p+(1-2*p)*P.real E)
      ring
    · intro S hS
      simp [noisyRowMass, h₀ S hS]
    · intro S hS
      simp [noisyRowMass, h₁ S hS]

theorem testReferenceZero_range {n k : ℕ} (hk : k ≤ n) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (R : Finset (Fin n)) :
    testReferenceZero k p R ∈ Icc p (1-p) := by
  letI := completionSample_probability (Finset.univ : Finset (Fin n)) (m := k) (by simpa using hk)
  have hP₀ : 0 ≤ rowAvoidProbability k R := measureReal_nonneg
  have hP₁ : rowAvoidProbability k R ≤ 1 := measureReal_le_one
  have hp' : 0 ≤ 1-2*p := by linarith [hp.2]
  exact ⟨by unfold testReferenceZero; linarith [mul_nonneg hp' hP₀],
    by unfold testReferenceZero; linarith [mul_le_mul_of_nonneg_left hP₁ hp']⟩

theorem testReferenceMass_range {n k : ℕ} (hk : k ≤ n) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (R : Finset (Fin n)) (b : Bool) :
    testReferenceMass k p R b ∈ Icc p (1-p) := by
  have h := testReferenceZero_range hk hp R
  cases b
  · exact h
  · exact ⟨by change p ≤ 1-testReferenceZero k p R; linarith [h.2],
      by change 1-testReferenceZero k p R ≤ 1-p; linarith [h.1]⟩

private theorem noisyRowMass_range {n : ℕ} {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (R S : Finset (Fin n)) (b : Bool) : noisyRowMass p R S b ∈ Icc p (1-p) := by
  unfold noisyRowMass
  have h : p ≤ 1-p := by linarith [hp.2]
  split_ifs <;> exact ⟨by first | exact le_rfl | exact h, by first | exact le_rfl | exact h⟩

/-- Each test log-ratio has the manuscript's actual uniform absolute bound. -/
theorem test_logRatio_abs_le {n k : ℕ} (hk : k ≤ n) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (R S : Finset (Fin n)) (b : Bool) :
    |Real.log (noisyRowMass p R S b/testReferenceMass k p R b)| ≤ logLikelihoodStep p := by
  have h₁ := noisyRowMass_range hp R S b
  have h₂ := testReferenceMass_range hk hp R b
  have hx := hp.1.trans_le h₁.1
  have hy := hp.1.trans_le h₂.1
  have hP : 0 < 1-p := by linarith [hp.2]
  rw [abs_le]
  constructor
  · rw [logLikelihoodStep, ← Real.log_inv, inv_div]
    exact Real.log_le_log (div_pos hp.1 hP) (div_le_div₀ hx.le h₁.1 hy h₂.2)
  · exact Real.log_le_log (div_pos hx hy) (div_le_div₀ hP.le h₁.2 hp.1 h₂.1)

/-- The actual averaged conditional row log-ratio is the binary-entropy
difference of Proposition 2. -/
theorem rowInformationDensity_mean {n k : ℕ} (hk : k ≤ n) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (R : Finset (Fin n)) :
    (∫ S, ∑ b : Bool, noisyRowMass p R S b *
      Real.log (noisyRowMass p R S b/testReferenceMass k p R b)
        ∂completionSample Finset.univ k) =
      binaryEntropy (testReferenceZero k p R) - binaryEntropy p := by
  let P := completionSample (Finset.univ : Finset (Fin n)) k
  letI : IsProbabilityMeasure P := completionSample_probability Finset.univ (m := k) (by simpa using hk)
  let X (S : Finset (Fin n)) (b : Bool) := noisyRowMass p R S b
  let Y (b : Bool) := testReferenceMass k p R b
  have hX (S) (b) : 0 < X S b := hp.1.trans_le (noisyRowMass_range hp R S b).1
  have hY (b) : 0 < Y b := hp.1.trans_le (testReferenceMass_range hk hp R b).1
  have h₀ (S : Finset (Fin n)) : (∑ b : Bool, X S b * Real.log (X S b)) = -binaryEntropy p := by
    rw [Fintype.sum_bool]
    cases h : decide (R ∩ S).Nonempty <;> simp [X, noisyRowMass, h, binaryEntropy] <;> ring
  have h₁ (S : Finset (Fin n)) :
      (∑ b : Bool, X S b * Real.log (X S b/Y b)) =
        -binaryEntropy p-(∑ b : Bool, X S b*Real.log (Y b)) := by
    simp only [Real.log_div (hX _ _).ne' (hY _).ne', mul_sub, Finset.sum_sub_distrib, h₀]
  change (∫ S, ∑ b : Bool, X S b * Real.log (X S b/Y b) ∂P) = _
  simp_rw [h₁]
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
    one_smul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  have h₂ (b : Bool) : (∫ S, X S b*Real.log (Y b) ∂P) = Y b*Real.log (Y b) := by
    rw [integral_mul_const]
    exact congrArg (fun x : ℝ => x*Real.log (Y b)) (noisyRowMass_integral hk p R b)
  simp_rw [h₂]
  rw [Fintype.sum_bool]
  simp only [Y, testReferenceMass, Bool.false_eq_true, ite_false, ite_true, binaryEntropy]
  ring

open Lean in
run_cmd do
  for decl in #[``rowAvoidProbability, ``testReferenceZero, ``testReferenceMass, ``noisyRowMass_integral,
      ``testReferenceZero_range, ``testReferenceMass_range, ``test_logRatio_abs_le,
      ``rowInformationDensity_mean] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
