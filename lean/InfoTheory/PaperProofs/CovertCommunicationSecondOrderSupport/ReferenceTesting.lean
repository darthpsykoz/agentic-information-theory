import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.TestingBounds
import InfoTheory.Problems.CovertCommunicationSecondOrder
import InfoTheory.Bridge.Gaussian
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.CDF

/-! Exact finite likelihood thresholds and quantile bracketing for the reference output laws. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge MeasureTheory
open scoped ENNReal Topology
open Filter

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- The mass at or below a score threshold, including atoms on the threshold. -/
def scoreCDF (P : ProbDist Ω) (score : Ω → ℝ) (t : ℝ) : ℝ :=
  ∑ z, if score z ≤ t then P.pmf z else 0

/-- The left limit of the finite score CDF. -/
def scoreCDFLeft (P : ProbDist Ω) (score : Ω → ℝ) (t : ℝ) : ℝ :=
  ∑ z, if score z < t then P.pmf z else 0

private def upperTail (P : ProbDist Ω) (score : Ω → ℝ) (t : ℝ) : ℝ :=
  ∑ z, if t < score z then P.pmf z else 0

private def upperClosedTail (P : ProbDist Ω) (score : Ω → ℝ) (t : ℝ) : ℝ :=
  ∑ z, if t ≤ score z then P.pmf z else 0

private def tieMass (P : ProbDist Ω) (score : Ω → ℝ) (t : ℝ) : ℝ :=
  ∑ z, if score z = t then P.pmf z else 0

private theorem upperClosedTail_eq (P : ProbDist Ω) (score : Ω → ℝ) (t : ℝ) :
    upperClosedTail P score t = upperTail P score t + tieMass P score t := by
  rw [upperClosedTail, upperTail, tieMass, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases lt_trichotomy (score z) t with h | h | h
  · simp [not_le_of_gt h, not_lt_of_ge h.le, ne_of_lt h]
  · simp [h]
  · simp [h, h.le, h.ne']

private theorem scoreCDF_eq (P : ProbDist Ω) (score : Ω → ℝ) (t : ℝ) :
    scoreCDF P score t = 1 - upperTail P score t := by
  rw [← P.sum_one, upperTail, ← Finset.sum_sub_distrib, scoreCDF]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : score z ≤ t
  · simp [h, not_lt_of_ge h]
  · simp [h, lt_of_not_ge h]

private theorem scoreCDFLeft_eq (P : ProbDist Ω) (score : Ω → ℝ) (t : ℝ) :
    scoreCDFLeft P score t = 1 - upperClosedTail P score t := by
  rw [← P.sum_one, upperClosedTail, ← Finset.sum_sub_distrib, scoreCDFLeft]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : score z < t
  · simp [h, not_le_of_gt h]
  · simp [h, le_of_not_gt h]

private theorem scoreCDF_mono (P : ProbDist Ω) (score : Ω → ℝ) : Monotone (scoreCDF P score) := by
  intro a b hab
  apply Finset.sum_le_sum
  intro z _
  by_cases h : score z ≤ a
  · simp [h, h.trans hab]
  · simp [h]
    split_ifs <;> simp [P.nonneg z]

set_option maxHeartbeats 1000000 in
private theorem exists_threshold (N : ProbDist Ω) (score : Ω → ℝ) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ z : Ω, upperTail N score (score z) ≤ α ∧ α ≤ upperClosedTail N score (score z) := by
  classical
  have hΩ : (Finset.univ : Finset Ω).Nonempty := by
    by_contra! h
    have hmass := N.sum_one
    simp [h] at hmass
  let values := Finset.univ.image score
  have hv : values.Nonempty := hΩ.image score
  let good := values.filter (fun t => upperTail N score t ≤ α)
  have hgood : good.Nonempty := by
    refine ⟨values.max' hv, Finset.mem_filter.mpr ⟨Finset.max'_mem _ _, ?_⟩⟩
    have hmax (z : Ω) : score z ≤ values.max' hv := Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ z))
    simpa [upperTail, fun z => not_lt_of_ge (hmax z)] using hα₀
  let t := good.min' hgood
  have ht : t ∈ values ∧ upperTail N score t ≤ α :=
    Finset.mem_filter.mp (show t ∈ good from Finset.min'_mem good hgood)
  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp ht.1
  use z
  rw [hz]
  refine ⟨ht.2, ?_⟩
  by_contra! hbelow
  let below := values.filter (fun x => x < t)
  by_cases hb : below.Nonempty
  · let u := below.max' hb
    have hu : u ∈ values ∧ u < t :=
      Finset.mem_filter.mp (show u ∈ below from Finset.max'_mem below hb)
    have he (x : Ω) : u < score x ↔ t ≤ score x := by
      constructor
      · intro hx
        by_contra! hxt
        have hxu : score x ≤ u := Finset.le_max' below (score x)
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem score (Finset.mem_univ x), hxt⟩)
        exact (not_lt_of_ge hxu) hx
      · exact hu.2.trans_le
    have heq : upperTail N score u = upperClosedTail N score t := by
      simp only [upperTail, upperClosedTail, he]
    have hmem : u ∈ good := Finset.mem_filter.mpr ⟨hu.1, heq.le.trans hbelow.le⟩
    exact (not_lt_of_ge (Finset.min'_le _ _ hmem)) hu.2
  · have htAll (x : Ω) : t ≤ score x := by
      by_contra! hxt
      exact hb ⟨score x, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hxt⟩⟩
    apply hbelow.not_ge
    simpa only [upperClosedTail, htAll, ite_true, N.sum_one] using hα₁

/-- Rejection on strictly larger likelihood ratios, with randomization on ties. -/
def likelihoodThresholdTest (score : Ω → ℝ) (lambda theta : ℝ) (z : Ω) : ℝ :=
  if lambda < score z then 1 else if score z = lambda then theta else 0

private theorem thresholdTest_avg (P : ProbDist Ω) (score : Ω → ℝ) (lambda theta : ℝ) :
    ∑ z, likelihoodThresholdTest score lambda theta z * P.pmf z =
      upperTail P score lambda + theta * tieMass P score lambda := by
  rw [upperTail, tieMass, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rcases lt_trichotomy (score z) lambda with h | h | h
  · simp [likelihoodThresholdTest, not_lt_of_ge h.le, h.ne]
  · simp [likelihoodThresholdTest, h]
  · simp [likelihoodThresholdTest, h, h.ne']

/-- The manuscript's optimal missed-detection probability, over all randomized
rejection functions with a fixed upper bound on false-alarm probability. -/
def randomizedBeta (α : ℝ) (N R : ProbDist Ω) : ℝ :=
  sInf {b : ℝ | ∃ ψ : Ω → ℝ, (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧
    (∑ z, ψ z * N.pmf z) ≤ α ∧ b = ∑ z, (1 - ψ z) * R.pmf z}

private theorem randomizedBeta_bddBelow (α : ℝ) (N R : ProbDist Ω) :
    BddBelow {b : ℝ | ∃ ψ : Ω → ℝ, (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧
      (∑ z, ψ z * N.pmf z) ≤ α ∧ b = ∑ z, (1 - ψ z) * R.pmf z} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨ψ, hψ, _, rfl⟩
  exact Finset.sum_nonneg fun z _ => mul_nonneg (sub_nonneg.mpr (hψ z).2) (R.nonneg z)

private theorem randomizedBeta_le (α : ℝ) (N R : ProbDist Ω) (ψ : Ω → ℝ)
    (hψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) (hα : ∑ z, ψ z * N.pmf z ≤ α) :
    randomizedBeta α N R ≤ ∑ z, (1 - ψ z) * R.pmf z :=
  csInf_le (randomizedBeta_bddBelow α N R) ⟨ψ, hψ, hα, rfl⟩

/-- Finite Neyman–Pearson lemma at an exact size, including ties and discrete
likelihood levels. A positive null mass at each atom defines the actual ratio. -/
theorem randomizedBeta_likelihoodThreshold (N R : ProbDist Ω) (hN : ∀ z, 0 < N.pmf z)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    let score := fun z => R.pmf z / N.pmf z
    ∃ z θ, 0 ≤ θ ∧ θ ≤ 1 ∧
      (∑ x, likelihoodThresholdTest score (score z) θ x * N.pmf x) = α ∧
      randomizedBeta α N R =
        ∑ x, (1 - likelihoodThresholdTest score (score z) θ x) * R.pmf x ∧
      scoreCDFLeft R score (score z) ≤ randomizedBeta α N R ∧
      randomizedBeta α N R ≤ scoreCDF R score (score z) ∧
      scoreCDFLeft N score (score z) ≤ 1 - α ∧ 1 - α ≤ scoreCDF N score (score z) := by
  let score (z : Ω) := R.pmf z / N.pmf z
  obtain ⟨z, hOpen, hClosed⟩ := exists_threshold N score hα₀ hα₁
  let lambda := score z
  let θ := (α - upperTail N score lambda) / tieMass N score lambda
  have hlambda : 0 ≤ lambda := div_nonneg (R.nonneg _) (hN _).le
  have hTie : 0 < tieMass N score lambda := by
    have he : N.pmf z ≤ tieMass N score lambda := by
      simpa [lambda, tieMass] using
        (Finset.single_le_sum (f := fun x => if score x = lambda then N.pmf x else 0)
          (by intro x _; split_ifs <;> simp [N.nonneg x]) (Finset.mem_univ z))
    exact (hN z).trans_le he
  have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hOpen) hTie.le
  have hθ₁ : θ ≤ 1 := by
    apply (div_le_iff₀ hTie).2
    rw [one_mul]
    rw [upperClosedTail_eq] at hClosed
    linarith
  let ψ := likelihoodThresholdTest score lambda θ
  have hψ (x : Ω) : 0 ≤ ψ x ∧ ψ x ≤ 1 := by
    dsimp [ψ, likelihoodThresholdTest]
    split_ifs <;> simp [hθ₀, hθ₁]
  have hsize : ∑ x, ψ x * N.pmf x = α := by
    change (∑ x, likelihoodThresholdTest score lambda θ x * N.pmf x) = α
    rw [thresholdTest_avg]
    dsimp only [θ]
    rw [div_mul_cancel₀ _ hTie.ne']
    ring
  have hp (x : Ω) : (1 - ψ x) * (lambda * N.pmf x - R.pmf x) =
      max (lambda * N.pmf x - R.pmf x) 0 := by
    have hscore : score x * N.pmf x = R.pmf x := div_mul_cancel₀ _ (hN x).ne'
    rw [← hscore]
    rcases lt_trichotomy (score x) lambda with h | h | h
    · have hn := mul_le_mul_of_nonneg_right h.le (N.nonneg x)
      simp [ψ, likelihoodThresholdTest, not_lt_of_ge h.le, h.ne, max_eq_left (sub_nonneg.mpr hn)]
    · rw [h, sub_self, mul_zero, max_self]
    · have hn := mul_le_mul_of_nonneg_right h.le (N.nonneg x)
      simp [ψ, likelihoodThresholdTest, h, max_eq_right (sub_nonpos.mpr hn)]
  have hpower : ∑ x, ψ x * R.pmf x = α +
      ((1 - α) * (1 - lambda) + ∑ x, max (lambda * N.pmf x - R.pmf x) 0) := by
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hp x)
    have he (x : Ω) : (1 - ψ x) * (lambda * N.pmf x - R.pmf x) =
        lambda * N.pmf x - R.pmf x - (lambda * (ψ x * N.pmf x) - ψ x * R.pmf x) := by ring
    simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, N.sum_one, R.sum_one, hsize] at hsum
    linarith only [hsum]
  have hopt : randomizedBeta α N R = ∑ x, (1 - ψ x) * R.pmf x := by
    refine le_antisymm (randomizedBeta_le _ _ _ _ hψ hsize.le) (le_csInf ?_ ?_)
    · exact ⟨_, ψ, hψ, hsize.le, rfl⟩
    · rintro _ ⟨test, ht, hs, rfl⟩
      have h := randomizedTest_power_excess_le R N test (fun x => (ht x).1) (fun x => (ht x).2)
        hlambda hs
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, R.sum_one]
      linarith only [h, hpower]
  refine ⟨z, θ, hθ₀, hθ₁, hsize, hopt, ?_, ?_, ?_, ?_⟩
  · change scoreCDFLeft R score lambda ≤ randomizedBeta α N R
    rw [hopt, scoreCDFLeft]
    apply Finset.sum_le_sum
    intro x _
    rcases lt_trichotomy (score x) lambda with h | h | h
    · simp [ψ, likelihoodThresholdTest, h, not_lt_of_ge h.le, h.ne]
    · simp [h, ψ, likelihoodThresholdTest, mul_nonneg (sub_nonneg.mpr hθ₁) (R.nonneg x)]
    · simp [ψ, likelihoodThresholdTest, h, not_lt_of_ge h.le]
  · change randomizedBeta α N R ≤ scoreCDF R score lambda
    rw [hopt, scoreCDF]
    apply Finset.sum_le_sum
    intro x _
    rcases lt_trichotomy (score x) lambda with h | h | h
    · simp [ψ, likelihoodThresholdTest, h.le, not_lt_of_ge h.le, h.ne]
    · simpa [h, ψ, likelihoodThresholdTest] using
        (mul_le_of_le_one_left (R.nonneg x) (show 1 - θ ≤ 1 by linarith))
    · simp [ψ, likelihoodThresholdTest, h, not_le_of_gt h]

  · rw [scoreCDFLeft_eq]
    linarith only [hClosed]
  · rw [scoreCDF_eq]
    linarith only [hOpen]

/-- Randomized tests include all deterministic rejection rules used in the
catalog statement. The two tests here use exactly the same finite laws. -/
theorem randomizedBeta_le_deterministic (α : ℝ) (N R : ProbDist Ω) (hα : 0 ≤ α) :
    randomizedBeta α N R ≤
      InfoTheory.Problems.CovertCommunicationSecondOrder.betaAlpha α N.pmf R.pmf := by
  unfold InfoTheory.Problems.CovertCommunicationSecondOrder.betaAlpha
  apply le_csInf
  · refine ⟨1, fun _ => true, ?_, ?_⟩
    · simpa using hα
    · simp [R.sum_one]
  · rintro _ ⟨T, hT, rfl⟩
    let ψ (z : Ω) : ℝ := if T z then 0 else 1
    have hψ (z) : 0 ≤ ψ z ∧ ψ z ≤ 1 := by cases h : T z <;> simp [ψ, h]
    have hsize : ∑ z, ψ z * N.pmf z ≤ α := by
      have h (z : Ω) : ψ z * N.pmf z = if T z then 0 else N.pmf z := by
        cases ht : T z <;> simp [ψ, ht]
      simpa only [h] using hT
    have hb (z : Ω) : (1 - ψ z) * R.pmf z = if T z then R.pmf z else 0 := by
      cases ht : T z <;> simp [ψ, ht]
    simpa only [hb] using randomizedBeta_le α N R ψ hψ hsize

private theorem deterministicBeta_le_leftCDF (α : ℝ) (N R : ProbDist Ω) (score : Ω → ℝ)
    (t : ℝ) (hα : 1 - α ≤ scoreCDFLeft N score t) :
    InfoTheory.Problems.CovertCommunicationSecondOrder.betaAlpha α N.pmf R.pmf ≤
      scoreCDFLeft R score t := by
  unfold InfoTheory.Problems.CovertCommunicationSecondOrder.betaAlpha
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨T, _, rfl⟩
    exact Finset.sum_nonneg fun z _ => by split_ifs <;> simp [R.nonneg z]
  · refine ⟨fun z => decide (score z < t), ?_, ?_⟩
    · have he (z : Ω) : (if score z < t then 0 else N.pmf z) =
          (if t ≤ score z then N.pmf z else 0) := by
        by_cases hz : score z < t
        · simp [hz, not_le_of_gt hz]
        · simp [hz, le_of_not_gt hz]
      rw [scoreCDFLeft_eq] at hα
      simp only [decide_eq_true_eq, he]
      change upperClosedTail N score t ≤ α
      linarith
    · simp only [scoreCDFLeft, decide_eq_true_eq]

private theorem scoreCDF_le_left_of_lt (P : ProbDist Ω) (score : Ω → ℝ) {a b : ℝ}
    (hab : a < b) : scoreCDF P score a ≤ scoreCDFLeft P score b := by
  apply Finset.sum_le_sum
  intro z _
  by_cases h : score z ≤ a
  · simp [h, h.trans_lt hab]
  · simp [h]
    split_ifs <;> simp [P.nonneg z]

/-- Finite quantile transfer for the actual log-likelihood ratio, with both
sides of atoms accounted for. The same alternative CDF bracket applies to
randomized missed detection and the deterministic catalog convention. -/
theorem logLikelihoodBeta_bracket (α : ℝ) (N R : ProbDist Ω)
    (hN : ∀ z, 0 < N.pmf z) (hR : ∀ z, 0 < R.pmf z) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (lo hi : ℝ)
    (hlo : scoreCDF N (fun z => Real.log (R.pmf z / N.pmf z)) lo < 1 - α)
    (hhi : 1 - α < scoreCDFLeft N (fun z => Real.log (R.pmf z / N.pmf z)) hi) :
    let score := fun z => Real.log (R.pmf z / N.pmf z)
    scoreCDF R score lo ≤ randomizedBeta α N R ∧
      randomizedBeta α N R ≤ InfoTheory.Problems.CovertCommunicationSecondOrder.betaAlpha α N.pmf R.pmf ∧
      InfoTheory.Problems.CovertCommunicationSecondOrder.betaAlpha α N.pmf R.pmf ≤ scoreCDFLeft R score hi := by
  let ratio (z : Ω) := R.pmf z / N.pmf z
  let score (z : Ω) := Real.log (ratio z)
  have hr (z : Ω) : 0 < ratio z := div_pos (hR z) (hN z)
  obtain ⟨z, _, _, _, _, _, hAlt, _, _, hNull⟩ := randomizedBeta_likelihoodThreshold N R hN hα₀ hα₁
  have hle (x : Ω) : score x ≤ score z ↔ ratio x ≤ ratio z := Real.log_le_log_iff (hr x) (hr z)
  have hlt (x : Ω) : score x < score z ↔ ratio x < ratio z := Real.log_lt_log_iff (hr x) (hr z)
  have hNull' : 1 - α ≤ scoreCDF N score (score z) := by
    simpa only [scoreCDF, hle] using hNull
  have hAlt' : scoreCDFLeft R score (score z) ≤ randomizedBeta α N R := by
    simpa only [scoreCDFLeft, hlt] using hAlt
  have hL : lo < score z := by
    by_contra! h
    exact hlo.not_ge (hNull'.trans (scoreCDF_mono N score h))
  exact ⟨(scoreCDF_le_left_of_lt R score hL).trans hAlt', randomizedBeta_le_deterministic _ _ _ hα₀,
    deterministicBeta_le_leftCDF _ _ _ _ _ hhi.le⟩

/-- The logarithm of the sparse product density against the innocent product
law is exactly the sum of the single-letter log tilts used in Appendix A. -/
theorem referenceLogLikelihood_eq {Z I : Type*} [Fintype Z] [Fintype I]
    (Q₀ : ProbDist Z) (Q : I → ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z)
    (n : ℕ) (m : I → ℕ) (hs : ∀ z, |referenceScore Q₀ Q n m z| ≤ 1/2) (x : Fin n → Z) :
    Real.log ((iidDist (referenceMarginal Q₀ Q hQ₀ n m hs) n).pmf x / (iidDist Q₀ n).pmf x) =
      ∑ j, Real.log (1 + referenceScore Q₀ Q n m (x j)) := by
  change Real.log ((∏ j, Q₀.pmf (x j) * (1 + referenceScore Q₀ Q n m (x j))) /
    (∏ j, Q₀.pmf (x j))) = _
  rw [← Finset.prod_div_distrib]
  have he (j : Fin n) : Q₀.pmf (x j) * (1 + referenceScore Q₀ Q n m (x j)) / Q₀.pmf (x j) =
    1 + referenceScore Q₀ Q n m (x j) := mul_div_cancel_left₀ _ (hQ₀ _).ne'
  simp_rw [he]
  rw [Real.log_prod]
  exact fun j _ => ne_of_gt (by linarith [(abs_le.mp (hs (x j))).1])

private theorem iidDist_fullSupport {Z : Type*} [Fintype Z] (P : ProbDist Z)
    (hP : ∀ z, 0 < P.pmf z) (n : ℕ) (x : Fin n → Z) : 0 < (iidDist P n).pmf x := by
  change 0 < ∏ j, P.pmf (x j)
  exact Finset.prod_pos fun j _ => hP (x j)

private theorem referenceProduct_fullSupport {Z I : Type*} [Fintype Z] [Fintype I]
    (Q₀ : ProbDist Z) (Q : I → ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z)
    (n : ℕ) (m : I → ℕ) (hs : ∀ z, |referenceScore Q₀ Q n m z| ≤ 1/2) (x : Fin n → Z) :
    0 < (iidDist (referenceMarginal Q₀ Q hQ₀ n m hs) n).pmf x :=
  iidDist_fullSupport _ (fun z => mul_pos (hQ₀ z) (by linarith [(abs_le.mp (hs z)).1])) n x

/-- The finite Appendix A reduction from the two actual sparse-product
log-likelihood CDFs to missed detection. This applies to both test conventions
and includes possible likelihood ties. -/
theorem referenceBeta_bracket {Z I : Type*} [Fintype Z] [Fintype I]
    (Q₀ : ProbDist Z) (Q : I → ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z)
    (n : ℕ) (m : I → ℕ) (hs : ∀ z, |referenceScore Q₀ Q n m z| ≤ 1/2)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (lo hi : ℝ) :
    let N := iidDist Q₀ n
    let G := iidDist (referenceMarginal Q₀ Q hQ₀ n m hs) n
    let score (x : Fin n → Z) := ∑ j, Real.log (1 + referenceScore Q₀ Q n m (x j))
    scoreCDF N score lo < 1 - α → 1 - α < scoreCDFLeft N score hi →
      scoreCDF G score lo ≤ randomizedBeta α N G ∧
      randomizedBeta α N G ≤ InfoTheory.Problems.CovertCommunicationSecondOrder.betaAlpha α N.pmf G.pmf ∧
      InfoTheory.Problems.CovertCommunicationSecondOrder.betaAlpha α N.pmf G.pmf ≤ scoreCDFLeft G score hi := by
  intro N G score hlo hhi
  have hN : ∀ x, 0 < N.pmf x := iidDist_fullSupport Q₀ hQ₀ n
  have hG : ∀ x, 0 < G.pmf x := referenceProduct_fullSupport Q₀ Q hQ₀ n m hs
  have he : (fun x => Real.log (G.pmf x / N.pmf x)) = score := funext
    (referenceLogLikelihood_eq Q₀ Q hQ₀ n m hs)
  have hlo' : scoreCDF N (fun x => Real.log (G.pmf x / N.pmf x)) lo < 1 - α := by rwa [he]
  have hhi' : 1 - α < scoreCDFLeft N (fun x => Real.log (G.pmf x / N.pmf x)) hi := by rwa [he]
  simpa only [he] using logLikelihoodBeta_bracket α N G hN hG hα₀ hα₁ lo hi hlo' hhi'

private abbrev normalCDF := InfoTheory.Problems.CovertCommunicationSecondOrder.stdNormalCDF

private theorem normalPdf_integrable : Integrable (gaussianPdf1D 1) volume := by
  have he : gaussianPdf1D 1 = ProbabilityTheory.gaussianPDFReal 0 1 :=
    funext (gaussianPdf1D_eq_gaussianPDFReal (by norm_num))
  rw [he]
  exact ProbabilityTheory.integrable_gaussianPDFReal _ _

private theorem normalCDF_sub_eq {a b : ℝ} (hab : a ≤ b) :
    normalCDF b - normalCDF a = ∫ x in Set.Ioc a b, gaussianPdf1D 1 x := by
  change (∫ x, (Set.Iic b).indicator (gaussianPdf1D 1) x) -
    (∫ x, (Set.Iic a).indicator (gaussianPdf1D 1) x) = _
  rw [← integral_sub (normalPdf_integrable.indicator measurableSet_Iic)
    (normalPdf_integrable.indicator measurableSet_Iic), ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases ha : x ≤ a
  · have hb := ha.trans hab
    simp [ha, hb, not_lt_of_ge ha]
  · by_cases hb : x ≤ b
    · simp [ha, hb, lt_of_not_ge ha]
    · simp [ha, hb]

/-- Upper and lower Gaussian CDF increments on a bounded interval, using the
same standard normal CDF as the frozen missed-detection statement. -/
theorem normalCDF_increment_bounds {a b K : ℝ} (hab : a ≤ b) (ha : -K ≤ a) (hb : b ≤ K) :
    gaussianPdf1D 1 K * (b - a) ≤ normalCDF b - normalCDF a ∧
      normalCDF b - normalCDF a ≤ b - a := by
  have he (x : ℝ) : gaussianPdf1D 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    unfold gaussianPdf1D
    simp [one_div]
  have hLower (x : ℝ) (hx : x ∈ Set.Ioc a b) : gaussianPdf1D 1 K ≤ gaussianPdf1D 1 x := by
    have hK : 0 ≤ K := by linarith
    have hAbs : |x| ≤ K := abs_le.mpr ⟨ha.trans hx.1.le, hx.2.trans hb⟩
    have hsq : x ^ 2 ≤ K ^ 2 := by
      have hh := mul_nonneg (sub_nonneg.mpr hAbs) (add_nonneg hK (abs_nonneg x))
      nlinarith only [hh, sq_abs x]
    rw [he, he]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hUpper (x : ℝ) : gaussianPdf1D 1 x ≤ 1 := by
    rw [he]
    have hs : 1 ≤ Real.sqrt (2 * Real.pi) := by
      apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
      linarith [Real.pi_gt_three]
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
    have hexp : Real.exp (-x^2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])
    simpa using (mul_le_mul hinv hexp (Real.exp_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))
  have hconst (c : ℝ) : ∫ _ in Set.Ioc a b, c = (b - a) * c := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul]
  rw [normalCDF_sub_eq hab]
  exact ⟨by
    rw [mul_comm, ← hconst]
    exact setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc])) normalPdf_integrable.integrableOn
      measurableSet_Ioc hLower, by
    have hs : volume (Set.Ioc a b) ≠ ⊤ := by simp [Real.volume_Ioc]
    have h := setIntegral_mono_on normalPdf_integrable.integrableOn
      (integrableOn_const (C := (1 : ℝ)) hs) measurableSet_Ioc (fun x _ => hUpper x)
    simpa only [hconst, mul_one] using h⟩

private theorem normalCDF_strictMono : StrictMono normalCDF := by
  intro a b hab
  have h := (normalCDF_increment_bounds hab.le (K := |a| + |b|)
    (by linarith [neg_abs_le a, abs_nonneg b]) (by linarith [le_abs_self b, abs_nonneg a])).1
  exact sub_pos.mp ((mul_pos (gaussianPdf1D_pos (by norm_num) _) (sub_pos.mpr hab)).trans_le h)

private theorem normalCDF_continuous : Continuous normalCDF := by
  have hLip : LipschitzWith 1 normalCDF := LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr (normalCDF_strictMono.monotone hab)),
        abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]
      exact (normalCDF_increment_bounds hab (K := |a| + |b|)
        (by linarith [neg_abs_le a, abs_nonneg b]) (by linarith [le_abs_self b, abs_nonneg a])).2
    · rw [abs_of_nonneg (sub_nonneg.mpr (normalCDF_strictMono.monotone hba)),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      exact (normalCDF_increment_bounds hba (K := |a| + |b|)
        (by linarith [neg_abs_le b, abs_nonneg a]) (by linarith [le_abs_self a, abs_nonneg b])).2
  exact hLip.continuous

private theorem normalCDF_eq_cdf (t : ℝ) :
    normalCDF t = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t := by
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
    ProbabilityTheory.gaussianReal_apply_eq_integral _ (by norm_num)]
  have hf : gaussianPdf1D 1 = ProbabilityTheory.gaussianPDFReal 0 1 :=
    funext (gaussianPdf1D_eq_gaussianPDFReal (by norm_num))
  change (∫ x, (Set.Iic t).indicator (gaussianPdf1D 1) x) = _
  rw [integral_indicator measurableSet_Iic, hf, ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x

/-- The false-alarm quantile from the catalog solves the Gaussian CDF equation
used in the missed-detection reference estimate. -/
theorem gaussQinv_cdf {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    normalCDF (InfoTheory.Problems.CovertCommunicationSecondOrder.gaussQinv α) = 1 - α := by
  have heq : normalCDF = (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) : ℝ → ℝ) :=
    funext normalCDF_eq_cdf
  have hbot : Tendsto normalCDF atBot (𝓝 0) :=
    heq.symm ▸ ProbabilityTheory.tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1)
  have htop : Tendsto normalCDF atTop (𝓝 1) :=
    heq.symm ▸ ProbabilityTheory.tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1)
  obtain ⟨a, ha⟩ := (hbot.eventually_lt_const (by linarith : 0 < 1 - α)).exists
  obtain ⟨b, hb⟩ := (htop.eventually_const_lt (by linarith : 1 - α < 1)).exists
  have hab : a ≤ b := normalCDF_strictMono.le_iff_le.mp (ha.trans hb).le
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab normalCDF_continuous.continuousOn
    (show 1 - α ∈ Set.Icc (normalCDF a) (normalCDF b) from ⟨ha.le, hb.le⟩)
  unfold InfoTheory.Problems.CovertCommunicationSecondOrder.gaussQinv
  have he : {s : ℝ | 1 - α ≤ normalCDF s} = Set.Ici x := by
    ext y
    change (1 - α ≤ normalCDF y) ↔ x ≤ y
    rw [← hx]
    exact normalCDF_strictMono.le_iff_le
  rwa [he, csInf_Ici]

/-- The missed-detection Gaussian approximation follows quantitatively from
uniform error bounds on the two actual standardized log-likelihood CDFs.
This proves the quantile step without assuming a continuous finite-block law. -/
theorem referenceBeta_gaussian_error {Z I : Type*} [Fintype Z] [Fintype I]
    (Q₀ : ProbDist Z) (Q : I → ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z)
    (n : ℕ) (m : I → ℕ) (hs : ∀ z, |referenceScore Q₀ Q n m z| ≤ 1/2)
    {α r η : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (t : ℝ) (ht : normalCDF t = 1 - α)
    (_hr : 0 < r) (hη : 0 < η) (hsmall : 2 * η ≤ gaussianPdf1D 1 (|t| + 1)) :
    let N := iidDist Q₀ n
    let G := iidDist (referenceMarginal Q₀ Q hQ₀ n m hs) n
    let score (x : Fin n → Z) := ∑ j, Real.log (1 + referenceScore Q₀ Q n m (x j))
    let threshold (u : ℝ) := r * u - r ^ 2 / 2
    let d := 2 * η / gaussianPdf1D 1 (|t| + 1)
    |scoreCDF N score (threshold (t - d)) - normalCDF (t - d)| ≤ η →
    |scoreCDFLeft N score (threshold (t + d)) - normalCDF (t + d)| ≤ η →
    |scoreCDF G score (threshold (t - d)) - normalCDF (t - d - r)| ≤ η →
    |scoreCDFLeft G score (threshold (t + d)) - normalCDF (t + d - r)| ≤ η →
    |randomizedBeta α N G - normalCDF (t - r)| ≤ η + 2 * η / gaussianPdf1D 1 (|t| + 1) ∧
    |InfoTheory.Problems.CovertCommunicationSecondOrder.betaAlpha α N.pmf G.pmf - normalCDF (t - r)| ≤
      η + 2 * η / gaussianPdf1D 1 (|t| + 1) := by
  intro N G score threshold d hNc hNl hGc hGl
  let K := |t| + 1
  let p := gaussianPdf1D 1 K
  have hp : 0 < p := gaussianPdf1D_pos (by norm_num) _
  have hd : 0 < d := div_pos (by linarith) hp
  have hdu : d ≤ 1 := (div_le_iff₀ hp).2 (by simpa [p, K] using hsmall)
  have hdp : p * d = 2 * η := by dsimp [d]; rw [mul_comm, div_mul_cancel₀ _ hp.ne']
  have hL := normalCDF_increment_bounds (a := t - d) (b := t) (K := K)
    (by linarith) (by dsimp [K]; linarith [neg_abs_le t]) (by dsimp [K]; linarith [le_abs_self t])
  have hU := normalCDF_increment_bounds (a := t) (b := t + d) (K := K)
    (by linarith) (by dsimp [K]; linarith [neg_abs_le t]) (by dsimp [K]; linarith [le_abs_self t])
  have hnLo : scoreCDF N score (threshold (t - d)) < 1 - α := by
    have h := (abs_le.mp hNc).2
    have hL' : p * (t - (t - d)) ≤ normalCDF t - normalCDF (t - d) := hL.1
    rw [show t - (t - d) = d by ring, hdp, ht] at hL'
    linarith
  have hnHi : 1 - α < scoreCDFLeft N score (threshold (t + d)) := by
    have h := (abs_le.mp hNl).1
    have hU' : p * (t + d - t) ≤ normalCDF (t + d) - normalCDF t := hU.1
    rw [show t + d - t = d by ring, hdp, ht] at hU'
    linarith
  obtain ⟨hRL, hRD, hDU⟩ := referenceBeta_bracket Q₀ Q hQ₀ n m hs hα₀ hα₁
    (threshold (t - d)) (threshold (t + d)) hnLo hnHi
  have ha₁ : t - d - r ≤ t - r := by linarith
  have ha₂ : t - r ≤ t + d - r := by linarith
  have hLalt := (normalCDF_increment_bounds ha₁
    (K := |t - d - r| + |t - r|) (by linarith [neg_abs_le (t - d - r), abs_nonneg (t - r)])
    (by linarith [le_abs_self (t - r), abs_nonneg (t - d - r)])).2
  have hUalt := (normalCDF_increment_bounds ha₂
    (K := |t - r| + |t + d - r|) (by linarith [neg_abs_le (t - r), abs_nonneg (t + d - r)])
    (by linarith [le_abs_self (t + d - r), abs_nonneg (t - r)])).2
  have hlo := (abs_le.mp hGc).1
  have hhi := (abs_le.mp hGl).2
  change |randomizedBeta α N G - normalCDF (t - r)| ≤ η + d ∧
    |InfoTheory.Problems.CovertCommunicationSecondOrder.betaAlpha α N.pmf G.pmf - normalCDF (t - r)| ≤ η + d
  rw [abs_le, abs_le]
  constructor <;> constructor <;> linarith

private theorem finiteTV_eq_logLikelihoodCDF (N R : ProbDist Ω)
    (hN : ∀ z, 0 < N.pmf z) (hR : ∀ z, 0 < R.pmf z) :
    let score := fun z => Real.log (R.pmf z / N.pmf z)
    finiteTV R.pmf N.pmf = scoreCDF N score 0 - scoreCDF R score 0 := by
  dsimp only
  rw [finiteTV_eq_null_shortfall, scoreCDF, scoreCDF, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  have he : Real.log (R.pmf z / N.pmf z) ≤ 0 ↔ R.pmf z ≤ N.pmf z := by
    rw [← Real.log_one, Real.log_le_log_iff (div_pos (hR z) (hN z)) (by norm_num), div_le_iff₀ (hN z), one_mul]
  simp only [he]
  by_cases h : R.pmf z ≤ N.pmf z
  · simp [h, max_eq_left (sub_nonneg.mpr h)]
  · simp [h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

theorem normalCDF_neg (t : ℝ) : normalCDF (-t) = 1 - normalCDF t := by
  let μ := ProbabilityTheory.gaussianReal 0 1
  have hm : μ.map Neg.neg = μ := by
    simpa [μ] using (ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1))
  have he : Neg.neg ⁻¹' Set.Iic (-t) = Set.Ici t := by
    ext x
    simp
  have h : μ (Set.Iic (-t)) = μ (Set.Ici t) := by
    conv_lhs => rw [← hm]
    rw [Measure.map_apply measurable_neg measurableSet_Iic, he]
  have : NullSingletonClass μ := ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num)
  have h' : μ (Set.Ici t) = μ (Set.Ioi t) := (measure_congr (μ := μ) Ioi_ae_eq_Ici).symm
  have hcomp := probReal_compl_eq_one_sub (μ := μ) (measurableSet_Iic (a := t))
  simp only [Set.compl_Iic] at hcomp
  rw [normalCDF_eq_cdf, normalCDF_eq_cdf, ProbabilityTheory.cdf_eq_real,
    ProbabilityTheory.cdf_eq_real, measureReal_def, h, h']
  exact hcomp

/-- The TV Gaussian approximation follows from two CDF estimates at the same
likelihood threshold. The estimates are on the actual product laws, and ties
at log likelihood zero cancel exactly. -/
theorem referenceTV_gaussian_error {Z I : Type*} [Fintype Z] [Fintype I]
    (Q₀ : ProbDist Z) (Q : I → ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z)
    (n : ℕ) (m : I → ℕ) (hs : ∀ z, |referenceScore Q₀ Q n m z| ≤ 1/2) (r η : ℝ) :
    let N := iidDist Q₀ n
    let G := iidDist (referenceMarginal Q₀ Q hQ₀ n m hs) n
    let score (x : Fin n → Z) := ∑ j, Real.log (1 + referenceScore Q₀ Q n m (x j))
    |scoreCDF N score 0 - normalCDF (r / 2)| ≤ η →
    |scoreCDF G score 0 - normalCDF (-(r / 2))| ≤ η →
    |finiteTV G.pmf N.pmf - (2 * normalCDF (r / 2) - 1)| ≤ 2 * η := by
  intro N G score hNcdf hGcdf
  have hN : ∀ x, 0 < N.pmf x := iidDist_fullSupport Q₀ hQ₀ n
  have hG : ∀ x, 0 < G.pmf x := referenceProduct_fullSupport Q₀ Q hQ₀ n m hs
  have he : (fun x => Real.log (G.pmf x / N.pmf x)) = score := funext
    (referenceLogLikelihood_eq Q₀ Q hQ₀ n m hs)
  have hTV : finiteTV G.pmf N.pmf = scoreCDF N score 0 - scoreCDF G score 0 := by
    simpa only [he] using finiteTV_eq_logLikelihoodCDF N G hN hG
  rw [normalCDF_neg, abs_le] at hGcdf
  rw [hTV, abs_le]
  rcases abs_le.mp hNcdf with ⟨h₁, h₂⟩
  rcases hGcdf with ⟨h₃, h₄⟩
  constructor <;> linarith

end

run_cmd do
  for result in #[``randomizedBeta_likelihoodThreshold, ``randomizedBeta_le_deterministic, ``logLikelihoodBeta_bracket, ``referenceLogLikelihood_eq, ``referenceBeta_bracket, ``normalCDF_increment_bounds, ``gaussQinv_cdf, ``referenceBeta_gaussian_error, ``referenceTV_gaussian_error, ``normalCDF_neg] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
