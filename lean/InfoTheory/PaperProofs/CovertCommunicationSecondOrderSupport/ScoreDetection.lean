import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ScoreTest
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.TestingBounds

/-! Finite power bounds for the deterministic threshold in the TV and MD converses. -/

open InfoTheory InfoTheory.Bridge Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder (betaAlpha)

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Ω Z : Type*} [Fintype Ω] [Fintype Z] {α δ : ℝ}

/-- A total variation budget controls excess power even with randomized rejection. -/
theorem randomizedBeta_ge_of_finiteTV (N R : ProbDist Ω) (hα : 0 ≤ α)
    (htv : finiteTV R.pmf N.pmf ≤ δ) :
    1 - α - δ ≤ randomizedBeta α N R := by
  apply le_csInf
  · exact ⟨1, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, by simpa using hα,
      by simp [R.sum_one]⟩
  rintro _ ⟨ψ, hψ, hsize, rfl⟩
  have h := randomizedTest_power_excess_le R N ψ (fun y => (hψ y).1)
    (fun y => (hψ y).2) zero_le_one hsize
  simp only [one_mul, sub_self, mul_zero, zero_add, ← finiteTV_eq_null_shortfall] at h
  simp only [sub_mul, one_mul, sum_sub_distrib, R.sum_one]
  linarith only [h, htv]

/-- The same bound for the deterministic acceptance convention. -/
theorem betaAlpha_ge_of_finiteTV (N R : ProbDist Ω) (hα : 0 ≤ α)
    (htv : finiteTV R.pmf N.pmf ≤ δ) :
    1 - α - δ ≤ betaAlpha α N.pmf R.pmf :=
  (randomizedBeta_ge_of_finiteTV N R hα htv).trans (randomizedBeta_le_deterministic α N R hα)

/-- The strict rejection threshold accepts the null on ties. Thus its power
cannot exceed the permitted size plus the MD budget. -/
theorem scoreTest_power_le_of_betaAlpha (W : DMC Bool Z) (n w : ℕ) (t : ℝ)
    (N R : ProbDist (Fin n → Z))
    (hcover : 1 - α - δ ≤ betaAlpha α N.pmf R.pmf)
    (hnull : (∑ y, N.pmf y * scoreTest W n w t y) ≤ α) :
    (∑ y, R.pmf y * scoreTest W n w t y) ≤ α + δ := by
  let score (y : Fin n → Z) := ∑ i, Real.log (1 + referenceScore (dmcRow W false)
    (fun _ : Unit => dmcRow W true) n (fun _ => w) (y i))
  have hmiss : betaAlpha α N.pmf R.pmf ≤ scoreCDF R score t := by
    unfold betaAlpha
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨T, _, rfl⟩
      exact sum_nonneg fun y _ => by split_ifs <;> simp [R.nonneg y]
    refine ⟨fun y => decide (score y ≤ t), ?_, ?_⟩
    · refine le_trans ?_ hnull
      refine sum_le_sum fun y _ => ?_
      change (if decide (score y ≤ t) then 0 else N.pmf y) ≤
        N.pmf y * (if t < score y then 1 else 0)
      rcases le_or_gt (score y) t with h|h
      · simp [h, not_lt.mpr h]
      · simp [h, not_le.mpr h]
    · simp only [scoreCDF, decide_eq_true_eq]
  rw [scoreTest_power]
  change 1 - scoreCDF R score t ≤ α + δ
  linarith only [hcover, hmiss]

run_cmd do
  for result in #[``randomizedBeta_ge_of_finiteTV, ``betaAlpha_ge_of_finiteTV,
      ``scoreTest_power_le_of_betaAlpha] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
