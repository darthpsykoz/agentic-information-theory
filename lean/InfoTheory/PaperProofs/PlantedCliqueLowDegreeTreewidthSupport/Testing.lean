import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Laws
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Topology.Algebra.Order.Field

/-! Chebyshev midpoint tests for planted graph laws and subspace separation ratios. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Finset Filter
open scoped Topology

noncomputable def graphVariance {n : ℕ} (P : ProbDist (GraphSample n))
    (f : GraphSample n → ℝ) : ℝ := graphMean P fun G => (f G - graphMean P f)^2

noncomputable def meanGap {n : ℕ} (P Q : ProbDist (GraphSample n)) (f : GraphSample n → ℝ) : ℝ :=
  graphMean P f - graphMean Q f

noncomputable def momentRatio {n : ℕ} (P Q : ProbDist (GraphSample n))
    (f : GraphSample n → ℝ) : ℝ :=
  (meanGap P Q f)^2 / max (graphVariance Q f) (graphVariance P f)

noncomputable def midpointError {n : ℕ} (P Q : ProbDist (GraphSample n))
    (f : GraphSample n → ℝ) : ℝ := by
  classical
  let τ := (graphMean P f + graphMean Q f) / 2
  exact (∑ G, if τ ≤ f G then Q.pmf G else 0) + (∑ G, if f G < τ then P.pmf G else 0)

private theorem midpointError_nonnegative {n : ℕ} (P Q : ProbDist (GraphSample n))
    (f : GraphSample n → ℝ) : 0 ≤ midpointError P Q f := by
  unfold midpointError
  exact add_nonneg (sum_nonneg fun G _ => by split_ifs; exact Q.nonneg G; rfl)
    (sum_nonneg fun G _ => by split_ifs; exact P.nonneg G; rfl)

theorem chebyshev_midpoint {n : ℕ} (P Q : ProbDist (GraphSample n)) (f : GraphSample n → ℝ)
    (hd : 0 < meanGap P Q f) (_hr : 0 < momentRatio P Q f) :
    midpointError P Q f ≤ 8 / momentRatio P Q f := by
  classical
  let d := meanGap P Q f / 2
  let τ := (graphMean P f + graphMean Q f) / 2
  have hd₀ : 0 < d := half_pos hd
  have hdQ : d^2 * (∑ G, if τ ≤ f G then Q.pmf G else 0) ≤ graphVariance Q f := by
    rw [mul_sum]
    apply sum_le_sum
    intro G hG
    by_cases h : τ ≤ f G
    · rw [if_pos h]
      have hb : d ≤ f G - graphMean Q f := by dsimp [d, τ, meanGap] at *; linarith
      have hs := (sq_le_sq₀ hd₀.le (hd₀.le.trans hb)).2 hb
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hs (Q.nonneg G)
    · rw [if_neg h, mul_zero]
      exact mul_nonneg (Q.nonneg G) (sq_nonneg _)
  have hdP : d^2 * (∑ G, if f G < τ then P.pmf G else 0) ≤ graphVariance P f := by
    rw [mul_sum]
    apply sum_le_sum
    intro G hG
    by_cases h : f G < τ
    · rw [if_pos h]
      have hb : d ≤ graphMean P f - f G := by dsimp [d, τ, meanGap] at *; linarith
      have hs := (sq_le_sq₀ hd₀.le (hd₀.le.trans hb)).2 hb
      change d^2 * P.pmf G ≤ P.pmf G * (f G - graphMean P f)^2
      rw [show f G - graphMean P f = -(graphMean P f - f G) by ring, neg_sq]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hs (P.nonneg G)
    · rw [if_neg h, mul_zero]
      exact mul_nonneg (P.nonneg G) (sq_nonneg _)
  let V := max (graphVariance Q f) (graphVariance P f)
  have he : d^2 * midpointError P Q f ≤ 2*V := by
    unfold midpointError
    change d^2 * ((∑ G, if τ ≤ f G then Q.pmf G else 0) +
      (∑ G, if f G < τ then P.pmf G else 0)) ≤ _
    rw [mul_add]
    linarith [hdQ, hdP, (le_max_left (graphVariance Q f) (graphVariance P f)),
      (le_max_right (graphVariance Q f) (graphVariance P f))]
  rw [show momentRatio P Q f = (meanGap P Q f)^2/V from rfl,
    div_div_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hd)]
  dsimp [d] at he
  nlinarith only [he]

private theorem mean_neg {n : ℕ} (P : ProbDist (GraphSample n)) (f : GraphSample n → ℝ) :
    graphMean P (-f) = -graphMean P f := by
  simp [graphMean, mul_neg, ← sum_neg_distrib]

private theorem variance_neg {n : ℕ} (P : ProbDist (GraphSample n)) (f : GraphSample n → ℝ) :
    graphVariance P (-f) = graphVariance P f := by
  unfold graphVariance
  rw [mean_neg]
  simp only [Pi.neg_apply, neg_sub_neg]
  congr 1
  funext G
  ring

private theorem gap_neg {n : ℕ} (P Q : ProbDist (GraphSample n)) (f : GraphSample n → ℝ) :
    meanGap P Q (-f) = -meanGap P Q f := by
  unfold meanGap
  rw [mean_neg, mean_neg]
  ring

private theorem moment_neg {n : ℕ} (P Q : ProbDist (GraphSample n)) (f : GraphSample n → ℝ) :
    momentRatio P Q (-f) = momentRatio P Q f := by
  rw [momentRatio, gap_neg, neg_sq, variance_neg, variance_neg, momentRatio]

noncomputable def subspaceRatio {n : ℕ} (P Q : ProbDist (GraphSample n))
    (F : Submodule ℝ (GraphSample n → ℝ)) : ℝ :=
  sSup {r | ∃ f ∈ F, (¬ ∃ c : ℝ, f = fun _ => c) ∧ momentRatio P Q f = r}

private theorem test_of_positive_subspaceRatio {n : ℕ} (P Q : ProbDist (GraphSample n))
    (F : Submodule ℝ (GraphSample n → ℝ)) (hr : 0 < subspaceRatio P Q F) :
    ∃ f ∈ F, midpointError P Q f ≤ 16 / subspaceRatio P Q F := by
  let A : Set ℝ := {r | ∃ f ∈ F, (¬ ∃ c : ℝ, f = fun _ => c) ∧ momentRatio P Q f = r}
  change 0 < sSup A at hr
  have hne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h, Real.sSup_empty] at hr
    exact (lt_irrefl _) hr
  obtain ⟨_,⟨f,hF,_,rfl⟩,hf⟩ := exists_lt_of_lt_csSup hne (show sSup A / 2 < sSup A by linarith)
  have hf₀ : 0 < momentRatio P Q f := (half_pos hr).trans hf
  have hg : meanGap P Q f ≠ 0 := by
    intro hz
    simp [momentRatio,hz] at hf₀
  have hbound : 8 / momentRatio P Q f ≤ 16 / subspaceRatio P Q F := by
    change 8 / momentRatio P Q f ≤ 16 / sSup A
    have h := (div_le_div_iff₀ hf₀ hr).2 (show 8 * sSup A ≤ 16 * momentRatio P Q f by linarith)
    exact h
  cases lt_or_gt_of_ne hg with
  | inl h =>
    refine ⟨-f,F.neg_mem hF,?_⟩
    have hpos : 0 < meanGap P Q (-f) := by rw [gap_neg]; exact neg_pos.mpr h
    have hratio : 0 < momentRatio P Q (-f) := by rwa [moment_neg]
    have he := chebyshev_midpoint P Q (-f) hpos hratio
    rw [moment_neg] at he
    exact he.trans hbound
  | inr h => exact ⟨f,hF,(chebyshev_midpoint P Q f h hf₀).trans hbound⟩

theorem midpoint_tests_of_ratio_tendsto {P Q : (n : ℕ) → ProbDist (GraphSample n)}
    (F : (n : ℕ) → Submodule ℝ (GraphSample n → ℝ))
    (h : Tendsto (fun n => subspaceRatio (P n) (Q n) (F n)) atTop atTop) :
    ∃ f : (n : ℕ) → GraphSample n → ℝ, (∀ n, f n ∈ F n) ∧
      Tendsto (fun n => midpointError (P n) (Q n) (f n)) atTop (𝓝 0) := by
  classical
  have hw (n : ℕ) : ∃ f ∈ F n, 0 < subspaceRatio (P n) (Q n) (F n) →
      midpointError (P n) (Q n) f ≤ 16 / subspaceRatio (P n) (Q n) (F n) := by
    by_cases hpos : 0 < subspaceRatio (P n) (Q n) (F n)
    · obtain ⟨f,hf,he⟩ := test_of_positive_subspaceRatio (P n) (Q n) (F n) hpos
      exact ⟨f,hf,fun _ => he⟩
    · exact ⟨0,(F n).zero_mem,fun h => (hpos h).elim⟩
  choose f hf he using hw
  refine ⟨f,hf,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h.const_div_atTop 16)
  · exact Eventually.of_forall fun n => midpointError_nonnegative (P n) (Q n) (f n)
  · filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn using he n hn

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
