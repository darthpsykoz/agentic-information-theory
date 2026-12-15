import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.TestingMaximum
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.TestingConverse
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.DetectionRound
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.DetectionApproximation
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellConstraint
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ScoreDetection
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ScoreTest
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.PowerShortfall
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.DetectionMargin
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.SymmetricPower
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FlipMono
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FlipBound
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.CodePower
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.TestingAchievability
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeyedTransfer
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellTesting
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShiftMargin
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShiftRound
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeyedAsymptotics
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.RateExpansion
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellNullKL
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellExistence
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellRound
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeyedConverse
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.PermutationKey
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.RateUpper
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.SharpWeight
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MLReliability
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.RivalError
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellML
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.RivalTail
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.RivalProjection
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.WordScores
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.SparseComparison
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.SeriesTail
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.InjectionGap
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.InjectionMean
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.SubsetExpansion
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.BinaryApproximation
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellSeries
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellMoments
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ScoreIntervals
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.InverseMoment
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.DensityContinuity
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.WeightShortfall
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellExpurgation
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellRatio
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellOverlap
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MixtureExpansion
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MixtureInverse
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MixtureKL
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.Geometry
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageTV
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceCDF
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceKL
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceTesting
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MarginalKL
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.TestingBounds
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.WardenMarginal
import InfoTheory.Bridge.Mathlib

/-! Projection geometry and average-error coding for finite warden channels. -/

open scoped BigOperators InnerProductSpace
open Set InfoTheory

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {I Y Z : Type*} [Fintype I] [Fintype Y] [Fintype Z]

/-- Multiplication by the square root of the innocent probability makes the
weighted inner product Euclidean. -/
noncomputable def weightedCoordinates (Q₀ : ProbDist Z) (f : Z → ℝ) : EuclideanSpace ℝ Z :=
  WithLp.toLp 2 (fun z => Real.sqrt (Q₀.pmf z) * f z)

theorem weightedCoordinates_inner (Q₀ : ProbDist Z) (f g : Z → ℝ) :
    ⟪weightedCoordinates Q₀ f, weightedCoordinates Q₀ g⟫_ℝ =
      ∑ z, Q₀.pmf z * f z * g z := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro z _
  change (Real.sqrt (Q₀.pmf z) * g z) * (Real.sqrt (Q₀.pmf z) * f z) =
    Q₀.pmf z * f z * g z
  calc
    _ = Real.sqrt (Q₀.pmf z) ^ 2 * f z * g z := by ring
    _ = _ := by rw [Real.sq_sqrt (Q₀.nonneg z)]

/-- The zero-mean subspace of the weighted Euclidean realization of `L²(Q₀)`. -/
noncomputable def wardenSpace (Q₀ : ProbDist Z) : Submodule ℝ (EuclideanSpace ℝ Z) :=
  (Submodule.span ℝ {weightedCoordinates Q₀ (fun _ => 1)})ᗮ

theorem weightedCoordinates_centered (Q₀ : ProbDist Z) (f : Z → ℝ) :
    weightedCoordinates Q₀ f ∈ wardenSpace Q₀ ↔ ∑ z, Q₀.pmf z * f z = 0 := by
  rw [wardenSpace, Submodule.mem_orthogonal_singleton_iff_inner_right,
    weightedCoordinates_inner]
  simp

/-- Every centered Euclidean coordinate vector comes from a centered weighted
function when the innocent law has full support. -/
theorem weightedCoordinates_centered_surjective (Q₀ : ProbDist Z)
    (hQ₀ : ∀ z, 0 < Q₀.pmf z) (x : wardenSpace Q₀) :
    ∃ f : Z → ℝ, (∑ z, Q₀.pmf z * f z = 0) ∧
      weightedCoordinates Q₀ f = (x : EuclideanSpace ℝ Z) := by
  let f : Z → ℝ := fun z => (x : EuclideanSpace ℝ Z) z / Real.sqrt (Q₀.pmf z)
  have he : weightedCoordinates Q₀ f = (x : EuclideanSpace ℝ Z) := by
    apply PiLp.ext
    intro z
    change Real.sqrt (Q₀.pmf z) * ((x : EuclideanSpace ℝ Z) z / Real.sqrt (Q₀.pmf z)) = _
    field_simp [(Real.sqrt_pos.mpr (hQ₀ z)).ne']
  exact ⟨f, (weightedCoordinates_centered Q₀ f).mp (he.symm ▸ x.property), he⟩

/-- The paper's active direction `Q/Q₀ - 1` in the weighted Hilbert space. -/
noncomputable def activeDirection (Q₀ Q : ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z) :
    wardenSpace Q₀ :=
  ⟨weightedCoordinates Q₀ (fun z => Q.pmf z / Q₀.pmf z - 1),
    (weightedCoordinates_centered _ _).mpr (by
      have he z : Q₀.pmf z * (Q.pmf z / Q₀.pmf z - 1) = Q.pmf z - Q₀.pmf z := by
        field_simp [(hQ₀ z).ne']
      simp [he, Finset.sum_sub_distrib, Q.sum_one, Q₀.sum_one])⟩

private theorem activeDirection_apply (Q₀ Q : ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z) (z : Z) :
    ((activeDirection Q₀ Q hQ₀ : wardenSpace Q₀) : EuclideanSpace ℝ Z) z =
      (Q.pmf z - Q₀.pmf z) / Real.sqrt (Q₀.pmf z) := by
  change Real.sqrt (Q₀.pmf z) * (Q.pmf z / Q₀.pmf z - 1) =
    (Q.pmf z - Q₀.pmf z) / Real.sqrt (Q₀.pmf z)
  have hs := Real.sqrt_pos.mpr (hQ₀ z)
  field_simp [hs.ne', (hQ₀ z).ne']
  rw [Real.sq_sqrt (Q₀.nonneg z)]

private theorem activeDirection_nonredundant (Q₀ : ProbDist Z) (Q : I → ProbDist Z)
    (hQ₀ : ∀ z, 0 < Q₀.pmf z)
    (hnon : Q₀.pmf ∉ convexHull ℝ (range fun i => (Q i).pmf)) :
    0 ∉ convexHull ℝ (range fun i => activeDirection Q₀ (Q i) hQ₀) := by
  intro hz
  rw [convexHull_range_eq_exists_affineCombination] at hz
  obtain ⟨s, w, hw, hsum, he⟩ := hz
  apply hnon
  rw [convexHull_range_eq_exists_affineCombination]
  refine ⟨s, w, hw, hsum, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at he ⊢
  funext z
  let eval : wardenSpace Q₀ →ₗ[ℝ] ℝ :=
    (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Z => ℝ) z).comp (wardenSpace Q₀).subtype
  have hc := congrArg eval he
  simp only [map_sum, map_smul, map_zero, smul_eq_mul, eval, LinearMap.comp_apply, Submodule.subtype_apply,
    PiLp.projₗ_apply, activeDirection_apply] at hc
  have hs := Real.sqrt_pos.mpr (hQ₀ z)
  have hrewrite i : w i * (((Q i).pmf z - Q₀.pmf z) / Real.sqrt (Q₀.pmf z)) =
      (w i * (Q i).pmf z - w i * Q₀.pmf z) / Real.sqrt (Q₀.pmf z) := by ring
  simp_rw [hrewrite] at hc
  rw [← Finset.sum_div, div_eq_zero_iff, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum,
    one_mul, sub_eq_zero] at hc
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc.resolve_right hs.ne'

/-- Proposition 1, projection geometry and the optimal composition face for the
actual finite channel rows, with KL divergences in nats. -/
theorem channelProjectionGeometry (P₀ : ProbDist Y) (P : I → ProbDist Y)
    (Q₀ : ProbDist Z) (Q : I → ProbDist Z)
    (hP₀ : ∀ y, 0 < P₀.pmf y) (hQ₀ : ∀ z, 0 < Q₀.pmf z)
    (hnon : Q₀.pmf ∉ convexHull ℝ (range fun i => (Q i).pmf))
    (hd : ∃ i, 0 < klNats (P i) P₀) :
    ProjectionGeometry (fun i => activeDirection Q₀ (Q i) hQ₀)
      (fun i => klNats (P i) P₀) := by
  apply projectionGeometry _ _ _ hd (activeDirection_nonredundant Q₀ Q hQ₀ hnon)
  intro i
  exact mul_nonneg (Real.log_nonneg (by norm_num))
    (InfoTheory.Bridge.klDivergence_nonneg _ _ (fun y hy => ((hP₀ y).ne' hy).elim))


/-- Theorem 6(2), the positive linear-rate result for average error with a
total-variation budget strictly above one minus the error budget. -/
theorem averageErrorTV_linearRate [DecidableEq Y] (W : WiretapChannel Bool Y Z)
    (hD : 0 < klNats (Bridge.dmcRow (Bridge.wiretapBobChannel W) true)
      (Bridge.dmcRow (Bridge.wiretapBobChannel W) false))
    {ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hδ : 1-ε < δ) (hδ₁ : δ < 1) :
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N,
      c * n ≤ Real.log
        (averageCovertMax (Bridge.wiretapBobChannel W) (Bridge.wiretapEveChannel W) n ε
          (fun Q => finiteTV Q (innocentWardenLaw (Bridge.wiretapEveChannel W) n) ≤ δ)) := by
  let B := Bridge.wiretapBobChannel W
  have hB : ∃ y, B.trans true y ≠ B.trans false y := by
    by_contra! he
    rw [klNats_eq_sum] at hD
    have hzero (y : Y) :
        (if (Bridge.dmcRow B true).pmf y ≤ 0 then 0 else
          (Bridge.dmcRow B true).pmf y * Real.log
            ((Bridge.dmcRow B true).pmf y / (Bridge.dmcRow B false).pmf y)) = 0 := by
      change (if B.trans true y ≤ 0 then 0 else
        B.trans true y * Real.log (B.trans true y / B.trans false y)) = 0
      rw [he y]
      split_ifs with h
      · rfl
      · simp [div_self (ne_of_gt (lt_of_not_ge h))]
    simp_rw [show Bridge.wiretapBobChannel W = B from rfl, hzero, Finset.sum_const_zero] at hD
    exact (lt_irrefl 0) hD
  exact averageErrorTV_max_linearRate_of_distinct_rows B (Bridge.wiretapEveChannel W)
    hB hε₀ hε₁ hδ hδ₁

/-- The zero-divergence case of Theorem 6(1). The bound holds for arbitrary
covertness criteria and any number of shared key values. -/
theorem averageError_message_bound_zero_divergence [DecidableEq Y]
    (W : WiretapChannel Bool Y Z)
    (habs : AbsCont (Bridge.dmcRow (Bridge.wiretapBobChannel W) true)
      (Bridge.dmcRow (Bridge.wiretapBobChannel W) false))
    (hD : klNats (Bridge.dmcRow (Bridge.wiretapBobChannel W) true)
      (Bridge.dmcRow (Bridge.wiretapBobChannel W) false) = 0)
    (n : ℕ) {ε : ℝ} (hε : ε < 1) (Cover : ((Fin n → Z) → ℝ) → Prop) :
    averageCovertMax (Bridge.wiretapBobChannel W) (Bridge.wiretapEveChannel W) n ε Cover ≤
      (1-ε)⁻¹ := by
  have hd := (mul_eq_zero.mp hD).resolve_left (Real.log_pos (by norm_num)).ne'
  have he := (Bridge.klDivergence_eq_zero_iff _ _ habs).mp hd
  exact averageCovertMax_of_equal_rows (Bridge.wiretapBobChannel W) (Bridge.wiretapEveChannel W)
    (fun y => congrArg (fun P : ProbDist Y => P.pmf y) he) n hε Cover

run_cmd do
  for result in #[``projectionGeometry, ``weightedCoordinates_inner, ``weightedCoordinates_centered,
      ``weightedCoordinates_centered_surjective, ``klNats_eq_sum, ``channelProjectionGeometry,
      ``averageErrorTV_linearRate_of_distinct_rows, ``avgError_of_equal_rows,
      ``message_bound_of_equal_rows, ``averageCovertSizes_bddAbove,
      ``averageErrorTV_max_linearRate_of_distinct_rows, ``averageCovertMax_of_equal_rows,
      ``averageErrorTV_linearRate, ``averageError_message_bound_zero_divergence,
      ``referenceKL_finite, ``referenceKL_uniform, ``coordinateAverage_expectation,
      ``marginalShiftKL, ``marginalShiftKL_lower_bound,
      ``finiteTV_eq_null_shortfall, ``finiteTV_le_half_l2_density, ``randomizedTest_power_excess_le, ``klNats_ge_event_binary, ``likelihoodUnion_null_bound, ``likelihoodUnion_kl_cost,
      ``codebookWardenLaw_uniform_eq_keyed, ``codebookWarden_marginal, ``averageActiveWeight_sq_le_kl,
      ``randomizedBeta_likelihoodThreshold, ``randomizedBeta_le_deterministic, ``logLikelihoodBeta_bracket,
      ``referenceLogLikelihood_eq, ``referenceBeta_bracket, ``normalCDF_neg, ``normalCDF_increment_bounds,
      ``gaussQinv_cdf, ``referenceBeta_gaussian_error, ``referenceTV_gaussian_error,
      ``referenceIncrement_moments, ``finiteMean_iid_sum, ``finiteVariance_iid_sum,
      ``referenceTilt_bound_by_radius, ``referenceLogLikelihood_moments, ``referenceRadius_binary,
      ``referenceCDF_uniform, ``referenceTesting_uniform,
      ``shiftRatio_continuous, ``mixRatio_continuous, ``mixRatio_pos, ``shiftRatio_lp, ``mixRatio_lp,
      ``logMix_lp, ``phi_integrable, ``shift_integral, ``shift_mean, ``mix_mean, ``mix_cross,
      ``phi_one, ``phi_zero, ``phi_strict, ``phi_bounds, ``phi_strictMono, ``phi_continuous,
      ``phi_unique, ``phiRoot_spec, ``phiRoot_one, ``phiRoot_bracket, ``phiRoot_continuous,
      ``phi_remainder, ``mixture_expansions,
      ``binarySupports_card, ``shellOverlap_moment, ``shellOverlap_moment_le,
      ``shellOverlap_mgf_eq, ``shellOverlap_mgf_le,
      ``binaryShell, ``binaryShell_density, ``binaryShell_density_exp,
      ``binaryShell_ratio_finite, ``binaryShell_ratio_uniform,
      ``overlapMean_le, ``overlapScore_variance_le, ``overlapBad_sum_le,
      ``shellExpurgation_failure_le, ``shellExpurgation_survivors,
      ``weightShortfall_zeroVariance, ``weightShortfall,
      ``mul_log_continuity_bound, ``kl_l2_continuity,
      ``kl_le_shellChiSq, ``shellChiSq_le_norm,
      ``reference_inverseMoment, ``shellChiSq_threshold,
      ``activeScore_cdf, ``activeScore_unitInterval, ``activeScore_unitInterval_of_half, ``activeScore_miss,
      ``binaryShell_secondMoment, ``binaryShell_crossMoment,
      ``binaryReference_secondMoment, ``binaryShell_l2_identity,
      ``shellSeries_eq, ``shellInclusion_gap, ``shellSeries_le,
      ``binary_shell_l2, ``binary_shell_kl_sharp,
      ``shell_density_expansion, ``product_density_expansion, ``shell_orthogonal_bounds,
      ``perm_restriction_mean, ``perm_tensor_mean, ``iid_tensor_mean,
      ``injection_average_bound, ``injection_gap,
      ``multishell_norm_sum, ``multishell_sum,
      ``sparse_comparison, ``sparse_kl_comparison, ``sparse_constant_composition,
      ``rival_scores, ``zero_score_mass,
      ``restrict_score, ``one_active_projection, ``two_active_projection,
      ``activeRivalTail_le, ``activeRivalTail_crude, ``activeTiltTail_le,
      ``shellML_error_le, ``shellML_good, ``shellML_failure_le,
      ``word_miss, ``rival_bound, ``scaled_rival_bound, ``ml_budget,
      ``binaryRate_large, ``survivor_log, ``shellML_reliability,
      ``binaryMarginal_kl_lower, ``averageActiveWeight_le_kl_sharp,
      ``binaryRate_exists_ge, ``binaryRate_add_le,
      ``le_averageActiveWeight_add_shortfall, ``logMessage_le_binaryRate_of_averageWeight,
      ``permutationKey_mean, ``permutationKeyEncoder, ``permutationKey_row,
      ``permutationKey_error, ``permutationKey_single, ``permutationKey_warden, ``permutationKey_MLGood,
      ``KeyedKL, ``chi_pos_of_ne, ``keyedKL_converse,
      ``keyedKL_relabel, ``keyedKL_of_shell,
      ``shell_round_kl,
      ``shellML_exists,
      ``coordinateAverage_iidDist, ``binaryShell_marginal, ``binaryShell_kl_split,
      ``binaryShell_kl_null_uniform, ``binaryShell_kl_null_le,
      ``thirdOrderRate, ``binaryRate_expand,
      ``keyedKL_achievable, ``keyedKL_thirdOrder,
      ``shell_round_shift,
      ``tv_shift_margin, ``md_shift_margin,
      ``shell_reference_tv, ``finiteTV_change_alternative, ``randomizedBeta_change_alternative,
      ``binaryShell_testing_error, ``binaryShell_testing_uniform,
      ``KeyedMeasure, ``keyedMeasure_relabel, ``keyedMeasure_of_shell,
      ``keyedMeasure_achievable, ``keyedTV_achievable, ``keyedMD_achievable,
      ``codePower_average, ``codePower_converse,
      ``sum_flip_le_sqrt,
      ``flip_power_mono,
      ``symmetric_word_power,
      ``detection_margin,
      ``shellPower, ``shellPower_word, ``shellPower_step, ``shellPower_shortfall,
      ``scoreTest, ``scoreTest_symm, ``scoreTest_mono, ``scoreTest_power,
      ``scoreTest_power_le_of_betaAlpha, ``randomizedBeta_ge_of_finiteTV, ``betaAlpha_ge_of_finiteTV,
      ``shellPower_converse,
      ``detection_approx,
      ``detection_round,
      ``testing_converse,
      ``keyedMeasure_maximum, ``keyedMeasure_mono, ``testingBeta,
      ``keyedTV_thirdOrder, ``keyedMD_thirdOrder] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
