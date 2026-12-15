import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.FixedSampleMinimax
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The appended weight, normalization, and actual Shannon target in the entropy converse. -/

open MeasureTheory Set
open scoped NNReal

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Total mass after appending the shared deterministic last weight. -/
noncomputable def entropyAugmentedTotal {d : ℕ} (w : ℝ≥0) (x : Fin d → ℝ≥0) : ℝ≥0 :=
  (∑ i, x i)+w

theorem entropyAugmentedTotal_pos {d : ℕ} {w : ℝ≥0} (hw : 0 < w) (x : Fin d → ℝ≥0) :
    0 < entropyAugmentedTotal w x := by unfold entropyAugmentedTotal; positivity

/-- An actual simplex point from the independent prior coordinates and the fixed last weight. -/
noncomputable def entropyNormalizedAugmentedWeights {d : ℕ} {w : ℝ≥0} (hw : 0 < w)
    (x : Fin d → ℝ≥0) : {P : Fin (d+1) → ℝ≥0 // ∑ i, P i = 1} :=
  ⟨fun i => Fin.snoc (α := fun _ => ℝ≥0) x w i/entropyAugmentedTotal w x, by
    rw [← Finset.sum_div, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact div_self (entropyAugmentedTotal_pos hw x).ne'⟩

/-- The actual coordinate map of the normalized prior is continuous. -/
theorem entropyNormalizedAugmentedWeights_continuous {d : ℕ} {w : ℝ≥0} (hw : 0 < w)
    (i : Fin (d+1)) :
    Continuous (fun x : Fin d → ℝ≥0 => (entropyNormalizedAugmentedWeights hw x).val i) := by
  have hsum : Continuous (fun x : Fin d → ℝ≥0 => entropyAugmentedTotal w x) := by
    unfold entropyAugmentedTotal
    exact (continuous_finsetSum _ fun j _ => continuous_apply j).add continuous_const
  have hsnoc : Continuous (fun x : Fin d → ℝ≥0 => Fin.snoc (α := fun _ => ℝ≥0) x w i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using (continuous_const (y := w))
    · simpa only [Fin.snoc_castSucc] using (continuous_apply j : Continuous (fun x : Fin d → ℝ≥0 => x j))
  exact hsnoc.div hsum fun x => (entropyAugmentedTotal_pos hw x).ne'

/-- The normalized Shannon target is continuous as a function of the prior coordinates. -/
theorem entropyNormalizedAugmentedShannon_continuous {d : ℕ} {w : ℝ≥0} (hw : 0 < w) :
    Continuous (fun x : Fin d → ℝ≥0 => entropyFiniteShannon (entropyNormalizedAugmentedWeights hw x).val) := by
  let F (i : Fin (d+1)) (x : Fin d → ℝ≥0) :=
    ((entropyNormalizedAugmentedWeights hw x).val i : ℝ) *
      Real.log ((entropyNormalizedAugmentedWeights hw x).val i)
  have hF (i : Fin (d+1)) : Continuous (F i) :=
    Real.continuous_mul_log.comp (NNReal.continuous_coe.comp
      (entropyNormalizedAugmentedWeights_continuous hw i))
  exact (continuous_finsetSum Finset.univ (fun i _ => hF i)).neg

/-- The exact Shannon identity after positive total-mass normalization. -/
theorem entropyNormalizedAugmentedShannon_eq {d : ℕ} {w : ℝ≥0} (hw : 0 < w)
    (x : Fin d → ℝ≥0) :
    let W := (entropyAugmentedTotal w x : ℝ)
    let f (y : ℝ≥0) := (y : ℝ)*Real.log y
    entropyFiniteShannon (entropyNormalizedAugmentedWeights hw x).val =
      Real.log W-(f w+∑ i, f (x i))/W := by
  intro W f
  let P := entropyNormalizedAugmentedWeights hw x
  have hW : 0 < W := entropyAugmentedTotal_pos hw x
  have hi (j : Fin (d+1)) : W*(P.val j : ℝ) = (Fin.snoc (α := fun _ => ℝ≥0) x w j : ℝ) := by
    change W*((Fin.snoc (α := fun _ => ℝ≥0) x w j : ℝ)/W) = _
    field_simp [hW.ne']
  have h := entropyFiniteShannon_rescaled_sum hW P.val P.property
  simp_rw [hi] at h
  rw [Fin.sum_univ_castSucc] at h
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
  change (∑ i, f (x i))+f w = W*(Real.log W-entropyFiniteShannon P.val) at h
  change entropyFiniteShannon P.val = _
  field_simp [hW.ne']
  linarith

/-- The deterministic center of the normalized Shannon target under one prior. -/
noncomputable def entropyNormalizedPriorCenter (d : ℕ) (w : ℝ≥0) (M meanF : ℝ) : ℝ :=
  M/(d+1 : ℕ)*Real.log M - ((w : ℝ)*Real.log w+(d : ℝ)*meanF)/(d+1 : ℕ)

/-- Exact fluctuation decomposition around the deterministic center in the lower bound. -/
theorem entropyNormalizedAugmentedShannon_sub_center {d : ℕ} {w : ℝ≥0} (hw : 0 < w)
    (x : Fin d → ℝ≥0) {M : ℝ} (hM : 0 < M) (meanF : ℝ) :
    let S : ℝ := (d+1 : ℕ)
    let W := (entropyAugmentedTotal w x : ℝ)
    let Δ := W-M
    let F := ∑ i, ((x i : ℝ)*Real.log (x i)-meanF)
    M/S * entropyFiniteShannon (entropyNormalizedAugmentedWeights hw x).val -
      entropyNormalizedPriorCenter d w M meanF =
      M/S * Real.log (W/M) + Δ/S * ((w : ℝ)/W) * Real.log w - (M/W)*F/S +
        (Δ/W)*(d : ℝ)*meanF/S := by
  intro S W Δ F
  have hW : 0 < W := entropyAugmentedTotal_pos hw x
  have hS : 0 < S := by unfold S; positivity
  rw [entropyNormalizedAugmentedShannon_eq hw, Real.log_div hW.ne' hM.ne']
  unfold entropyNormalizedPriorCenter
  change M/S*(Real.log W - ((w : ℝ)*Real.log w + ∑ i, (x i : ℝ)*Real.log (x i))/W) -
    (M/S*Real.log M - ((w : ℝ)*Real.log w+(d : ℝ)*meanF)/S) = _
  unfold F Δ
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hW.ne', hS.ne']
  ring

run_cmd do
  for declaration in #[``entropyNormalizedAugmentedWeights,
      ``entropyNormalizedAugmentedWeights_continuous, ``entropyNormalizedAugmentedShannon_continuous,
      ``entropyNormalizedAugmentedShannon_eq, ``entropyNormalizedAugmentedShannon_sub_center] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
