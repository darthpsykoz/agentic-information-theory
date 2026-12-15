import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexDuality
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TiltOptimizer
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.RowDeletion
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.ConvexMinorant
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.ReadBoundVariance
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.DeletionIndependence
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TiltedSurvival
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.UniformCompletion
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.ExchangeableCompletion
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.WeakEvidenceMean
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.WeakEvidenceConcentration
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.VanishingStrongScores
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.LocalEvidenceConverse
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TrimmingSimulator
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.OptimizedDeletionDerivatives
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.InformationRowMean
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.ReferenceInformationDensity
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The finite aggregation step in the noisy group-testing converse. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

noncomputable def threshold (θ p : ℝ) : ℝ :=
  sSup ((fun x => min (rowInformation p x / (1 - θ)) (rowDeletion θ p x)) ''
    Set.Icc (Real.log 2) 1)

private theorem clip_mem (x : ℝ) : clip x ∈ Set.Icc (Real.log 2) 1 := by
  have h : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ⟨le_min h (le_max_left _ _), min_le_left _ _⟩

/-- Finite Jensen aggregation from the proof of Theorem 1(1), using the exact
single-letter functions. Its analytic hypotheses are the clipping and concavity
assertions of Proposition 4 and boundedness of the threshold objective. -/
theorem aggregateConverse {ι : Type*} (rows : Finset ι) (hrows : rows.Nonempty)
    (x : ι → ℝ) (hx : ∀ j ∈ rows, 0 ≤ x j)
    (θ p : ℝ) (hθ : θ < 1)
    (hclipI : ∀ y, 0 ≤ y → rowInformation p y ≤ rowInformation p (clip y))
    (hclipF : ∀ y, 0 ≤ y → rowDeletion θ p y ≤ rowDeletion θ p (clip y))
    (hconcI : ConcaveOn ℝ (Set.Icc (Real.log 2) 1) (rowInformation p))
    (hconcF : ConcaveOn ℝ (Set.Icc (Real.log 2) 1) (rowDeletion θ p))
    (hbounded : BddAbove ((fun y => min (rowInformation p y / (1 - θ))
      (rowDeletion θ p y)) '' Set.Icc (Real.log 2) 1)) :
    min ((∑ j ∈ rows, rowInformation p (x j)) / (1 - θ))
      (∑ j ∈ rows, rowDeletion θ p (x j)) ≤ (rows.card : ℝ) * threshold θ p := by
  have hT : 0 < (rows.card : ℝ) := Nat.cast_pos.mpr hrows.card_pos
  let w : ι → ℝ := fun _ => (rows.card : ℝ)⁻¹
  let y : ι → ℝ := fun j => clip (x j)
  let z : ℝ := ∑ j ∈ rows, w j • y j
  have hw₀ : ∀ j ∈ rows, 0 ≤ w j := fun _ _ => inv_nonneg.mpr hT.le
  have hw₁ : ∑ j ∈ rows, w j = 1 := by
    simp [w, nsmul_eq_mul, hT.ne']
  have hy : ∀ j ∈ rows, y j ∈ Set.Icc (Real.log 2) 1 := fun j _ => clip_mem (x j)
  have hz : z ∈ Set.Icc (Real.log 2) 1 := (convex_Icc _ _).sum_mem hw₀ hw₁ hy
  have hmean (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Icc (Real.log 2) 1) f) :
      (∑ j ∈ rows, f (y j)) ≤ (rows.card : ℝ) * f z := by
    have h := hf.le_map_sum hw₀ hw₁ hy
    change (∑ j ∈ rows, (rows.card : ℝ)⁻¹ * f (y j)) ≤ f z at h
    rw [← Finset.mul_sum, ← div_eq_inv_mul, div_le_iff₀ hT] at h
    simpa [mul_comm] using h
  have hI : (∑ j ∈ rows, rowInformation p (x j)) / (1 - θ) ≤
      (rows.card : ℝ) * (rowInformation p z / (1 - θ)) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hθ.le)
    exact (Finset.sum_le_sum fun j hj => hclipI _ (hx j hj)).trans (hmean _ hconcI)
  have hF : (∑ j ∈ rows, rowDeletion θ p (x j)) ≤
      (rows.card : ℝ) * rowDeletion θ p z :=
    (Finset.sum_le_sum fun j hj => hclipF _ (hx j hj)).trans (hmean _ hconcF)
  have hmax : min (rowInformation p z / (1 - θ)) (rowDeletion θ p z) ≤ threshold θ p :=
    le_csSup hbounded ⟨z, hz, rfl⟩
  calc
    _ ≤ min ((rows.card : ℝ) * (rowInformation p z / (1 - θ)))
          ((rows.card : ℝ) * rowDeletion θ p z) := min_le_min hI hF
    _ = (rows.card : ℝ) * min (rowInformation p z / (1 - θ)) (rowDeletion θ p z) := by
          rw [mul_min_of_nonneg _ _ hT.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax hT.le

/-- Proposition 4. Both exact single-letter quantities improve under clipping
and are twice continuously differentiable and strictly concave on the whole
closed clipping interval, with negative second derivatives. -/
theorem rowObjectives_clipping_concavity {θ p : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) :
    let S := Set.Icc (Real.log 2) 1
    (∀ x, 0 ≤ x → rowInformation p x ≤ rowInformation p (clip x) ∧
      rowDeletion θ p x ≤ rowDeletion θ p (clip x)) ∧
    ContDiffOn ℝ 2 (rowInformation p) S ∧ ContDiffOn ℝ 2 (rowDeletion θ p) S ∧
    StrictConcaveOn ℝ S (rowInformation p) ∧ StrictConcaveOn ℝ S (rowDeletion θ p) ∧
    (∀ x ∈ S, deriv (deriv (rowInformation p)) x < 0 ∧ deriv (deriv (rowDeletion θ p)) x < 0) := by
  obtain ⟨hI, hIconc⟩ := rowInformation_concave hp
  obtain ⟨hF, hFneg, hFconc⟩ := rowDeletion_concave hθ hp
  exact ⟨fun x hx => ⟨rowInformation_le_clip hp hx, rowDeletion_le_clip hθ hp hx⟩,
    hI, hF, hIconc, hFconc, fun x hx => ⟨rowInformation_deriv2_neg hp hx, hFneg x hx⟩⟩

/-- Finite Jensen aggregation in Theorem 1 with all single-letter shape
and boundedness requirements discharged. -/
theorem aggregateConverse_verified {ι : Type*} (rows : Finset ι) (hrows : rows.Nonempty)
    (x : ι → ℝ) (hx : ∀ j ∈ rows, 0 ≤ x j) {θ p : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) :
    min ((∑ j ∈ rows, rowInformation p (x j)) / (1 - θ))
      (∑ j ∈ rows, rowDeletion θ p (x j)) ≤ (rows.card : ℝ)*threshold θ p := by
  obtain ⟨hclip,_,hF,hIconc,hFconc,_⟩ := rowObjectives_clipping_concavity hθ hp
  refine aggregateConverse rows hrows x hx θ p hθ.2 (fun y hy => (hclip y hy).1)
    (fun y hy => (hclip y hy).2) hIconc.concaveOn hFconc.concaveOn ?_
  obtain ⟨c,hc⟩ := isCompact_Icc.bddAbove_image hF.continuousOn
  refine ⟨c, ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (min_le_right _ _).trans (hc ⟨y,hy,rfl⟩)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.NoisyGroupTestingThreshold
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : ℕ := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
