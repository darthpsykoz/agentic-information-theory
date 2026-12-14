import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.EmptyPool
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The finite aggregation step in the noisy group-testing converse. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -p * Real.log p - (1 - p) * Real.log (1 - p)

noncomputable def rowInformation (p x : ℝ) : ℝ :=
  binaryEntropy (p + (1 - 2 * p) * Real.exp (-x)) - binaryEntropy p

noncomputable def logLikelihoodStep (p : ℝ) : ℝ := Real.log ((1 - p) / p)

noncomputable def tiltGain (p s : ℝ) : ℝ :=
  1 - (1 - p) * Real.exp (-s * logLikelihoodStep p) -
    p * Real.exp (s * logLikelihoodStep p)

noncomputable def logMoment (p s q : ℝ) : ℝ :=
  -Real.log (1 - q * tiltGain p s)

noncomputable def rowDeletion (θ p x : ℝ) : ℝ :=
  sSup ((fun s => x * logMoment p s (Real.exp (-x)) / (θ + s * (1 - θ))) ''
    Set.Icc 0 (1 / 2 : ℝ))

noncomputable def clip (x : ℝ) : ℝ := min 1 (max (Real.log 2) x)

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

run_cmd do
  for result in #[``aggregateConverse, ``emptyPoolError, ``uniformEmptyPoolProbability] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
