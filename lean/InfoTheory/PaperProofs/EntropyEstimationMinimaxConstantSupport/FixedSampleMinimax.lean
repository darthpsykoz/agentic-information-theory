import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.FixedSampleEntropy

/-! The fixed-size minimax Shannon risk under squared loss and the actual i.i.d. experiment. -/

open MeasureTheory Set
open scoped NNReal

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The risk of a deterministic estimator on the actual i.i.d. sample. -/
noncomputable def entropyFixedSizeRisk {S n : ℕ} (estimate : (Fin n → Fin S) → ℝ)
    (P : {P : Fin S → ℝ≥0 // ∑ i, P i = 1}) : ℝ :=
  ∫ w, (estimate w-entropyFiniteShannon P.val)^2
    ∂entropyIidWordMeasure (entropyAlphabetMeasure P.val P.property) n

/-- Infimum over deterministic estimators of their supremum risk on the simplex. -/
noncomputable def entropyFixedSizeMinimaxRisk (n S : ℕ) : ℝ :=
  sInf (range fun estimate : (Fin n → Fin S) → ℝ =>
    sSup (range (entropyFixedSizeRisk estimate)))

private theorem entropySimplex_nonempty {S : ℕ} (hS : 0 < S) :
    Nonempty {P : Fin S → ℝ≥0 // ∑ i, P i = 1} := by
  classical
  let j : Fin S := ⟨0, hS⟩
  exact ⟨⟨fun i => if i = j then 1 else 0, by simp [Finset.sum_ite_eq']⟩⟩

private theorem entropyFixedSizeRisk_range_bddAbove {S n : ℕ} (hS : 0 < S)
    (estimate : (Fin n → Fin S) → ℝ) : BddAbove (range (entropyFixedSizeRisk estimate)) := by
  let A := ∑ w : Fin n → Fin S, |estimate w|
  let L := Real.log (S : ℝ)
  refine ⟨(A+L)^2, ?_⟩
  rintro _ ⟨P,rfl⟩
  have hH := entropyFiniteShannon_mem hS P.val P.property
  have hf (w : Fin n → Fin S) : (estimate w-entropyFiniteShannon P.val)^2 ≤ (A+L)^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    calc
      _ ≤ |estimate w| + |entropyFiniteShannon P.val| := abs_sub _ _
      _ ≤ _ := add_le_add (Finset.single_le_sum (fun u _ => abs_nonneg (estimate u))
        (Finset.mem_univ w)) ((abs_of_nonneg hH.1).trans_le hH.2)
  let μ := entropyIidWordMeasure (entropyAlphabetMeasure P.val P.property) n
  letI : IsProbabilityMeasure μ := by unfold μ entropyIidWordMeasure; infer_instance
  change (∫ w, (estimate w-entropyFiniteShannon P.val)^2 ∂μ) ≤ _
  calc
    _ ≤ ∫ _ : Fin n → Fin S, (A+L)^2 ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
        (ae_of_all _ hf)
    _ = _ := by simp

private theorem entropyFixedSizeWorstRisk_nonneg {S n : ℕ} (hS : 0 < S)
    (estimate : (Fin n → Fin S) → ℝ) : 0 ≤ sSup (range (entropyFixedSizeRisk estimate)) := by
  letI := entropySimplex_nonempty hS
  obtain ⟨P⟩ := (inferInstance : Nonempty {P : Fin S → ℝ≥0 // ∑ i, P i = 1})
  exact (integral_nonneg (fun _ => sq_nonneg _)).trans
    (le_csSup (entropyFixedSizeRisk_range_bddAbove hS estimate) ⟨P,rfl⟩)

/-- Every simplex point has risk at most the estimator's actual supremum risk. -/
theorem entropyFixedSizeRisk_le_worst {n S : ℕ} (hS : 0 < S)
    (estimate : (Fin n → Fin S) → ℝ) (P : {P : Fin S → ℝ≥0 // ∑ i, P i = 1}) :
    entropyFixedSizeRisk estimate P ≤ sSup (range (entropyFixedSizeRisk estimate)) :=
  le_csSup (entropyFixedSizeRisk_range_bddAbove hS estimate) (mem_range_self P)

/-- The actual minimax risk is nonnegative. -/
theorem entropyFixedSizeMinimaxRisk_nonneg {n S : ℕ} (hS : 0 < S) :
    0 ≤ entropyFixedSizeMinimaxRisk n S := by
  apply le_csInf (range_nonempty _)
  rintro _ ⟨estimate,rfl⟩
  exact entropyFixedSizeWorstRisk_nonneg hS estimate

/-- A single deterministic estimator and a uniform risk bound upper bound the minimax risk. -/
theorem entropyFixedSizeMinimaxRisk_le_of_estimator {S n : ℕ} (hS : 0 < S)
    (estimate : (Fin n → Fin S) → ℝ) {r : ℝ}
    (hr : ∀ P, entropyFixedSizeRisk estimate P ≤ r) : entropyFixedSizeMinimaxRisk n S ≤ r := by
  letI := entropySimplex_nonempty hS
  have hb : BddBelow (range fun est : (Fin n → Fin S) → ℝ =>
      sSup (range (entropyFixedSizeRisk est))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨est,rfl⟩
    exact entropyFixedSizeWorstRisk_nonneg hS est
  exact (csInf_le hb (mem_range_self estimate)).trans
    (csSup_le (range_nonempty _) (fun _ ⟨P,hP⟩ => hP ▸ hr P))

/-- A constant-zero estimator gives the paper's elementary upper bound. -/
theorem entropyFixedSizeMinimaxRisk_le_log_sq {n S : ℕ} (hS : 0 < S) :
    entropyFixedSizeMinimaxRisk n S ≤ Real.log (S : ℝ)^2 := by
  refine entropyFixedSizeMinimaxRisk_le_of_estimator hS (fun _ => 0) fun P => ?_
  unfold entropyFixedSizeRisk
  have hH := entropyFiniteShannon_mem hS P.val P.property
  let μ := entropyIidWordMeasure (entropyAlphabetMeasure P.val P.property) n
  letI : IsProbabilityMeasure μ := by unfold μ entropyIidWordMeasure; infer_instance
  change (∫ _ : Fin n → Fin S, (0-entropyFiniteShannon P.val)^2 ∂μ) ≤ _
  simpa using (pow_le_pow_left₀ hH.1 hH.2 2)

run_cmd do
  for declaration in #[``entropyFixedSizeRisk, ``entropyFixedSizeMinimaxRisk,
      ``entropyFixedSizeRisk_le_worst, ``entropyFixedSizeMinimaxRisk_nonneg,
      ``entropyFixedSizeMinimaxRisk_le_of_estimator,
      ``entropyFixedSizeMinimaxRisk_le_log_sq] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
