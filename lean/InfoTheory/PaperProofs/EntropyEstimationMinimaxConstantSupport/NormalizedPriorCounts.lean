import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PoissonCountShuffle
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.NormalizedEntropyPrior
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.LaguerreDiscrepancyTail
import Mathlib.MeasureTheory.Integral.Pi

/-! The Poisson count law of the normalized entropy experiment, including the last symbol. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The total-count clock conditional on the random weights. -/
noncomputable def entropyPriorPoissonClock {d : ℕ} (L w : ℝ≥0) (x : Fin d → ℝ≥0) : ℝ≥0 :=
  entropyAugmentedTotal w x / L

/-- The actual conditional counts, including the independent deterministic last weight. -/
noncomputable def entropyPriorPoissonCounts {d : ℕ} (L w : ℝ≥0) (x : Fin d → ℝ≥0) :
    Measure (Fin (d+1) → ℕ) :=
  Measure.pi (fun i => poissonMeasure (Fin.snoc (α := fun _ => ℝ≥0) x w i / L))

instance entropyPriorPoissonCounts_probability {d : ℕ} (L w : ℝ≥0) (x : Fin d → ℝ≥0) :
    IsProbabilityMeasure (entropyPriorPoissonCounts L w x) := by
  unfold entropyPriorPoissonCounts
  infer_instance

/-- Normalization times the total clock leaves the original coordinatewise Poisson rates. -/
theorem entropyPriorPoissonCounts_eq_normalized {d : ℕ} {L w : ℝ≥0}
    (hL : 0 < L) (hw : 0 < w) (x : Fin d → ℝ≥0) :
    let P := entropyNormalizedAugmentedWeights hw x
    entropyPriorPoissonCounts L w x =
      Measure.pi (fun i => poissonMeasure (entropyPriorPoissonClock L w x * P.val i)) := by
  intro P
  unfold entropyPriorPoissonCounts entropyPriorPoissonClock
  congr 1
  funext i
  congr 1
  change Fin.snoc (α := fun _ => ℝ≥0) x w i/L =
    entropyAugmentedTotal w x/L*(Fin.snoc (α := fun _ => ℝ≥0) x w i/entropyAugmentedTotal w x)
  apply Subtype.ext
  change ((Fin.snoc (α := fun _ => ℝ≥0) x w i : ℝ)/(L : ℝ)) =
    ((entropyAugmentedTotal w x : ℝ)/(L : ℝ))*
      ((Fin.snoc (α := fun _ => ℝ≥0) x w i : ℝ)/(entropyAugmentedTotal w x : ℝ))
  have hW : 0 < (entropyAugmentedTotal w x : ℝ) := entropyAugmentedTotal_pos hw x
  have hL' : 0 < (L : ℝ) := hL
  field_simp [hW.ne', hL'.ne'] <;> ring

/-- The unconditional prior count law as actual mixed singleton masses. -/
noncomputable def entropyPriorMixedCountMass {d : ℕ} (L w : ℝ≥0) (μ : Measure ℝ≥0)
    (v : Fin (d+1) → ℕ) : ℝ :=
  ∫ x, (entropyPriorPoissonCounts L w x).real {v} ∂Measure.pi (fun _ : Fin d => μ)

/-- Integrating out the independent prior coordinates leaves their mixed
Poisson product and the same deterministic last-symbol Poisson law. -/
theorem entropyPriorMixedCountMass_eq_product {d : ℕ} {L : ℝ≥0} (hL : 0 < L)
    (w : ℝ≥0) (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (v : Fin (d+1) → ℕ) :
    entropyPriorMixedCountMass L w μ v =
      tensorMass (mixedPoissonMass μ L) (Fin.init v) * (poissonMeasure (w/L)).real {v (Fin.last d)} := by
  let f (i : Fin d) (y : ℝ≥0) := (poissonMeasure (y/L)).real {v i.castSucc}
  let c := (poissonMeasure (w/L)).real {v (Fin.last d)}
  have hf (x : Fin d → ℝ≥0) : (entropyPriorPoissonCounts L w x).real {v} =
      (∏ i, f i (x i))*c := by
    rw [measureReal_def, entropyPriorPoissonCounts, Measure.pi_singleton, ENNReal.toReal_prod,
      Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, f, c, measureReal_def]
  unfold entropyPriorMixedCountMass
  simp_rw [hf]
  rw [integral_mul_const, integral_fintype_prod_eq_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact (mixedPoissonMass_eq_poissonMeasure_singleton μ (show 0 < (L : ℝ) from hL) (v i.castSucc)).symm

private theorem entropyDiscreteMassTV_with_common_coordinate {A : Type*}
    (p q : A → ℝ) (r : ℕ → ℝ) (habs : Summable (fun x => |p x-q x|))
    (hr0 : ∀ k, 0 ≤ r k) (hr : HasSum r 1) :
    discreteMassTV (fun v : A × ℕ => p v.1*r v.2) (fun v => q v.1*r v.2) = discreteMassTV p q := by
  have hmul := tsum_mul_tsum_of_summable_norm (f := fun x => |p x-q x|) (g := r)
    (by simpa only [Real.norm_eq_abs, abs_abs] using habs)
    (by simpa only [Real.norm_eq_abs, abs_of_nonneg (hr0 _)] using hr.summable)
  have hpoint (v : A × ℕ) : |p v.1*r v.2-q v.1*r v.2| = |p v.1-q v.1| * r v.2 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (hr0 _)]
  simp only [discreteMassTV, hpoint, ← hmul, hr.tsum_eq, mul_one]

/-- Adjoining the common last-symbol count preserves the exact total variation. -/
theorem entropyPriorMixedCountMass_tv_eq {d : ℕ} {L : ℝ≥0} (hL : 0 < L) (w : ℝ≥0)
    (μ ν : Measure ℝ≥0) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (habs : Summable (fun x : Fin d → ℕ =>
      |tensorMass (mixedPoissonMass μ L) x - tensorMass (mixedPoissonMass ν L) x|)) :
    discreteMassTV (entropyPriorMixedCountMass (d := d) L w μ) (entropyPriorMixedCountMass L w ν) =
      discreteMassTV (tensorMass (n := d) (mixedPoissonMass μ L)) (tensorMass (mixedPoissonMass ν L)) := by
  let e : ((Fin d → ℕ) × ℕ) ≃ (Fin (d+1) → ℕ) :=
    ⟨fun a => Fin.snoc (α := fun _ => ℕ) a.1 a.2,
      fun f => (Fin.init f, f (Fin.last d)), fun a => by simp, Fin.snoc_init_self⟩
  let r (k : ℕ) := (poissonMeasure (w/L)).real {k}
  have hr : HasSum r 1 := by
    convert hasSum_one_poissonMeasure (w/L) using 1
    funext k
    exact poissonMeasure_real_singleton _ _
  unfold discreteMassTV
  rw [← e.tsum_eq (fun v => |entropyPriorMixedCountMass L w μ v - entropyPriorMixedCountMass L w ν v|)]
  change discreteMassTV (fun v : (Fin d → ℕ) × ℕ => entropyPriorMixedCountMass L w μ (e v))
    (fun v => entropyPriorMixedCountMass L w ν (e v)) = _
  have he (ξ : Measure ℝ≥0) [IsProbabilityMeasure ξ] (v : (Fin d → ℕ) × ℕ) :
      entropyPriorMixedCountMass L w ξ (e v) = tensorMass (mixedPoissonMass ξ L) v.1 * r v.2 := by
    rw [entropyPriorMixedCountMass_eq_product hL]
    simp [e, r]
  simp_rw [he]
  exact entropyDiscreteMassTV_with_common_coordinate _ _ r habs (fun _ => measureReal_nonneg) hr

run_cmd do
  for declaration in #[``entropyPriorPoissonCounts_eq_normalized, ``entropyPriorMixedCountMass_eq_product,
      ``entropyPriorMixedCountMass_tv_eq] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
