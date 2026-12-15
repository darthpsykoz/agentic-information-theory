import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.FixedSampleMinimax
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.LaguerreDiscrepancyTail

/-! The finite-observation two-prior squared-loss bound used in the entropy converse. -/

open Filter MeasureTheory Set
open scoped NNReal

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private def entropyCenterInterval (θ ε : ℝ) : Set ℝ := {z | |z-θ| ≤ ε}

private theorem entropyCenterInterval_measurable (θ ε : ℝ) :
    MeasurableSet (entropyCenterInterval θ ε) :=
  measurableSet_le (continuous_abs.comp (continuous_id.sub continuous_const)).measurable measurable_const

private theorem entropyCenterInterval_squared_lower (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a θ ε : ℝ) (hi : Integrable (fun z => (a-z)^2) μ) :
    μ.real (entropyCenterInterval θ ε) * (max 0 (|a-θ|-ε))^2 ≤ ∫ z, (a-z)^2 ∂μ := by
  let c := (max 0 (|a-θ|-ε))^2
  have heq := integral_indicator_const (μ := μ) c (entropyCenterInterval_measurable θ ε)
  rw [smul_eq_mul] at heq
  change μ.real (entropyCenterInterval θ ε) * c ≤ _
  rw [← heq]
  apply integral_mono_of_nonneg (Eventually.of_forall fun z => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _) hi
  filter_upwards with z
  by_cases h : z ∈ entropyCenterInterval θ ε
  · rw [Set.indicator_of_mem h]
    change |z-θ| ≤ ε at h
    rw [← sq_abs (a-z)]
    apply pow_le_pow_left₀ (le_max_left ..) _ 2
    refine max_le (abs_nonneg _) ?_
    linarith [abs_sub_le a z θ]
  · rw [Set.indicator_of_notMem h]
    exact sq_nonneg _

private theorem entropyCenterInterval_gap (a θp θq ε : ℝ) :
    (max 0 (|θp-θq|-2*ε))^2/4 ≤
      ((max 0 (|a-θp|-ε))^2 + (max 0 (|a-θq|-ε))^2)/2 := by
  let r := max 0 (|a-θp|-ε)
  let s := max 0 (|a-θq|-ε)
  have hr : 0 ≤ r := le_max_left ..
  have hs : 0 ≤ s := le_max_left ..
  have hr' : |a-θp|-ε ≤ r := le_max_right ..
  have hs' : |a-θq|-ε ≤ s := le_max_right ..
  have h : max 0 (|θp-θq|-2*ε) ≤ r+s := by
    apply max_le (add_nonneg hr hs)
    rw [abs_sub_comm a θp] at hr'
    linarith [abs_sub_le θp a θq]
  have hp := pow_le_pow_left₀ (show 0 ≤ max 0 (|θp-θq|-2*ε) from le_max_left ..) h 2
  have hsquare := sq_nonneg (r-s)
  change (max 0 (|θp-θq|-2*ε))^2/4 ≤ (r^2+s^2)/2
  nlinarith only [hp,hsquare]

private theorem entropyFiniteObservation_overlap {A : Type*} [Fintype A]
    (p q : A → ℝ) (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    (∑ x, min (p x) (q x)) = 1-discreteMassTV p q := by
  have hm (x : A) : min (p x) (q x) = (p x+q x-|p x-q x|)/2 := by
    rcases le_total (p x) (q x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp only [hm, discreteMassTV, tsum_fintype]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp, hq]
  ring

/-- The two-prior risk bound on a finite observation space, at the exact factor `1/4`.
The finite submeasures carry the scalar target conditional on each observation,
including the mass of that observation. -/
theorem entropyFiniteObservation_twoPrior_squared_lower {A : Type*} [Fintype A]
    (p q : A → Measure ℝ) [∀ x, IsFiniteMeasure (p x)] [∀ x, IsFiniteMeasure (q x)]
    (hp : ∑ x, (p x).real univ = 1) (hq : ∑ x, (q x).real univ = 1)
    (estimate : A → ℝ) (θp θq ε : ℝ)
    (hip : ∀ x, Integrable (fun z => (estimate x-z)^2) (p x))
    (hiq : ∀ x, Integrable (fun z => (estimate x-z)^2) (q x)) :
    let tailp := ∑ x, (p x).real {z | ε < |z-θp|}
    let tailq := ∑ x, (q x).real {z | ε < |z-θq|}
    let tv := discreteMassTV (fun x => (p x).real univ) (fun x => (q x).real univ)
    (max 0 (|θp-θq|-2*ε))^2/4 * (1-tv-tailp-tailq) ≤
      ((∑ x, ∫ z, (estimate x-z)^2 ∂p x) + (∑ x, ∫ z, (estimate x-z)^2 ∂q x))/2 := by
  intro tailp tailq tv
  let Gp := entropyCenterInterval θp ε
  let Gq := entropyCenterInterval θq ε
  let B := (max 0 (|θp-θq|-2*ε))^2/4
  have hB : 0 ≤ B := by unfold B; positivity
  let overlap (x : A) := min ((p x).real Gp) ((q x).real Gq)
  have hov (x : A) : 0 ≤ overlap x := le_min measureReal_nonneg measureReal_nonneg
  have hlo (x : A) : min ((p x).real univ) ((q x).real univ) -
      (p x).real Gpᶜ - (q x).real Gqᶜ ≤ overlap x := by
    have hp' := measureReal_add_measureReal_compl (μ := p x) (entropyCenterInterval_measurable θp ε)
    have hq' := measureReal_add_measureReal_compl (μ := q x) (entropyCenterInterval_measurable θq ε)
    exact le_min (by linarith [min_le_left ((p x).real univ) ((q x).real univ),
      measureReal_nonneg (μ := q x) (s := Gqᶜ)])
      (by linarith [min_le_right ((p x).real univ) ((q x).real univ),
        measureReal_nonneg (μ := p x) (s := Gpᶜ)])
  have hsum : 1-tv-tailp-tailq ≤ ∑ x, overlap x := by
    have h := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hlo x)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, entropyFiniteObservation_overlap _ _ hp hq] at h
    simpa only [tv, tailp, tailq, Gp, Gq, entropyCenterInterval, Set.compl_ofPred, not_le] using h
  have hpoint (x : A) : B*overlap x ≤
      ((∫ z, (estimate x-z)^2 ∂p x) + (∫ z, (estimate x-z)^2 ∂q x))/2 := by
    let r := (max 0 (|estimate x-θp|-ε))^2
    let s := (max 0 (|estimate x-θq|-ε))^2
    have hr : overlap x*r ≤ ∫ z, (estimate x-z)^2 ∂p x :=
      (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)).trans
        (entropyCenterInterval_squared_lower (p x) (estimate x) θp ε (hip x))
    have hs : overlap x*s ≤ ∫ z, (estimate x-z)^2 ∂q x :=
      (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)).trans
        (entropyCenterInterval_squared_lower (q x) (estimate x) θq ε (hiq x))
    calc
      _ ≤ ((r+s)/2)*overlap x :=
        mul_le_mul_of_nonneg_right (entropyCenterInterval_gap (estimate x) θp θq ε) (hov x)
      _ = (overlap x*r+overlap x*s)/2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (add_le_add hr hs) (by norm_num)
  calc
    _ ≤ B*(∑ x, overlap x) := mul_le_mul_of_nonneg_left hsum hB
    _ = ∑ x, B*overlap x := Finset.mul_sum ..
    _ ≤ ∑ x, (((∫ z, (estimate x-z)^2 ∂p x) + (∫ z, (estimate x-z)^2 ∂q x))/2) :=
      Finset.sum_le_sum fun x _ => hpoint x
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib]

/-- A uniform normalized lower bound on every estimator's worst-case risk
also lower bounds the normalized minimax risk. -/
theorem entropyFixedSizeMinimaxRisk_ge_of_estimators {n S : ℕ} {C r : ℝ}
    (hC : 0 < C)
    (h : ∀ estimate : (Fin n → Fin S) → ℝ,
      r ≤ C * sSup (range (entropyFixedSizeRisk estimate))) :
    r ≤ C * entropyFixedSizeMinimaxRisk n S := by
  rw [← div_le_iff₀' hC]
  apply le_csInf (range_nonempty _)
  rintro _ ⟨estimate,rfl⟩
  exact (div_le_iff₀' hC).mpr (h estimate)

run_cmd do
  for declaration in #[``entropyFiniteObservation_twoPrior_squared_lower,
      ``entropyFixedSizeMinimaxRisk_ge_of_estimators] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
