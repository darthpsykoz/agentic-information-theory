import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexRecovery
import Mathlib.Probability.Distributions.Binomial

/-!
# Normalization audit of the published SPEX update

Coja-Oghlan et al., *Combinatorics, Probability and Computing* 34 (2025),
210–258, DOI 10.1017/S0963548324000336. Algorithm 3, Step 5 (p. 230)
compares the positive untainted count divided by the column degree with
the rational threshold from Proposition 2.7 (p. 229). In Z2 and Z3 the
threshold is a Bernoulli parameter conditional on a test being untainted.
Lemma 4.2 and (4.11)–(4.13) (p. 244) transfer that conditional parameter
to the cutoff on the degree-normalized count without its untainted
fraction. The countermodels below concern that local comparison and
its conditional binomial tail. They do not require an asymptotic
assumption about the design or a claim about an alternative algorithm.

The two normalizations agree after multiplying the step-function
threshold by the untainted fraction in the degree-normalized rule.
That correction changes the statistical premise required for the
operational proof. No runtime or corrected statistical claim is made here.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory unitInterval

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

/-- At half untainted tests, the mean sign count under BSC(2/5)
falls below every allowable printed threshold and above it after
conditioning on an untainted test. -/
theorem spex_printed_normalization_disagreement {threshold : ℝ}
    (hThreshold : threshold ∈ Ioo (2/5 : ℝ) (3/5)) :
    ¬ threshold < (3:ℝ)/10 ∧ threshold < (3:ℝ)/5 := by
  exact ⟨by linarith [hThreshold.1], hThreshold.2⟩

/-- The fixed balanced pool size in the countermodel is eligible for
strict local and information conditions at a sufficiently large budget.
Here `β = c(1-θ)` as in the paper's statistical reduction. -/
theorem spex_countermodel_strict_conditions :
    ∃ β : ℝ, 0 < β ∧ 1-(1/2:ℝ) < β * rowInformation (2/5) (Real.log 2) ∧
      spexLocalStrict (1/2) (2/5) (Real.log 2) β := by
  have hP : (2/5:ℝ) ∈ Ioo 0 (1/2) := by norm_num
  have hI : 0 < rowInformation (2/5) (Real.log 2) := rowInformation_positive hP le_rfl
  let β := max ((1-(1/2:ℝ)) / rowInformation (2/5) (Real.log 2))
    (1 / rowDeletion (1/2) (2/5) (Real.log 2)) + 1
  have hIβ : (1-(1/2:ℝ)) / rowInformation (2/5) (Real.log 2) < β :=
    (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hDβ : 1 / rowDeletion (1/2) (2/5) (Real.log 2) < β :=
    (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hβ : 0 < β := (div_pos (by norm_num) hI).trans hIβ
  refine ⟨β, hβ, (div_lt_iff₀ hI).mp hIβ, ?_⟩
  exact (spex_local_threshold_iff (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Real.log_pos (by norm_num)) hβ).mpr hDβ

private noncomputable abbrev infectedPositiveProbability : Set.Icc (0:ℝ) 1 := ⟨3/5, by norm_num⟩

/-- With exactly `Y` untainted tests among `2Y` incident tests, the
printed infected update rejects an infected individual with conditional
probability at least 1/4 for BSC(2/5), for every strictly admissible
threshold. The calculation uses the genuine Bin(Y, 3/5) sign law. -/
theorem spex_printed_update_rejects_infected {Y : ℕ} (hY : 0 < Y) {threshold : ℝ}
    (hThreshold : (2/5:ℝ) < threshold) :
    1/4 ≤ (binomial Y infectedPositiveProbability).real
      { Z : ℕ | (Z:ℝ)/(2*(Y:ℝ)) ≤ threshold } := by
  let μ := binomial Y infectedPositiveProbability
  let A : Set ℕ := {Z | threshold < (Z:ℝ)/(2*(Y:ℝ))}
  let castReal : ℕ → ℝ := Nat.cast
  have hLaw : HasLaw castReal (Bin(ℝ, Y, infectedPositiveProbability)) μ :=
    hasLaw_map (by unfold castReal; exact Measurable.of_discrete.aemeasurable)
  have hMean : ∫ z, castReal z ∂μ = (3:ℝ)/5 * (Y:ℝ) :=
    integral_of_hasLaw_binomial hLaw
  have hY' : 0 < (Y:ℝ) := by exact_mod_cast hY
  have hCut : 0 < (4:ℝ)/5 * (Y:ℝ) := by positivity
  have hIncluded : A ⊆ {z : ℕ | (4:ℝ)/5 * (Y:ℝ) ≤ castReal z} := by
    intro z hz
    change threshold < (z:ℝ)/(2*(Y:ℝ)) at hz
    change (4:ℝ)/5 * (Y:ℝ) ≤ (z:ℝ)
    have ht := (lt_div_iff₀ (show 0 < 2*(Y:ℝ) by positivity)).mp (hThreshold.trans hz)
    linarith
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := castReal) (Eventually.of_forall fun z => Nat.cast_nonneg z)
    (integrable_binomial castReal) ((4:ℝ)/5 * (Y:ℝ))
  rw [hMean] at hMarkov
  have hAccept : μ.real A ≤ (3:ℝ)/4 := by
    have hMul := (mul_le_mul_of_nonneg_left (measureReal_mono hIncluded) hCut.le).trans hMarkov
    apply le_of_mul_le_mul_left _ hCut
    exact hMul.trans_eq (by ring)
  have hA : MeasurableSet A := .of_discrete
  have hCompl : Aᶜ = {Z : ℕ | (Z:ℝ)/(2*(Y:ℝ)) ≤ threshold} := by
    ext Z
    simp [A, not_lt]
  rw [← hCompl]
  change 1/4 ≤ μ.real Aᶜ
  rw [measureReal_compl hA, probReal_univ]
  linarith

private theorem binaryKL_pos_of_interior_ne {u v : ℝ}
    (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (hne : u ≠ v) : 0 < binaryKL u v := by
  have hu₁ := sub_pos.mpr hu.2
  have hv₁ := sub_pos.mpr hv.2
  have hq : v/u ≠ 1 := by
    intro h
    apply hne
    have hh := (div_eq_iff hu.1.ne').mp h
    linarith
  have h₁ := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hv.1 hu.1) hq) hu.1
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hv₁ hu₁)) hu₁.le
  have h₃ : u*(v/u-1)+(1-u)*((1-v)/(1-u)-1) = 0 := by
    field_simp [hu.1.ne', hu₁.ne']
    ring
  have hInv₁ : u/v = (v/u)⁻¹ := by rw [inv_div]
  have hInv₂ : (1-u)/(1-v) = ((1-v)/(1-u))⁻¹ := by rw [inv_div]
  unfold binaryKL
  rw [hInv₁, hInv₂, Real.log_inv, Real.log_inv]
  linarith

private theorem binomial_le_trials_ae (Y : ℕ) :
    ∀ᵐ Z : ℕ ∂binomial Y infectedPositiveProbability, Z ≤ Y := by
  have hLaw : HasLaw (id : ℕ → ℕ) (binomial Y infectedPositiveProbability)
      (binomial Y infectedPositiveProbability) := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  exact ae_le_of_hasLaw_binomial hLaw

/-- In the local event used by (4.11), set `Δ = 2Y`, `ℤ(1/2)=1/2`,
and `ε′=1/120`. The event has probability one under the actual
infected binomial law. The leading exponent printed for it uses
`1/2 + 3ε′Δ/Y = 11/20`, strictly below `3/5`, so its negative
coefficient is strictly separated from zero. -/
theorem spex_printed_binomial_exponent_countermodel {Y : ℕ} (hY : 0 < Y) :
    (binomial Y infectedPositiveProbability).real
       { Z : ℕ | (Z:ℝ) ≤ 2*(Y:ℝ)*(1/2:ℝ) + 3*(1/120:ℝ)*(2*(Y:ℝ)) } = 1 ∧
    0 < (Y:ℝ)*binaryKL ((1/2:ℝ)+3*(1/120:ℝ)*2) (3/5:ℝ) := by
  constructor
  · let A : Set ℕ := { Z | (Z:ℝ) ≤ 2*(Y:ℝ)*(1/2:ℝ) + 3*(1/120:ℝ)*(2*(Y:ℝ)) }
    have hA : A ∈ ae (binomial Y infectedPositiveProbability) := by
      filter_upwards [binomial_le_trials_ae Y] with z hz
      change (z:ℝ) ≤ _
      have hY' : (0:ℝ) ≤ Y := Nat.cast_nonneg Y
      have hz' : (z:ℝ) ≤ Y := by exact_mod_cast hz
      linarith
    have hMeas : MeasurableSet A := .of_discrete
    have hProb := (mem_ae_iff_prob_eq_one hMeas).mp hA
    change (binomial Y infectedPositiveProbability).real A = 1
    simp [measureReal_def, hProb]
  · exact mul_pos (by exact_mod_cast hY)
      (binaryKL_pos_of_interior_ne (by norm_num) (by norm_num) (by norm_num))

open Lean in
run_cmd do
  for decl in #[``spex_printed_normalization_disagreement, ``spex_countermodel_strict_conditions,
      ``spex_printed_update_rejects_infected, ``spex_printed_binomial_exponent_countermodel] do
    let forbidden := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless forbidden.isEmpty do
      throwError "{decl} depends on disallowed axioms: {forbidden}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
