import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.HyperplaneBoostingVariance

/-! Finite iteration of the two hyperplane-boosting phases. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory Finset
open scoped BigOperators

/-- The exact posterior sign conditional mean is between minus one and one. -/
theorem extrinsicPosterior_abs_le_one {m r k : ℕ} (W : DMC Bool (Fin k)) (z : PuncturedOutput m k) :
    |extrinsicPosteriorBias (r := r) W z| ≤ 1 := by
  classical
  let a := originBitMass (r := r) W z 0
  let b := originBitMass (r := r) W z 1
  let q := extrinsicOutputMass (r := r) W z
  have ha : 0 ≤ a := originBitMass_nonneg W z 0
  have hb : 0 ≤ b := originBitMass_nonneg W z 1
  have hq : q = a + b := extrinsicOutputMass_eq_bits W z
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  rw [extrinsicPosteriorBias_eq_bit_masses, abs_div]
  change |a - b| / |q| ≤ 1
  rw [abs_of_nonneg hq₀]
  by_cases h : q = 0
  · simp [h]
  · rw [div_le_one (lt_of_le_of_ne hq₀ (Ne.symm h)), hq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem extrinsicBitError_nonneg {m r k : ℕ} (W : DMC Bool (Fin k)) :
    0 ≤ extrinsicBitError (m := m) (r := r) W := by
  classical
  unfold extrinsicBitError jointExpectation
  apply sum_nonneg
  intro a _
  exact mul_nonneg (jointAtom_nonneg W a.val) (by unfold extrinsicErrorIndicator; split <;> norm_num)

/-- The final bit-error estimate of phase one follows from the second moment of the actual posterior. -/
theorem extrinsic_bit_error_le_one_sub_secondMoment {m r k : ℕ} (W : DMC Bool (Fin k)) :
    extrinsicBitError (m := m) (r := r) W ≤ (1 - extrinsicPosteriorSecondMoment (m := m) (r := r) W) / 2 := by
  classical
  rw [extrinsic_bit_map_formula]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sub_le_sub_left
  unfold extrinsicPosteriorSecondMoment jointExpectation
  apply sum_le_sum
  intro a _
  have h : |extrinsicJointPosterior W a| ≤ 1 := extrinsicPosterior_abs_le_one (r := r) W (punctureOutput a.val.2)
  apply mul_le_mul_of_nonneg_left _ (jointAtom_nonneg W a.val)
  change extrinsicJointPosterior W a ^ 2 ≤ |extrinsicJointPosterior W a|
  rw [← sq_abs, pow_two]
  exact mul_le_of_le_one_right (abs_nonneg _) h

/-- The final inequality in entropy initialization, on the actual joint law. -/
theorem mean_abs_extrinsic_posterior_le_sqrt {m r k : ℕ} (W : DMC Bool (Fin k)) :
    jointExpectation (m := m) (r := r) W (fun a => |extrinsicJointPosterior W a|) ≤
      Real.sqrt (extrinsicPosteriorSecondMoment (m := m) (r := r) W) := by
  classical
  let F (a : JointSupport (m := m) (r := r) W) := |extrinsicJointPosterior W a|
  let G (_ : JointSupport (m := m) (r := r) W) : ℝ := 1
  have hF : supportInner W F F = extrinsicPosteriorSecondMoment (m := m) (r := r) W := by
    rw [supportInner_eq_sum, extrinsicPosteriorSecondMoment, jointExpectation]
    simp only [F, ← sq (|extrinsicJointPosterior W _|), sq_abs]
  have hG : supportInner W G G = 1 := by
    simpa only [supportInner_eq_sum, jointExpectation, G, mul_one] using jointExpectation_one (m := m) (r := r) W
  change jointExpectation W F ≤ _
  calc
    _ = supportInner W F G := by simp only [supportInner_eq_sum, jointExpectation, G, mul_one]
    _ ≤ Real.sqrt (supportInner W F F) * Real.sqrt (supportInner W G G) := supportInner_le_sqrt_mul_sqrt W F G
    _ = _ := by rw [hF, hG, Real.sqrt_one, mul_one]

private theorem extrinsic_secondMoment_le_one {m r k : ℕ} (W : DMC Bool (Fin k)) :
    extrinsicPosteriorSecondMoment (m := m) (r := r) W ≤ 1 := by
  have h := (extrinsicBitError_nonneg (m := m) (r := r) W).trans (extrinsic_bit_error_le_one_sub_secondMoment W)
  linarith

/-- Iterating the two-hyperplane variance contraction with the degree held fixed. -/
theorem two_hyperplane_variance_iterate {n r k : ℕ} (W : DMC Bool (Fin k)) (hn : 1 ≤ n) (hr : r ≤ n)
    (h₀ : 0 < extrinsicPosteriorSecondMoment (m := n) (r := r) W) (s : ℕ) :
    0 < extrinsicPosteriorSecondMoment (m := n + s) (r := r) W ∧
      (1 - extrinsicPosteriorSecondMoment (m := n + s) (r := r) W) /
        extrinsicPosteriorSecondMoment (m := n + s) (r := r) W ≤
      (3 / 4 : ℝ)^s * ((1 - extrinsicPosteriorSecondMoment (m := n) (r := r) W) /
        extrinsicPosteriorSecondMoment (m := n) (r := r) W) := by
  induction s with
  | zero => simp [h₀]
  | succ s ih =>
      have hs := two_hyperplane_variance_recursion (n := n + s) W (by omega) (by omega) ih.1
      refine ⟨hs.1, hs.2.trans ?_⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih.2 (by norm_num)

/-- Finite phase-one error bound from a positive lower bound on the starting
posterior second moment. -/
theorem first_phase_bit_error_le {n r k : ℕ} (W : DMC Bool (Fin k)) (hn : 1 ≤ n) (hr : r ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (h₀ : δ ≤ extrinsicPosteriorSecondMoment (m := n) (r := r) W) (s : ℕ) :
    extrinsicBitError (m := n + s) (r := r) W ≤ (3 / 4 : ℝ)^s / (2 * δ) := by
  let a := extrinsicPosteriorSecondMoment (m := n) (r := r) W
  let b := extrinsicPosteriorSecondMoment (m := n + s) (r := r) W
  have ha : 0 < a := hδ.trans_le h₀
  obtain ⟨hb, hRat⟩ := two_hyperplane_variance_iterate W hn hr ha s
  change 0 < b at hb
  change (1 - b) / b ≤ _ * ((1 - a) / a) at hRat
  have hb1 : b ≤ 1 := extrinsic_secondMoment_le_one W
  have hOne : 1 - b ≤ (1 - b) / b := by
    rw [le_div_iff₀ hb]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hb1) hb1
  have haRat : (1 - a) / a ≤ 1 / δ := by
    exact (div_le_div_of_nonneg_right (by linarith only [ha]) ha.le).trans (one_div_le_one_div_of_le hδ h₀)
  calc
    _ ≤ (1 - b) / 2 := extrinsic_bit_error_le_one_sub_secondMoment W
    _ ≤ ((1 - b) / b) / 2 := div_le_div_of_nonneg_right hOne (by norm_num)
    _ ≤ ((3 / 4 : ℝ)^s * ((1 - a) / a)) / 2 := div_le_div_of_nonneg_right hRat (by norm_num)
    _ ≤ ((3 / 4 : ℝ)^s * (1 / δ)) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left haRat (by positivity)) (by norm_num)
    _ = _ := by field_simp

/-- The phase-two one-step factor at an upper bound `t` on the current error. -/
noncomputable def smallErrorFactor {k d : ℕ} (W : DMC Bool (Fin k)) (t : ℝ) : ℝ :=
  3 * (productHypercontractiveConstant (minimumPositiveAtom (uniformJointSiteLaw W)) ^ (2 ^ d) * Real.sqrt t +
    ((2 : ℝ)^d)⁻¹)

private theorem smallErrorFactor_nonneg {k d : ℕ} (W : DMC Bool (Fin k)) (t : ℝ) :
    0 ≤ smallErrorFactor (d := d) W t := by
  unfold smallErrorFactor productHypercontractiveConstant
  exact mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _) (Real.sqrt_nonneg _)) (by positivity))

/-- The three-hyperplane recursion gives a linear contraction while the
current bit error stays below the chosen threshold. -/
theorem three_hyperplane_error_le_factor {n r k d : ℕ} (W : DMC Bool (Fin k)) (hn : 1 ≤ n)
    (hr : r ≤ n) (hd : 4 * d ≤ r) {t : ℝ} (ht : extrinsicBitError (m := n) (r := r) W ≤ t) :
    extrinsicBitError (m := n + 1) (r := r) W ≤ smallErrorFactor (d := d) W t * extrinsicBitError (m := n) (r := r) W := by
  let p := extrinsicBitError (m := n) (r := r) W
  let C := productHypercontractiveConstant (minimumPositiveAtom (uniformJointSiteLaw W)) ^ (2 ^ d)
  let q : ℝ := ((2 : ℝ)^d)⁻¹
  have hp : 0 ≤ p := extrinsicBitError_nonneg W
  have hC : 0 ≤ C := pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _
  have hPow : p ^ (3 / 2 : ℝ) = p * Real.sqrt p := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ = p ^ ((1 : ℝ) + 1 / 2) := by norm_num
      _ = p ^ (1 : ℝ) * p ^ (1 / 2 : ℝ) := Real.rpow_add_of_nonneg hp (by norm_num) (by norm_num)
      _ = _ := by rw [Real.rpow_one]
  calc
    _ ≤ 3 * (C * p ^ (3 / 2 : ℝ) + q * p) := three_hyperplane_error_recursion W hn hr hd
    _ = 3 * (C * Real.sqrt p + q) * p := by rw [hPow]; ring
    _ ≤ 3 * (C * Real.sqrt t + q) * p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) hC) le_rfl) (by norm_num)) hp
    _ = _ := rfl

/-- Iteration of phase two with a fixed threshold and degree, keeping the
actual bit errors below the threshold throughout. -/
theorem three_hyperplane_error_iterate {n r k d : ℕ} (W : DMC Bool (Fin k)) (hn : 1 ≤ n)
    (hr : r ≤ n) (hd : 4 * d ≤ r) {t : ℝ} (ht : extrinsicBitError (m := n) (r := r) W ≤ t)
    (hF : smallErrorFactor (d := d) W t ≤ 1) (s : ℕ) :
    extrinsicBitError (m := n + s) (r := r) W ≤ smallErrorFactor (d := d) W t ^ s * extrinsicBitError (m := n) (r := r) W ∧
      extrinsicBitError (m := n + s) (r := r) W ≤ t := by
  let F := smallErrorFactor (d := d) W t
  have hF₀ : 0 ≤ F := smallErrorFactor_nonneg W t
  induction s with
  | zero => simp [ht]
  | succ s ih =>
      have hs := three_hyperplane_error_le_factor W (n := n+s) (by omega) (by omega) hd ih.2
      refine ⟨hs.trans ?_, hs.trans ?_⟩
      · rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left ih.1 hF₀
      · exact (mul_le_of_le_one_left (extrinsicBitError_nonneg W) hF).trans ih.2

/-- The finite two-phase schedule on actual extrinsic bit-MAP errors, from
an explicit starting variance lower bound. -/
theorem finite_two_phase_bit_error_bound {n r k d : ℕ} (W : DMC Bool (Fin k)) (hn : 1 ≤ n)
    (hr : r ≤ n) (hd : 4 * d ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (h₀ : δ ≤ extrinsicPosteriorSecondMoment (m := n) (r := r) W) (s : ℕ)
    (hF : smallErrorFactor (d := d) W ((3 / 4 : ℝ)^s / (2 * δ)) ≤ 1) :
    extrinsicBitError (m := n + s + s) (r := r) W ≤
      smallErrorFactor (d := d) W ((3 / 4 : ℝ)^s / (2 * δ)) ^ s * ((3 / 4 : ℝ)^s / (2 * δ)) := by
  have hPhaseOne := first_phase_bit_error_le W hn hr hδ h₀ s
  have hPhaseTwo := (three_hyperplane_error_iterate W (n := n+s) (by omega) (by omega) hd hPhaseOne hF s).1
  exact hPhaseTwo.trans (mul_le_mul_of_nonneg_left hPhaseOne (pow_nonneg (smallErrorFactor_nonneg W _) _))

run_cmd do
  for result in #[``extrinsicPosterior_abs_le_one, ``mean_abs_extrinsic_posterior_le_sqrt,
      ``extrinsic_bit_error_le_one_sub_secondMoment, ``two_hyperplane_variance_iterate,
      ``first_phase_bit_error_le, ``three_hyperplane_error_le_factor, ``three_hyperplane_error_iterate,
      ``finite_two_phase_bit_error_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
