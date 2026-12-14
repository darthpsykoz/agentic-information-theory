import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.PuncturedLaw

/-! The symmetry-free extrinsic origin projection of a Reed–Muller codeword. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2

/-- The origin bit represented by `(-1)^X₀`. -/
def originSign {m r : ℕ} (c : reedMullerCode m r) : ℝ := if c.val 0 = 1 then -1 else 1

/-- Conditional mean of the origin sign given the punctured channel output.
The value on a zero-mass observation is zero. -/
noncomputable def extrinsicPosteriorBias {m r k : ℕ} (W : DMC Bool (Fin k))
    (z : PuncturedOutput m k) : ℝ := by
  classical
  exact (∑ c : reedMullerCode m r, puncturedAtom W c z * originSign c) / ∑ c : reedMullerCode m r, puncturedAtom W c z

/-- The extrinsic posterior evaluated on a positive joint observation atom. -/
noncomputable def extrinsicJointPosterior {m r k : ℕ} (W : DMC Bool (Fin k))
    (a : JointSupport (m := m) (r := r) W) : ℝ := extrinsicPosteriorBias (r := r) W (punctureOutput a.val.2)

/-- The manuscript's `aₙ`, the second moment of the extrinsic posterior. -/
noncomputable def extrinsicPosteriorSecondMoment {m r k : ℕ} (W : DMC Bool (Fin k)) : ℝ :=
  jointExpectation (m := m) (r := r) W (fun a => extrinsicJointPosterior W a ^ 2)

private noncomputable local instance originJointSupportFintype (m r k : ℕ) (W : DMC Bool (Fin k)) :
    Fintype (JointSupport (m := m) (r := r) W) := Fintype.ofFinite _

/-- Extending an observable to ambient zero-mass states leaves its expectation unchanged. -/
theorem jointExpectation_ambient {m r k : ℕ} (W : DMC Bool (Fin k)) (f : JointState m r k → ℝ) :
    jointExpectation W (fun a => f a.val) = (by classical exact ∑ a, jointAtom W a * f a) := by
  classical
  unfold jointExpectation
  rw [← sum_subtype (univ.filter (fun a : JointState m r k => 0 < jointAtom W a))
    (fun a => by simp) (fun a => jointAtom W a * f a), sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases h : 0 < jointAtom W a
  · simp [h]
  · have hz := le_antisymm (le_of_not_gt h) (jointAtom_nonneg W a)
    simp [hz]

/-- Multiplying the extrinsic posterior by an observation atom's mass
recovers its unnormalized signed mass, including zero-mass observations. -/
theorem extrinsicPosteriorBias_mul_mass {m r k : ℕ} (W : DMC Bool (Fin k)) (z : PuncturedOutput m k) :
    (by classical exact (∑ c : reedMullerCode m r, puncturedAtom W c z) * extrinsicPosteriorBias (r := r) W z) =
      (by classical exact ∑ c : reedMullerCode m r, puncturedAtom W c z * originSign c) := by
  classical
  let q := ∑ c : reedMullerCode m r, puncturedAtom W c z
  change q * (_ / q) = _
  by_cases h : q = 0
  · have hz (c : reedMullerCode m r) : puncturedAtom W c z = 0 := by
      have hle : puncturedAtom W c z ≤ q := single_le_sum (fun c _ => puncturedAtom_nonneg W c z) (mem_univ c)
      rw [h] at hle
      exact le_antisymm hle (puncturedAtom_nonneg W c z)
    simp [h, hz]
  · rw [← mul_div_assoc, mul_div_cancel_left₀ _ h]

/-- The tower identity for an arbitrary extrinsic estimator, on the actual
punctured-law atoms. -/
theorem extrinsicPosterior_tower {m r k : ℕ} (W : DMC Bool (Fin k)) (f : PuncturedOutput m k → ℝ) :
    (by classical exact ∑ c : reedMullerCode m r, ∑ z, puncturedAtom W c z * (extrinsicPosteriorBias (r := r) W z * f z)) =
      (by classical exact ∑ c : reedMullerCode m r, ∑ z, puncturedAtom W c z * (originSign c * f z)) := by
  classical
  calc
    _ = ∑ z, ∑ c : reedMullerCode m r, puncturedAtom W c z * (extrinsicPosteriorBias (r := r) W z * f z) := sum_comm
    _ = ∑ z, ∑ c : reedMullerCode m r, puncturedAtom W c z * (originSign c * f z) := by
      apply sum_congr rfl
      intro z _
      simp_rw [← mul_assoc, ← sum_mul, extrinsicPosteriorBias_mul_mass]
    _ = _ := sum_comm

private theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by decide +revert

private theorem sign_mul_eq_bits {m r : ℕ} (c : reedMullerCode m r) (x : ℝ) :
    originSign c * x = (if c.val 0 = 0 then x else 0) - (if c.val 0 = 1 then x else 0) := by
  rcases bit_cases (c.val 0) with h | h <;> simp [originSign, h]

private theorem originSign_mean_zero {m r k : ℕ} (W : DMC Bool (Fin k)) :
    (by classical exact ∑ c : reedMullerCode m r, ∑ z, puncturedAtom W c z * originSign c) = (0 : ℝ) := by
  classical
  simp_rw [← sum_mul, sum_puncturedAtom, mul_comm _ (originSign _), sign_mul_eq_bits, sum_sub_distrib]
  rw [uniform_origin_bit, uniform_origin_bit, sub_self]

private noncomputable def originMeanNumerator {m r k : ℕ} (W : DMC Bool (Fin k)) (b : ZMod 2) : ℝ := by
  classical
  exact ∑ c : reedMullerCode m r, if c.val 0 = b then
    ∑ z, puncturedAtom W c z * extrinsicPosteriorBias (r := r) W z else 0

private theorem originMeanNumerator_add {m r k : ℕ} (W : DMC Bool (Fin k)) :
    originMeanNumerator (m := m) (r := r) W 0 + originMeanNumerator (m := m) (r := r) W 1 = 0 := by
  classical
  calc
    _ = ∑ c : reedMullerCode m r, ∑ z, puncturedAtom W c z * extrinsicPosteriorBias (r := r) W z := by
      unfold originMeanNumerator
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro c _
      rcases bit_cases (c.val 0) with h | h <;> simp [h]
    _ = ∑ c : reedMullerCode m r, ∑ z, puncturedAtom W c z * originSign c := by
      simpa only [mul_one] using extrinsicPosterior_tower (r := r) W (fun _ : PuncturedOutput m k => 1)
    _ = 0 := originSign_mean_zero W

private theorem originMeanNumerator_sub {m r k : ℕ} (W : DMC Bool (Fin k)) :
    originMeanNumerator (m := m) (r := r) W 0 - originMeanNumerator (m := m) (r := r) W 1 =
      extrinsicPosteriorSecondMoment (m := m) (r := r) W := by
  classical
  let T := extrinsicPosteriorBias (m := m) (r := r) W
  have hSecond : extrinsicPosteriorSecondMoment (m := m) (r := r) W =
      ∑ c : reedMullerCode m r, ∑ z, puncturedAtom W c z * (T z * T z) := by
    simp only [extrinsicPosteriorSecondMoment, extrinsicJointPosterior, pow_two]
    exact (jointExpectation_ambient W (fun a => T (punctureOutput a.2) * T (punctureOutput a.2))).trans
      (jointAtom_expectation_eq_punctured W fun _ z => T z * T z)
  rw [hSecond, extrinsicPosterior_tower W T]
  unfold originMeanNumerator
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro c _
  rcases bit_cases (c.val 0) with h | h
  · simp [originSign, h, T]
  · simp [originSign, h, T, mul_neg, ← sum_neg_distrib]

/-- Lemma 4 on the original joint support: conditioning the extrinsic
posterior on the origin word and observation yields its second moment
multiplied by the origin sign. -/
theorem extrinsic_origin_projection {m r k : ℕ} (W : DMC Bool (Fin k)) (_hr : r ≤ m) :
    supportProjection W ({0} : Set (Point m)) (extrinsicJointPosterior (r := r) W) =
      fun a => extrinsicPosteriorSecondMoment (m := m) (r := r) W * originSign a.val.1 := by
  classical
  funext a
  let T := extrinsicPosteriorBias (m := m) (r := r) W
  change supportProjection W ({0} : Set (Point m)) (fun a => T (punctureOutput a.val.2)) a = _
  rw [supportProjection_ambient W _ (fun b => T (punctureOutput b.2)), jointProjection,
    jointOrigin_fiber_expectation W a.val T]
  let b := a.val.1.val 0
  let q := W.trans (decide (b = 1)) (a.val.2 0)
  have hq : q ≠ 0 := by
    intro hq
    have hp := a.property
    rw [jointAtom_eq_puncturedAtom_mul, show W.trans (decide (a.val.1.val 0 = 1)) (a.val.2 0) = q from rfl,
      hq, mul_zero] at hp
    exact lt_irrefl 0 hp
  have hMass : jointAtomMass W ({0} : Set (Point m)) a.val = q * (1 / 2) := by
    simpa only [jointAtomMass, mul_one, sum_puncturedAtom, uniform_origin_bit, q, b] using
      jointOrigin_fiber_expectation W a.val (fun _ => 1)
  rw [hMass]
  change (q * originMeanNumerator (m := m) (r := r) W b) / (q * (1 / 2)) = _
  rw [mul_div_mul_left _ _ hq]
  have hsum := originMeanNumerator_add (m := m) (r := r) W
  have hdiff := originMeanNumerator_sub (m := m) (r := r) W
  have hbit := bit_cases b
  change originMeanNumerator (m := m) (r := r) W b / (1 / 2) =
    extrinsicPosteriorSecondMoment (m := m) (r := r) W * (if b = 1 then -1 else 1)
  rcases hbit with h | h <;> rw [h] <;> norm_num <;> linarith

run_cmd do
  for result in #[``jointExpectation_ambient, ``extrinsicPosteriorBias_mul_mass, ``extrinsicPosterior_tower,
      ``extrinsic_origin_projection] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
