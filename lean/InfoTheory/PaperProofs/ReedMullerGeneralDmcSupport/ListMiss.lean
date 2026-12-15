import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.AffineOutputLaw
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.ExtrinsicBitMap
import Mathlib.InformationTheory.Hamming

/-! The actual hard decisions and list-miss probability in the block decoder. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2

/-- The extrinsic bit-MAP estimator translated from the origin to every
coordinate of the received word. -/
noncomputable def extrinsicHardWord {m r k : ℕ} (W : DMC Bool (Fin k))
    (y : Point m → Fin k) : Point m → ZMod 2 :=
  fun x => extrinsicDecision (r := r) W (punctureOutput (translateOutput x y))

private theorem originRisk_on_ambient {m r k : ℕ} (W : DMC Bool (Fin k)) :
    extrinsicBitError (m := m) (r := r) W =
      (by classical exact (∑ a : JointState m r k,
        jointAtom W a * (if extrinsicDecision (r := r) W (punctureOutput a.2) ≠ a.1.val 0 then 1 else 0))) := by
  classical
  let f (a : JointState m r k) : ℝ :=
    if extrinsicDecision (r := r) W (punctureOutput a.2) ≠ a.1.val 0 then 1 else 0
  unfold extrinsicBitError
  trans jointExpectation W (fun a => f a.val)
  · congr 1
  · exact jointExpectation_ambient W f

/-- Translation of the joint law gives the same average error for each
of the actual extrinsic bit decisions. -/
theorem extrinsicHardWord_coordinate_risk {m r k : ℕ} (W : DMC Bool (Fin k)) (x : Point m) :
    (by classical exact (∑ a : JointState m r k,
      jointAtom W a * (if extrinsicHardWord (r := r) W a.2 x ≠ a.1.val x then 1 else 0))) =
      extrinsicBitError (m := m) (r := r) W := by
  classical
  rw [originRisk_on_ambient,
    jointState_translate_expectation W x (fun a =>
      if extrinsicDecision (r := r) W (punctureOutput a.2) ≠ a.1.val 0 then 1 else 0)]
  refine sum_congr rfl fun a _ => ?_
  simp only [extrinsicHardWord, jointStateTranslate_word_origin, jointStateTranslate_output]
  split_ifs with h <;> simp [h]

/-- The expected Hamming distance of the actual hard decisions from the
transmitted word equals the blocklength times the origin bit-error probability. -/
theorem extrinsicHardWord_expected_distance {m r k : ℕ} (W : DMC Bool (Fin k)) :
    (by classical exact (∑ a : JointState m r k,
      jointAtom W a * (hammingDist (extrinsicHardWord (r := r) W a.2) a.1.val : ℝ))) =
      (2:ℝ)^m * extrinsicBitError (m := m) (r := r) W := by
  classical
  simp only [hammingDist, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [extrinsicHardWord_coordinate_risk, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]

/-- The Markov list-miss bound on the actual word-and-output law. -/
theorem extrinsicHardWord_list_miss_le {m r k : ℕ} (W : DMC Bool (Fin k)) {R : ℕ} (hR : 0 < R) :
    (by classical exact ∑ a : JointState m r k,
      if R < hammingDist (extrinsicHardWord (r := r) W a.2) a.1.val then jointAtom W a else 0) ≤
      (2:ℝ)^m / (R:ℝ) * extrinsicBitError (m := m) (r := r) W := by
  classical
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  calc
    _ ≤ ∑ a : JointState m r k, jointAtom W a *
        ((hammingDist (extrinsicHardWord (r := r) W a.2) a.1.val : ℝ)/(R:ℝ)) := by
      apply sum_le_sum
      intro a _
      split_ifs with hd
      · conv_lhs => rw [← mul_one (jointAtom W a)]
        apply mul_le_mul_of_nonneg_left _ (jointAtom_nonneg W a)
        apply (le_div_iff₀ hR').mpr
        simpa using (show (R:ℝ) ≤ (hammingDist (extrinsicHardWord (r := r) W a.2) a.1.val : ℝ) by
          exact_mod_cast hd.le)
      · exact mul_nonneg (jointAtom_nonneg W a) (div_nonneg (by positivity) hR'.le)
    _ = _ := by
      simp only [← mul_div_assoc, ← Finset.sum_div, extrinsicHardWord_expected_distance]
      ring

run_cmd do
  for result in #[``extrinsicHardWord_coordinate_risk, ``extrinsicHardWord_expected_distance,
      ``extrinsicHardWord_list_miss_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
