import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.ExtrinsicOrigin

/-! Optimal extrinsic bit decisions and their exact joint-law risk. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open scoped BigOperators

private theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by decide +revert

/-- The mass of an origin bit together with a prescribed punctured output. -/
noncomputable def originBitMass {m r k : ℕ} (W : DMC Bool (Fin k)) (z : PuncturedOutput m k) (b : ZMod 2) : ℝ := by
  classical
  exact ∑ c : reedMullerCode m r, if c.val 0 = b then puncturedAtom W c z else 0

/-- The marginal mass of a punctured output atom. -/
noncomputable def extrinsicOutputMass {m r k : ℕ} (W : DMC Bool (Fin k)) (z : PuncturedOutput m k) : ℝ := by
  classical
  exact ∑ c : reedMullerCode m r, puncturedAtom W c z

/-- Origin bit and punctured-output atom masses are nonnegative. -/
theorem originBitMass_nonneg {m r k : ℕ} (W : DMC Bool (Fin k)) (z : PuncturedOutput m k) (b : ZMod 2) :
    0 ≤ originBitMass (r := r) W z b := by
  unfold originBitMass
  exact sum_nonneg (fun c _ => by split <;> first | exact puncturedAtom_nonneg W c z | exact le_rfl)

/-- The output atom is the sum of its two origin-bit atom masses. -/
theorem extrinsicOutputMass_eq_bits {m r k : ℕ} (W : DMC Bool (Fin k)) (z : PuncturedOutput m k) :
    extrinsicOutputMass (r := r) W z = originBitMass (r := r) W z 0 + originBitMass (r := r) W z 1 := by
  classical
  unfold originBitMass extrinsicOutputMass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rcases bit_cases (c.val 0) with h | h <;> simp [h]

/-- The posterior bias is the normalized difference of the two origin-bit masses. -/
theorem extrinsicPosteriorBias_eq_bit_masses {m r k : ℕ} (W : DMC Bool (Fin k)) (z : PuncturedOutput m k) :
    extrinsicPosteriorBias (r := r) W z =
      (originBitMass (r := r) W z 0 - originBitMass (r := r) W z 1) / extrinsicOutputMass (r := r) W z := by
  classical
  unfold extrinsicPosteriorBias originBitMass extrinsicOutputMass
  rw [← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro c _
  rcases bit_cases (c.val 0) with h | h <;> simp [originSign, h]

/-- The manuscript's extrinsic sign decision. Ties produce the zero bit. -/
noncomputable def extrinsicDecision {m r k : ℕ} (W : DMC Bool (Fin k)) (z : PuncturedOutput m k) : ZMod 2 := by
  classical
  exact if extrinsicPosteriorBias (r := r) W z < 0 then 1 else 0

/-- The error indicator of a deterministic extrinsic decoder on the actual joint support. -/
noncomputable def extrinsicErrorIndicator {m r k : ℕ} (W : DMC Bool (Fin k)) (d : PuncturedOutput m k → ZMod 2)
    (a : JointSupport (m := m) (r := r) W) : ℝ :=
  if d (punctureOutput a.val.2) ≠ a.val.1.val 0 then 1 else 0

/-- The extrinsic bit-MAP error parameter `pₙ`. -/
noncomputable def extrinsicBitError {m r k : ℕ} (W : DMC Bool (Fin k)) : ℝ :=
  jointExpectation (m := m) (r := r) W (extrinsicErrorIndicator W (extrinsicDecision (r := r) W))

private noncomputable def extrinsicLossAtom {m r k : ℕ} (W : DMC Bool (Fin k))
    (z : PuncturedOutput m k) (b : ZMod 2) : ℝ := by
  classical
  exact ∑ c : reedMullerCode m r, if b ≠ c.val 0 then puncturedAtom W c z else 0

private theorem extrinsicLossAtom_zero {m r k : ℕ} (W : DMC Bool (Fin k)) (z : PuncturedOutput m k) :
    extrinsicLossAtom (r := r) W z 0 = originBitMass (r := r) W z 1 := by
  classical
  unfold extrinsicLossAtom originBitMass
  apply sum_congr rfl
  intro c _
  rcases bit_cases (c.val 0) with h | h <;> simp [h]

private theorem extrinsicLossAtom_one {m r k : ℕ} (W : DMC Bool (Fin k)) (z : PuncturedOutput m k) :
    extrinsicLossAtom (r := r) W z 1 = originBitMass (r := r) W z 0 := by
  classical
  unfold extrinsicLossAtom originBitMass
  apply sum_congr rfl
  intro c _
  rcases bit_cases (c.val 0) with h | h <;> simp [h]

private theorem extrinsicLossAtom_map {m r k : ℕ} (W : DMC Bool (Fin k)) (z : PuncturedOutput m k) :
    extrinsicLossAtom (r := r) W z (extrinsicDecision (r := r) W z) =
      min (originBitMass (r := r) W z 0) (originBitMass (r := r) W z 1) := by
  classical
  let a := originBitMass (r := r) W z 0
  let b := originBitMass (r := r) W z 1
  let q := extrinsicOutputMass (r := r) W z
  have hq : q = a + b := extrinsicOutputMass_eq_bits W z
  have ha : 0 ≤ a := originBitMass_nonneg W z 0
  have hb : 0 ≤ b := originBitMass_nonneg W z 1
  have hT : extrinsicPosteriorBias (r := r) W z = (a - b) / q := extrinsicPosteriorBias_eq_bit_masses W z
  unfold extrinsicDecision
  rw [hT]
  change extrinsicLossAtom (r := r) W z (if (a - b) / q < 0 then 1 else 0) = min a b
  by_cases h : q = 0
  · rw [h, div_zero, ite_eq_right (lt_irrefl _), extrinsicLossAtom_zero]
    exact (min_eq_right (by linarith : b ≤ a)).symm
  · have hpos : 0 < q := lt_of_le_of_ne (by rw [hq]; exact add_nonneg ha hb) (Ne.symm h)
    by_cases hab : a < b
    · have hs : (a - b) / q < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hab) hpos
      rw [ite_eq_left hs, extrinsicLossAtom_one]
      exact (min_eq_left hab.le).symm
    · have hs : ¬ (a - b) / q < 0 := not_lt.mpr (div_nonneg (sub_nonneg.mpr (le_of_not_gt hab)) hpos.le)
      rw [ite_eq_right hs, extrinsicLossAtom_zero]
      exact (min_eq_right (le_of_not_gt hab)).symm

private theorem expect_extrinsicError_eq_sum {m r k : ℕ} (W : DMC Bool (Fin k)) (d : PuncturedOutput m k → ZMod 2) :
    jointExpectation (r := r) W (extrinsicErrorIndicator W d) = ∑ z, extrinsicLossAtom (r := r) W z (d z) := by
  classical
  let f (a : JointState m r k) := if d (punctureOutput a.2) ≠ a.1.val 0 then (1 : ℝ) else 0
  change jointExpectation W (fun a => f a.val) = _
  rw [jointExpectation_ambient W f]
  have h := jointAtom_expectation_eq_punctured W
    (fun (c : reedMullerCode m r) (z : PuncturedOutput m k) => if d z ≠ c.val 0 then (1 : ℝ) else 0)
  change (∑ a, jointAtom W a * f a) = _ at h
  rw [h, sum_comm]
  apply sum_congr rfl
  intro z _
  unfold extrinsicLossAtom
  simp only [mul_ite, mul_one, mul_zero]

/-- The extrinsic sign decision minimizes average origin error among all
deterministic decoders of the punctured output, including ties. -/
theorem extrinsic_bit_map_optimal {m r k : ℕ} (W : DMC Bool (Fin k)) (d : PuncturedOutput m k → ZMod 2) :
    extrinsicBitError (m := m) (r := r) W ≤ jointExpectation (r := r) W (extrinsicErrorIndicator W d) := by
  classical
  unfold extrinsicBitError
  rw [expect_extrinsicError_eq_sum, expect_extrinsicError_eq_sum]
  apply sum_le_sum
  intro z _
  rw [extrinsicLossAtom_map]
  rcases bit_cases (d z) with h | h
  · rw [h, extrinsicLossAtom_zero]
    exact min_le_right ..
  · rw [h, extrinsicLossAtom_one]
    exact min_le_left ..

private theorem extrinsicLossAtom_formula {m r k : ℕ} (W : DMC Bool (Fin k)) (z : PuncturedOutput m k) :
    min (originBitMass (r := r) W z 0) (originBitMass (r := r) W z 1) =
      (extrinsicOutputMass (r := r) W z -
        extrinsicOutputMass (r := r) W z * |extrinsicPosteriorBias (r := r) W z|) / 2 := by
  classical
  let a := originBitMass (r := r) W z 0
  let b := originBitMass (r := r) W z 1
  let q := extrinsicOutputMass (r := r) W z
  let T := extrinsicPosteriorBias (r := r) W z
  change min a b = (q - q * |T|) / 2
  have hq : q = a + b := extrinsicOutputMass_eq_bits W z
  have hq₀ : 0 ≤ q := by rw [hq]; exact add_nonneg (originBitMass_nonneg W z 0) (originBitMass_nonneg W z 1)
  have hs : q * T = a - b := by
    change (∑ c : reedMullerCode m r, puncturedAtom W c z) * extrinsicPosteriorBias (r := r) W z = a - b
    rw [extrinsicPosteriorBias_mul_mass]
    unfold a b originBitMass
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro c _
    rcases bit_cases (c.val 0) with h | h <;> simp [originSign, h]
  have hAbs : q * |T| = |a - b| := calc
    _ = |q| * |T| := by rw [abs_of_nonneg hq₀]
    _ = |q * T| := (abs_mul _ _).symm
    _ = _ := by rw [hs]
  rw [hAbs, hq]
  by_cases h : a ≤ b
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · have h' : b ≤ a := le_of_not_ge h
    rw [min_eq_right h', abs_of_nonneg (sub_nonneg.mpr h')]
    ring

/-- The exact extrinsic bit-MAP formula in the definition of `pₙ`. -/
theorem extrinsic_bit_map_formula {m r k : ℕ} (W : DMC Bool (Fin k)) :
    extrinsicBitError (m := m) (r := r) W =
      (1 - jointExpectation (m := m) (r := r) W (fun a => |extrinsicJointPosterior W a|)) / 2 := by
  classical
  let T := extrinsicPosteriorBias (m := m) (r := r) W
  let q := extrinsicOutputMass (m := m) (r := r) W
  have hT : jointExpectation (m := m) (r := r) W (fun a => |extrinsicJointPosterior W a|) = ∑ z, q z * |T z| := by
    have h := (jointExpectation_ambient W (fun (a : JointState m r k) => |T (punctureOutput a.2)|)).trans
      (jointAtom_expectation_eq_punctured W fun _ z => |T z|)
    change jointExpectation (m := m) (r := r) W (fun a => |extrinsicJointPosterior W a|) = _ at h
    rw [h, sum_comm]
    exact sum_congr rfl fun z _ => (sum_mul ..).symm
  have hq : (∑ z, q z) = 1 := by
    unfold q extrinsicOutputMass
    rw [sum_comm]
    simp only [sum_puncturedAtom, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    exact mul_one_div_cancel (by exact_mod_cast Nat.card_pos.ne')
  rw [hT, ← hq]
  unfold extrinsicBitError
  rw [expect_extrinsicError_eq_sum]
  simp_rw [extrinsicLossAtom_map, extrinsicLossAtom_formula]
  change (∑ z, (q z - q z * |T z|) / 2) = _
  rw [← sum_div, sum_sub_distrib]

private abbrev Point (m : ℕ) := Fin m → ZMod 2

open InfoTheory.Solutions.ReedMullerCapacityGeneralDmcSupport (reedMullerCode_comp_linear)

private def relabelRMWord {m r : ℕ} (A : Point m ≃ₗ[ZMod 2] Point m) : reedMullerCode m r ≃ reedMullerCode m r :=
  let mapCodeword (A : Point m ≃ₗ[ZMod 2] Point m) (c : reedMullerCode m r) : reedMullerCode m r :=
    ⟨fun x => c.val (A x), reedMullerCode_comp_linear c.property A.toLinearMap⟩
  ⟨mapCodeword A, mapCodeword A.symm,
    fun _ => Subtype.ext (funext fun x => by simp [mapCodeword]),
    fun _ => Subtype.ext (funext fun x => by simp [mapCodeword])⟩

private def relabelNonOrigin {m : ℕ} (A : Point m ≃ₗ[ZMod 2] Point m) : NonOrigin m ≃ NonOrigin m :=
  A.toEquiv.subtypeEquiv fun x => by
    change x ≠ 0 ↔ A x ≠ 0
    exact ⟨fun hx h => hx (A.injective (h.trans A.map_zero.symm)), fun h hx => h (hx ▸ A.map_zero)⟩

private theorem puncturedAtom_relabel {m r k : ℕ} (W : DMC Bool (Fin k))
    (A : Point m ≃ₗ[ZMod 2] Point m) (c : reedMullerCode m r) (z : PuncturedOutput m k) :
    puncturedAtom W (relabelRMWord A c) (fun i => z (relabelNonOrigin A i)) = puncturedAtom W c z := by
  classical
  unfold puncturedAtom
  congr 1
  exact (relabelNonOrigin A).prod_comp (fun i => W.trans (decide (c.val i.val = 1)) (z i))

private theorem originBitMass_relabel {m r k : ℕ} (W : DMC Bool (Fin k))
    (A : Point m ≃ₗ[ZMod 2] Point m) (z : PuncturedOutput m k) (b : ZMod 2) :
    originBitMass (r := r) W (fun i => z (relabelNonOrigin A i)) b = originBitMass (r := r) W z b := by
  classical
  unfold originBitMass
  rw [← (relabelRMWord A).sum_comp (fun c : reedMullerCode m r => if c.val 0 = b then
    puncturedAtom W c (fun i => z (relabelNonOrigin A i)) else 0)]
  apply sum_congr rfl
  intro c _
  have h₀ : (relabelRMWord A c).val 0 = c.val 0 := by
    change c.val (A 0) = c.val 0
    rw [A.map_zero]
  rw [h₀, puncturedAtom_relabel]

private theorem extrinsicPosteriorBias_relabel {m r k : ℕ} (W : DMC Bool (Fin k))
    (A : Point m ≃ₗ[ZMod 2] Point m) (z : PuncturedOutput m k) :
    extrinsicPosteriorBias (r := r) W (fun i => z (relabelNonOrigin A i)) = extrinsicPosteriorBias (r := r) W z := by
  rw [extrinsicPosteriorBias_eq_bit_masses, extrinsicPosteriorBias_eq_bit_masses,
    extrinsicOutputMass_eq_bits, extrinsicOutputMass_eq_bits]
  simp only [originBitMass_relabel]

/-- The actual extrinsic posterior is invariant under linear coordinate relabeling. -/
theorem extrinsic_joint_posterior_invariant {m r k : ℕ} (W : DMC Bool (Fin k)) :
    LinearInvariant W (extrinsicJointPosterior (m := m) (r := r) W) := by
  intro A a
  exact extrinsicPosteriorBias_relabel (r := r) W A (punctureOutput a.val.2)

/-- The origin error indicator of extrinsic bit-MAP has the linear invariance
used in the hyperplane error-boosting argument. -/
theorem extrinsic_error_indicator_invariant {m r k : ℕ} (W : DMC Bool (Fin k)) :
    LinearInvariant W (extrinsicErrorIndicator (m := m) (r := r) W (extrinsicDecision (r := r) W)) := by
  classical
  intro A a
  have h₀ : (relabelJointSupport W A a).val.1.val 0 = a.val.1.val 0 := by
    change a.val.1.val (A 0) = a.val.1.val 0
    rw [A.map_zero]
  have hT := extrinsic_joint_posterior_invariant (m := m) (r := r) W A a
  unfold extrinsicErrorIndicator extrinsicDecision
  rw [h₀]
  change (if (if extrinsicJointPosterior W (relabelJointSupport W A a) < 0 then 1 else 0) ≠ a.val.1.val 0
      then (1 : ℝ) else 0) =
      (if (if extrinsicJointPosterior W a < 0 then 1 else 0) ≠ a.val.1.val 0 then 1 else 0)
  rw [hT]

run_cmd do
  for result in #[``originBitMass_nonneg, ``extrinsicOutputMass_eq_bits, ``extrinsicPosteriorBias_eq_bit_masses,
      ``extrinsic_bit_map_optimal, ``extrinsic_bit_map_formula, ``extrinsic_joint_posterior_invariant,
      ``extrinsic_error_indicator_invariant] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
