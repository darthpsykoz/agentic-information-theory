import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.HyperplaneRestrictions
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.ExtrinsicBitMap

/-! The three-hyperplane extrinsic error recursion. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory Finset
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2
private abbrev Subspace (m : ℕ) := Submodule (ZMod 2) (Point m)

private noncomputable local instance boostingErrorJointSupportFintype (m r k : ℕ) (W : DMC Bool (Fin k)) :
    Fintype (JointSupport (m := m) (r := r) W) := Fintype.ofFinite _

/-- Pull an ambient punctured observation back to the non-origin coordinates of a hyperplane. -/
noncomputable def restrictPuncturedOutput {n k : ℕ} (H : Hyperplane (n + 1)) (z : PuncturedOutput (n + 1) k) :
    PuncturedOutput n k := fun i => z ⟨hyperplaneCoordinates H i.val, fun h => by
      have he : hyperplaneCoordinates H i.val = hyperplaneCoordinates H 0 := by
        apply Subtype.ext
        rw [LinearEquiv.map_zero]
        change (hyperplaneCoordinates H i.val : Point (n + 1)) = 0
        exact h
      exact i.property ((hyperplaneCoordinates H).injective he)⟩

/-- Extrinsic bit-MAP in the actual lower-dimensional law, pulled back to an
ambient hyperplane through the origin. -/
noncomputable def hyperplaneExtrinsicDecision {n r k : ℕ} (W : DMC Bool (Fin k)) (H : Hyperplane (n + 1))
    (z : PuncturedOutput (n + 1) k) : ZMod 2 := extrinsicDecision (r := r) W (restrictPuncturedOutput H z)

private theorem hyperplaneExtrinsicError_pullback {n r k : ℕ} (W : DMC Bool (Fin k)) (H : Hyperplane (n + 1)) :
    extrinsicErrorIndicator (r := r) W (hyperplaneExtrinsicDecision (r := r) W H) =
      fun a => extrinsicErrorIndicator W (extrinsicDecision (r := r) W)
        (restrictJointSupport W (hyperplaneCoordinates H) a) := by
  funext a
  unfold extrinsicErrorIndicator hyperplaneExtrinsicDecision
  let e := hyperplaneCoordinates H
  have h0 : (e (0 : Point n) : Point (n + 1)) = 0 := congrArg Subtype.val e.map_zero
  change (if extrinsicDecision (r := r) W (fun x : NonOrigin n => a.val.2 (e x.val)) ≠ a.val.1.val 0 then (1 : ℝ) else 0) =
    if extrinsicDecision (r := r) W (fun x : NonOrigin n => a.val.2 (e x.val)) ≠ a.val.1.val (e 0) then 1 else 0
  rw [h0]

/-- The probability of a pair of distinct hyperplane errors satisfies the
small-event bound on the actual joint law. -/
theorem two_hyperplane_error_product_le {n r k d : ℕ} (W : DMC Bool (Fin k)) (hr : r ≤ n) (hd : 4 * d ≤ r)
    {H K : Hyperplane (n + 1)} (h : H ≠ K) :
    jointExpectation (r := r) W (fun a =>
      extrinsicErrorIndicator W (hyperplaneExtrinsicDecision (r := r) W H) a *
      extrinsicErrorIndicator W (hyperplaneExtrinsicDecision (r := r) W K) a) ≤
      productHypercontractiveConstant (minimumPositiveAtom (uniformJointSiteLaw W)) ^ (2 ^ d) *
        (extrinsicBitError (m := n) (r := r) W) ^ (3 / 2 : ℝ) +
        ((2 : ℝ)^d)⁻¹ * extrinsicBitError (m := n) (r := r) W := by
  classical
  let f := extrinsicErrorIndicator (m := n) (r := r) W (extrinsicDecision (r := r) W)
  let F (H : Hyperplane (n + 1)) (a : JointSupport (m := n + 1) (r := r) W) :=
    f (restrictJointSupport W (hyperplaneCoordinates H) a)
  let J : Subspace (n + 1) := H.val ⊓ K.val
  let P := supportProjection (r := r) W (↑J : Set (Point (n + 1)))
  let p := extrinsicBitError (m := n) (r := r) W
  let B := productHypercontractiveConstant (minimumPositiveAtom (uniformJointSiteLaw W)) ^ (2 ^ d) * p ^ (3 / 2 : ℝ) +
    ((2 : ℝ)^d)⁻¹ * p
  have hInd (a : JointSupport (m := n) (r := r) W) : f a = 0 ∨ f a = 1 := by
    unfold f extrinsicErrorIndicator
    split <;> simp
  have hBound {H₁ H₂ : Hyperplane (n + 1)} (h : H₁ ≠ H₂) :
      supportInner W
        (supportProjection W (↑(H₁.val ⊓ H₂.val : Subspace (n + 1)) : Set (Point (n + 1))) (F H₁))
        (supportProjection W (↑(H₁.val ⊓ H₂.val : Subspace (n + 1)) : Set (Point (n + 1))) (F H₁)) ≤ B := by
    rw [supportInner_projection_intersection W h f]
    exact hypercontractive_small_event_hyperplane_bound W hr hd (extrinsic_error_indicator_invariant W)
      hInd (intersectionHyperplane h)
  have hH : supportInner W (P (F H)) (P (F H)) ≤ B := hBound h
  have hK : supportInner W (P (F K)) (P (F K)) ≤ B := by simpa only [inf_comm K.val H.val, P, J] using hBound h.symm
  have hB : 0 ≤ B := (show 0 ≤ supportInner W (P (F H)) (P (F H)) from by
    rw [supportInner_eq_sum]
    exact sum_nonneg fun a _ => mul_nonneg (jointAtom_nonneg W a.val) (mul_self_nonneg _)).trans hH
  simp_rw [hyperplaneExtrinsicError_pullback]
  change jointExpectation W (fun a => F H a * F K a) ≤ B
  calc
    _ = supportInner W (F H) (F K) := (supportInner_eq_sum W (F H) (F K)).symm
    _ = supportInner W (P (F H)) (P (F K)) := supportInner_eq_intersection W H.val K.val _ _
      (supportProjection_restriction_fixed W (hyperplaneCoordinates H) f)
      (supportProjection_restriction_fixed W (hyperplaneCoordinates K) f)
    _ ≤ Real.sqrt (supportInner W (P (F H)) (P (F H))) * Real.sqrt (supportInner W (P (F K)) (P (F K))) :=
      supportInner_le_sqrt_mul_sqrt W _ _
    _ ≤ Real.sqrt B * Real.sqrt B :=
      mul_le_mul (Real.sqrt_le_sqrt hH) (Real.sqrt_le_sqrt hK) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = B := Real.mul_self_sqrt hB

private def binaryMajority (a b c : ZMod 2) : ZMod 2 := if a = b then a else c

private def bitError (a b : ZMod 2) : ℝ := if a ≠ b then 1 else 0

private theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by decide +revert

private theorem binaryMajority_error_le (a b c truth : ZMod 2) :
    bitError (binaryMajority a b c) truth ≤
      bitError a truth * bitError b truth + bitError a truth * bitError c truth + bitError b truth * bitError c truth := by
  rcases bit_cases a with ha | ha <;> rcases bit_cases b with hb | hb <;> rcases bit_cases c with hc | hc <;>
    rcases bit_cases truth with ht | ht <;> norm_num [binaryMajority, bitError, ha, hb, hc, ht]

private theorem jointExpectation_monotone {m r k : ℕ} (W : DMC Bool (Fin k))
    {f g : JointSupport (m := m) (r := r) W → ℝ} (h : ∀ a, f a ≤ g a) :
    jointExpectation W f ≤ jointExpectation W g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (jointAtom_nonneg W a.val)

private theorem jointExpectation_add {m r k : ℕ} (W : DMC Bool (Fin k))
    (f g : JointSupport (m := m) (r := r) W → ℝ) :
    jointExpectation W (fun a => f a + g a) = jointExpectation W f + jointExpectation W g := by
  simp only [jointExpectation, mul_add, sum_add_distrib]

/-- Lemma 5(2), the three-hyperplane small-error recurrence, for the actual
extrinsic bit-MAP risks in the two consecutive dimensions. -/
theorem three_hyperplane_error_recursion {n r k d : ℕ} (W : DMC Bool (Fin k)) (hn : 1 ≤ n)
    (hr : r ≤ n) (hd : 4 * d ≤ r) :
    extrinsicBitError (m := n + 1) (r := r) W ≤
      3 * (productHypercontractiveConstant (minimumPositiveAtom (uniformJointSiteLaw W)) ^ (2 ^ d) *
        (extrinsicBitError (m := n) (r := r) W) ^ (3 / 2 : ℝ) +
        ((2 : ℝ)^d)⁻¹ * extrinsicBitError (m := n) (r := r) W) := by
  classical
  obtain ⟨H⟩ := three_hyperplanes hn
  let a := hyperplaneExtrinsicDecision (r := r) W (H 0)
  let b := hyperplaneExtrinsicDecision (r := r) W (H 1)
  let c := hyperplaneExtrinsicDecision (r := r) W (H 2)
  let D (z : PuncturedOutput (n + 1) k) := binaryMajority (a z) (b z) (c z)
  let A := extrinsicErrorIndicator (r := r) W a
  let B := extrinsicErrorIndicator (r := r) W b
  let C := extrinsicErrorIndicator (r := r) W c
  have hInc : jointExpectation (r := r) W (extrinsicErrorIndicator W D) ≤
      jointExpectation W (fun z => A z * B z + A z * C z + B z * C z) := by
    apply jointExpectation_monotone
    intro z
    exact binaryMajority_error_le (a (punctureOutput z.val.2)) (b (punctureOutput z.val.2))
      (c (punctureOutput z.val.2)) (z.val.1.val 0)
  refine (extrinsic_bit_map_optimal W D).trans (hInc.trans ?_)
  rw [jointExpectation_add, jointExpectation_add]
  have h01 := two_hyperplane_error_product_le W hr hd (H.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have h02 := two_hyperplane_error_product_le W hr hd (H.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  have h12 := two_hyperplane_error_product_le W hr hd (H.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  exact (add_le_add (add_le_add h01 h02) h12).trans (by ring_nf; rfl)

run_cmd do
  for result in #[``hyperplaneExtrinsicDecision, ``two_hyperplane_error_product_le,
      ``three_hyperplane_error_recursion] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
