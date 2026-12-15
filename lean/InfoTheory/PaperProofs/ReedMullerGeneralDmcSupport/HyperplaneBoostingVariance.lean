import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.HyperplaneBoostingErrors

/-! The two-hyperplane extrinsic posterior variance recursion. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2
private abbrev Subspace (m : ℕ) := Submodule (ZMod 2) (Point m)

private noncomputable local instance boostingVarianceJointSupportFintype (m r k : ℕ) (W : DMC Bool (Fin k)) :
    Fintype (JointSupport (m := m) (r := r) W) := Fintype.ofFinite _

private theorem inner_eq_expectation {m r k : ℕ} (W : DMC Bool (Fin k))
    (f g : JointSupport (m := m) (r := r) W → ℝ) :
    supportInner W f g = jointExpectation W (fun a => f a * g a) := supportInner_eq_sum W f g

private theorem inner_symm {m r k : ℕ} (W : DMC Bool (Fin k))
    (f g : JointSupport (m := m) (r := r) W → ℝ) : supportInner W f g = supportInner W g f := by
  rw [inner_eq_expectation, inner_eq_expectation]
  simp only [mul_comm]

private theorem inner_nonneg {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) : 0 ≤ supportInner W f f := by
  rw [supportInner_eq_sum]
  exact sum_nonneg fun a _ => mul_nonneg (jointAtom_nonneg W a.val) (mul_self_nonneg _)

private theorem inner_average {m r k : ℕ} (W : DMC Bool (Fin k))
    (a f g : JointSupport (m := m) (r := r) W → ℝ) :
    supportInner W a (fun x => (f x + g x) / 2) = (supportInner W a f + supportInner W a g) / 2 := by
  simp only [supportInner_eq_sum, ← mul_div_assoc, mul_add]
  rw [← sum_div, sum_add_distrib]

private theorem inner_sub_self {m r k : ℕ} (W : DMC Bool (Fin k))
    (f g : JointSupport (m := m) (r := r) W → ℝ) :
    supportInner W (f - g) (f - g) = supportInner W f f - supportInner W f g -
      supportInner W g f + supportInner W g g := by
  simp only [supportInner_eq_sum, Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib]
  ring

private theorem inner_average_self {m r k : ℕ} (W : DMC Bool (Fin k))
    (f g : JointSupport (m := m) (r := r) W → ℝ) :
    supportInner W (fun x => (f x + g x) / 2) (fun x => (f x + g x) / 2) =
      (supportInner W f f + 2 * supportInner W f g + supportInner W g g) / 4 := by
  rw [inner_average, inner_symm W (fun x => (f x + g x) / 2) f,
    inner_symm W (fun x => (f x + g x) / 2) g, inner_average, inner_average, inner_symm W g f]
  ring

private theorem originSign_sq {m r : ℕ} (c : reedMullerCode m r) : originSign c ^ 2 = 1 := by
  unfold originSign
  split <;> norm_num

/-- The actual positive joint Reed–Muller law has total mass one. -/
theorem jointExpectation_one {m r k : ℕ} (W : DMC Bool (Fin k)) :
    jointExpectation (m := m) (r := r) W (fun _ => 1) = 1 := by
  classical
  have h := (jointExpectation_ambient W (fun _ : JointState m r k => 1)).trans
    (jointAtom_expectation_eq_punctured W (fun (_ : reedMullerCode m r) _ => 1))
  rw [h]
  simp only [mul_one, sum_puncturedAtom, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  exact mul_one_div_cancel (by exact_mod_cast Nat.card_pos.ne')

private theorem inner_posterior_self {m r k : ℕ} (W : DMC Bool (Fin k)) :
    supportInner W (extrinsicJointPosterior (m := m) (r := r) W) (extrinsicJointPosterior (m := m) (r := r) W) =
      extrinsicPosteriorSecondMoment (m := m) (r := r) W := by
  rw [inner_eq_expectation, extrinsicPosteriorSecondMoment]
  simp only [pow_two]

/-- The extrinsic posterior is orthogonal to the origin sign residual
against any estimator using only the punctured observation. -/
theorem extrinsic_inner_tower {m r k : ℕ} (W : DMC Bool (Fin k)) (f : PuncturedOutput m k → ℝ) :
    supportInner W (extrinsicJointPosterior (r := r) W) (fun a => f (punctureOutput a.val.2)) =
      supportInner W (fun a : JointSupport (m := m) (r := r) W => originSign a.val.1) (fun a => f (punctureOutput a.val.2)) := by
  classical
  let T := extrinsicPosteriorBias (m := m) (r := r) W
  rw [inner_eq_expectation, inner_eq_expectation]
  calc
    _ = ∑ c : reedMullerCode m r, ∑ z : PuncturedOutput m k, puncturedAtom W c z * (T z * f z) :=
      (jointExpectation_ambient W (fun a : JointState m r k => T (punctureOutput a.2) * f (punctureOutput a.2))).trans
        (jointAtom_expectation_eq_punctured W fun _ z => T z * f z)
    _ = ∑ c : reedMullerCode m r, ∑ z : PuncturedOutput m k, puncturedAtom W c z * (originSign c * f z) :=
      extrinsicPosterior_tower W f
    _ = _ := ((jointExpectation_ambient W (fun a : JointState m r k => originSign a.1 * f (punctureOutput a.2))).trans
      (jointAtom_expectation_eq_punctured W fun c z => originSign c * f z)).symm

private theorem originSign_inner_posterior {m r k : ℕ} (W : DMC Bool (Fin k)) :
    supportInner W (fun a : JointSupport (m := m) (r := r) W => originSign a.val.1) (extrinsicJointPosterior W) =
      extrinsicPosteriorSecondMoment (m := m) (r := r) W :=
  (extrinsic_inner_tower W (extrinsicPosteriorBias (m := m) (r := r) W)).symm.trans (inner_posterior_self W)

private theorem posterior_hyperplane_energy {n r k : ℕ} (W : DMC Bool (Fin k)) (hr : r ≤ n) (H : Hyperplane n) :
    supportInner W
      (supportProjection W (↑H.val : Set (Point n)) (extrinsicJointPosterior (r := r) W))
      (supportProjection W (↑H.val : Set (Point n)) (extrinsicJointPosterior (r := r) W)) ≤
      (extrinsicPosteriorSecondMoment (m := n) (r := r) W) ^ 2 +
        (1 / 2) * (extrinsicPosteriorSecondMoment (m := n) (r := r) W - (extrinsicPosteriorSecondMoment (m := n) (r := r) W) ^ 2) := by
  classical
  let T := extrinsicJointPosterior (m := n) (r := r) W
  let p := extrinsicPosteriorSecondMoment (m := n) (r := r) W
  let S (a : JointSupport (m := n) (r := r) W) := originSign a.val.1
  let P := supportProjection (r := r) W ((⊥ : Subspace n) : Set (Point n))
  have hOrigin : P T = fun a => p * S a := by
    change supportProjection W ({0} : Set (Point n)) T = _
    exact extrinsic_origin_projection W hr
  have hNorm : supportInner W (P T) (P T) = p ^ 2 := by
    rw [hOrigin, inner_eq_expectation]
    have hs a : (p * S a) * (p * S a) = p ^ 2 := by
      rw [← sq, mul_pow]
      simp only [S, originSign_sq, mul_one]
    simp_rw [hs]
    have hOne := jointExpectation_one (m := n) (r := r) W
    unfold jointExpectation at hOne ⊢
    simp only [mul_one] at hOne
    rw [← sum_mul, hOne, one_mul]
  have hIdem : P (P T) = P T := calc
    _ = supportProjection W (((⊥ : Subspace n) : Set (Point n)) ∩ ((⊥ : Subspace n) : Set (Point n))) T :=
      supportProjection_comp W ⊥ ⊥ T
    _ = _ := by rw [Set.inter_self]
  have hCross : supportInner W (P T) T = p ^ 2 := calc
    _ = supportInner W T (P T) := inner_symm W _ _
    _ = supportInner W T (P (P T)) := congrArg (supportInner W T) hIdem.symm
    _ = supportInner W (P T) (P T) := (supportInner_projection W _ _ _).symm
    _ = _ := hNorm
  have hRest : supportInner W (T - P T) (T - P T) = p - p ^ 2 := by
    rw [inner_sub_self, inner_symm W T (P T), hCross, hNorm, inner_posterior_self]
    ring
  have h := hyperplane_energy_le W (extrinsic_joint_posterior_invariant (m := n) (r := r) W) H
  change _ ≤ supportInner W (P T) (P T) + (1 / 2) * supportInner W (T - P T) (T - P T) at h
  simpa only [hNorm, hRest] using h

private theorem restrict_originSign {n r k : ℕ} (W : DMC Bool (Fin k)) (H : Hyperplane (n + 1))
    (a : JointSupport (m := n + 1) (r := r) W) :
    originSign (restrictJointSupport W (hyperplaneCoordinates H) a).val.1 = originSign a.val.1 := by
  unfold originSign
  have h0 : (hyperplaneCoordinates H (0 : Point n) : Point (n + 1)) = 0 :=
    congrArg Subtype.val (hyperplaneCoordinates H).map_zero
  change (if a.val.1.val (hyperplaneCoordinates H 0) = 1 then -1 else 1) = _
  rw [h0]

private theorem boost_posterior_pair {n r k : ℕ} (W : DMC Bool (Fin k)) (hr : r ≤ n)
    {H K : Hyperplane (n + 1)} (h : H ≠ K) :
    supportInner W (fun a => extrinsicJointPosterior W (restrictJointSupport W (hyperplaneCoordinates H) a))
      (fun a => extrinsicJointPosterior (r := r) W (restrictJointSupport W (hyperplaneCoordinates K) a)) ≤
      (extrinsicPosteriorSecondMoment (m := n) (r := r) W) ^ 2 +
        (1 / 2) * (extrinsicPosteriorSecondMoment (m := n) (r := r) W - (extrinsicPosteriorSecondMoment (m := n) (r := r) W) ^ 2) := by
  classical
  let T := extrinsicJointPosterior (m := n) (r := r) W
  let T' (H : Hyperplane (n + 1)) (a : JointSupport (m := n + 1) (r := r) W) :=
    T (restrictJointSupport W (hyperplaneCoordinates H) a)
  let P := supportProjection (r := r) W (↑(H.val ⊓ K.val : Subspace (n + 1)) : Set (Point (n + 1)))
  let p := extrinsicPosteriorSecondMoment (m := n) (r := r) W
  let B := p ^ 2 + (1 / 2) * (p - p ^ 2)
  have h₁ : supportInner W (P (T' H)) (P (T' H)) ≤ B :=
    (supportInner_projection_intersection W h T).trans_le (posterior_hyperplane_energy W hr (intersectionHyperplane h))
  have h₂ : supportInner W (P (T' K)) (P (T' K)) ≤ B := by
    have h' := (supportInner_projection_intersection W h.symm T).trans_le
      (posterior_hyperplane_energy W hr (intersectionHyperplane h.symm))
    simpa only [inf_comm K.val H.val, P, T'] using h'
  have hB := (inner_nonneg W (P (T' H))).trans h₁
  change supportInner W (T' H) (T' K) ≤ B
  calc
    _ = supportInner W (P (T' H)) (P (T' K)) := supportInner_eq_intersection W H.val K.val _ _
      (supportProjection_restriction_fixed W (hyperplaneCoordinates H) T)
      (supportProjection_restriction_fixed W (hyperplaneCoordinates K) T)
    _ ≤ Real.sqrt (supportInner W (P (T' H)) (P (T' H))) * Real.sqrt (supportInner W (P (T' K)) (P (T' K))) :=
      supportInner_le_sqrt_mul_sqrt W _ _
    _ ≤ Real.sqrt B * Real.sqrt B :=
      mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hB

/-- Lemma 5(1), the two-hyperplane variance recursion for the actual
extrinsic posterior of the original code and channel. -/
theorem two_hyperplane_variance_recursion {n r k : ℕ} (W : DMC Bool (Fin k)) (hn : 1 ≤ n) (hr : r ≤ n)
    (h : 0 < extrinsicPosteriorSecondMoment (m := n) (r := r) W) :
    0 < extrinsicPosteriorSecondMoment (m := n + 1) (r := r) W ∧
      (1 - extrinsicPosteriorSecondMoment (m := n + 1) (r := r) W) /
        extrinsicPosteriorSecondMoment (m := n + 1) (r := r) W ≤
      (3 / 4) * ((1 - extrinsicPosteriorSecondMoment (m := n) (r := r) W) /
        extrinsicPosteriorSecondMoment (m := n) (r := r) W) := by
  classical
  obtain ⟨Q⟩ := three_hyperplanes hn
  let H := Q 0
  let K := Q 1
  have hHK : H ≠ K := Q.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  let T := extrinsicJointPosterior (m := n) (r := r) W
  let T' := extrinsicJointPosterior (m := n + 1) (r := r) W
  let B (H : Hyperplane (n + 1)) (z : JointSupport (m := n + 1) (r := r) W) :=
    T (restrictJointSupport W (hyperplaneCoordinates H) z)
  let S (z : JointSupport (m := n + 1) (r := r) W) := originSign z.val.1
  let A (z : JointSupport (m := n + 1) (r := r) W) := (B H z + B K z) / 2
  let p := extrinsicPosteriorSecondMoment (m := n) (r := r) W
  let p' := extrinsicPosteriorSecondMoment (m := n + 1) (r := r) W
  change 0 < p at h
  have hNorm (H : Hyperplane (n + 1)) : supportInner W (B H) (B H) = p := by
    rw [inner_eq_expectation]
    exact (jointExpectation_restrict_support W (hyperplaneCoordinates H) (fun a => T a * T a)).trans
      ((inner_eq_expectation W T T).symm.trans (inner_posterior_self W))
  have hCorr (H : Hyperplane (n + 1)) : supportInner W S (B H) = p := by
    rw [inner_eq_expectation]
    have hS (z : JointSupport (m := n + 1) (r := r) W) :
        S z = originSign (restrictJointSupport W (hyperplaneCoordinates H) z).val.1 := (restrict_originSign W H z).symm
    simp_rw [hS]
    exact (jointExpectation_restrict_support W (hyperplaneCoordinates H) (fun a => originSign a.val.1 * T a)).trans
      ((inner_eq_expectation W (fun a => originSign a.val.1) T).symm.trans (originSign_inner_posterior W))
  have hA : supportInner W T' A = p := by
    let D (z : PuncturedOutput (n + 1) k) :=
      (extrinsicPosteriorBias (r := r) W (restrictPuncturedOutput H z) +
        extrinsicPosteriorBias (r := r) W (restrictPuncturedOutput K z)) / 2
    have ht : supportInner W T' A = supportInner W S A := extrinsic_inner_tower W D
    rw [ht, show A = (fun z => (B H z + B K z) / 2) from rfl, inner_average, hCorr, hCorr]
    ring
  have hEnergy : supportInner W A A ≤ p * (p + (3 / 4) * (1 - p)) := by
    rw [show A = (fun z => (B H z + B K z) / 2) from rfl, inner_average_self, hNorm, hNorm]
    have hPair : supportInner W (B H) (B K) ≤ p ^ 2 + (1 / 2) * (p - p ^ 2) := boost_posterior_pair W hr hHK
    nlinarith only [hPair]
  have hCS := supportInner_le_sqrt_mul_sqrt W T' A
  have hNorm' : supportInner W T' T' = p' := inner_posterior_self W
  rw [hA, hNorm'] at hCS
  have hCSsq := pow_le_pow_left₀ h.le hCS 2
  rw [mul_pow, Real.sq_sqrt (by rw [← hNorm']; exact inner_nonneg W T'), Real.sq_sqrt (inner_nonneg W A)] at hCSsq
  have hPos : 0 < p' := by
    by_contra! hp
    exact (not_lt_of_ge (hCSsq.trans (mul_nonpos_of_nonpos_of_nonneg hp (inner_nonneg W A)))) (sq_pos_of_pos h)
  have hFin : p ≤ p' * (p + (3 / 4) * (1 - p)) := by
    have h2 := hCSsq.trans (mul_le_mul_of_nonneg_left hEnergy hPos.le)
    rw [pow_two] at h2
    exact le_of_mul_le_mul_left (by convert h2 using 1; ring) h
  refine ⟨hPos, ?_⟩
  change (1 - p') / p' ≤ (3 / 4) * ((1 - p) / p)
  rw [← mul_div_assoc, div_le_div_iff₀ hPos h]
  nlinarith only [hFin]

run_cmd do
  for result in #[``jointExpectation_one, ``extrinsic_inner_tower, ``two_hyperplane_variance_recursion] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
