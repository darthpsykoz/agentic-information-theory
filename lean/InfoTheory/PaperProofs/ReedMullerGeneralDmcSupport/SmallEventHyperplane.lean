import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.LatticeMomentTransfer

/-! The hypercontractive small-event hyperplane bound for the actual joint law. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory Finset
open scoped BigOperators

noncomputable local instance (m r k : ℕ) (W : DMC Bool (Fin k)) :
    Fintype (JointSupport (m := m) (r := r) W) := Fintype.ofFinite _

private theorem weighted_cauchy_sq {I : Type*} [Fintype I] (w g : I → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ a, w a * g a) ^ 2 ≤ (∑ a, w a) * (∑ a, w a * g a ^ 2) := by
  classical
  simpa only [← mul_assoc, ← sq (Real.sqrt _), Real.sq_sqrt (hw _), mul_pow] using
    sum_mul_sq_le_sq_mul_sq univ (fun a => Real.sqrt (w a)) (fun a => Real.sqrt (w a) * g a)

private theorem supportInner_eq_jointExpectation {m r k : ℕ} (W : DMC Bool (Fin k))
    (f g : JointSupport (m := m) (r := r) W → ℝ) :
    supportInner W f g = jointExpectation W (fun a => f a * g a) := supportInner_eq_sum W f g

private theorem low_indicator_energy {m r k d : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (hf : ∀ a, f a = 0 ∨ f a = 1)
    (h : 4 * d ≤ r) :
    supportInner W (lowLatticeObservable W f d) (lowLatticeObservable W f d) ≤
      productHypercontractiveConstant (minimumPositiveAtom (uniformJointSiteLaw W)) ^ (2 ^ d) *
        jointExpectation W f ^ (3 / 2 : ℝ) := by
  classical
  let G := lowLatticeObservable W f d
  let p := jointExpectation W f
  let E₂ := jointExpectation W (fun a => G a ^ 2)
  let E₄ := jointExpectation W (fun a => G a ^ 4)
  let C := productHypercontractiveConstant (minimumPositiveAtom (uniformJointSiteLaw W)) ^ (2 ^ d)
  let w (a : JointSupport (m := m) (r := r) W) := jointAtom W a.val * f a
  let B := ∑ a, w a * G a ^ 2
  have hf0 (a : JointSupport (m := m) (r := r) W) : 0 ≤ f a := by
    rcases hf a with h0 | h1
    · simp [h0]
    · simp [h1]
  have hw0 (a : JointSupport (m := m) (r := r) W) : 0 ≤ w a :=
    mul_nonneg (jointAtom_nonneg W a.val) (hf0 a)
  have hp : 0 ≤ p := sum_nonneg fun a _ => hw0 a
  have hC : 0 ≤ C := by
    unfold C productHypercontractiveConstant
    exact pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _
  have hE₂ : 0 ≤ E₂ := sum_nonneg fun a _ => mul_nonneg (jointAtom_nonneg W a.val) (sq_nonneg _)
  have hGG : supportInner W G G = E₂ := by rw [supportInner_eq_jointExpectation]; simp [E₂, pow_two]
  have hfG : supportInner W f G = E₂ := (supportInner_lowLatticeObservable W f d).trans hGG
  have hE₂' : (∑ a, w a * G a) = E₂ := by
    rw [← hfG, supportInner_eq_jointExpectation, jointExpectation]
    exact sum_congr rfl fun a _ => mul_assoc _ _ _
  have hc₂ : E₂ ^ 2 ≤ p * B := by
    have hc := weighted_cauchy_sq w G hw0
    rw [hE₂'] at hc
    exact hc
  have hc₄ : B ^ 2 ≤ p * E₄ := by
    refine (weighted_cauchy_sq w (fun a => G a ^ 2) hw0).trans (mul_le_mul_of_nonneg_left ?_ hp)
    apply sum_le_sum
    intro a _
    rcases hf a with h0 | h1
    · simp [w, h0, mul_nonneg (jointAtom_nonneg W a.val) (by positivity : 0 ≤ G a ^ 4)]
    · simp [w, h1, ← pow_mul]
  have hB : B ≤ Real.sqrt p * Real.sqrt E₄ := by
    rw [← Real.sqrt_mul hp]
    exact Real.le_sqrt_of_sq_le hc₄
  have hHyper : Real.sqrt E₄ ≤ C * E₂ := by
    dsimp only [E₂, E₄, C, G]
    rw [← lowLatticeSum_eq_observable W f d]
    exact lowLatticeSum_hypercontractive W f h
  have hpow : p * Real.sqrt p = p ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ = p ^ (1 : ℝ) * p ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add_of_nonneg hp (by norm_num : 0 ≤ (1 : ℝ)) (by norm_num)]; norm_num
  have hmul : E₂ ^ 2 ≤ (C * p ^ (3 / 2 : ℝ)) * E₂ := calc
    _ ≤ p * B := hc₂
    _ ≤ p * (Real.sqrt p * Real.sqrt E₄) := mul_le_mul_of_nonneg_left hB hp
    _ = p ^ (3 / 2 : ℝ) * Real.sqrt E₄ := by rw [← mul_assoc, hpow]
    _ ≤ p ^ (3 / 2 : ℝ) * (C * E₂) := mul_le_mul_of_nonneg_left hHyper (Real.rpow_nonneg hp _)
    _ = _ := by ring
  change supportInner W G G ≤ C * p ^ (3 / 2 : ℝ)
  rw [hGG]
  by_cases hz : E₂ = 0
  · rw [hz]
    exact mul_nonneg hC (Real.rpow_nonneg hp _)
  · rw [pow_two] at hmul
    exact le_of_mul_le_mul_right hmul (lt_of_le_of_ne hE₂ (Ne.symm hz))

set_option maxHeartbeats 1500000 in
/-- Theorem 2 for the actual joint Reed–Muller distribution and every
finite binary-input DMC. The constant uses the minimum positive one-site mass. -/
theorem hypercontractive_small_event_hyperplane_bound {m r k d : ℕ} (W : DMC Bool (Fin k))
    (hr : r ≤ m) (hd : 4 * d ≤ r) {f : JointSupport (m := m) (r := r) W → ℝ}
    (h : LinearInvariant W f) (hf : ∀ a, f a = 0 ∨ f a = 1) (H : Hyperplane m) :
    supportInner W (supportProjection W (↑H.val : Set _) f) (supportProjection W (↑H.val : Set _) f) ≤
      productHypercontractiveConstant (minimumPositiveAtom (uniformJointSiteLaw W)) ^ (2 ^ d) *
        (jointExpectation W f) ^ (3 / 2 : ℝ) + ((2 : ℝ) ^ d)⁻¹ * jointExpectation W f := by
  classical
  have hfNorm : supportInner W f f = jointExpectation W f := by
    rw [supportInner_eq_jointExpectation W f f]
    apply congrArg (jointExpectation W)
    funext a
    rcases hf a with h0 | h1
    · simp [h0]
    · simp [h1]
  have hm : d ≤ m := by omega
  have hSplit := hyperplane_energy_le_lowLatticeObservable W (f := f) h H d hm
  rw [hfNorm] at hSplit
  exact hSplit.trans (add_le_add (low_indicator_energy W f hf hd) le_rfl)

run_cmd do
  for result in #[``hypercontractive_small_event_hyperplane_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
