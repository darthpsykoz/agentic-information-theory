import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TrimmingSimulator
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.InformationShape

/-! Finite information-spectrum bounds for the modified experiment. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

/-- Finite Verdú–Han bound for every nonnegative observation law, randomized
decoder and auxiliary reference law. -/
theorem finiteInformationSpectrum_le {U O : Type*} [Fintype O] (C : Finset U)
    (P D : U → O → ℝ) (Q : O → ℝ) (u : ℝ)
    (hP : ∀ S o, 0 ≤ P S o) (hD : ∀ S o, 0 ≤ D S o)
    (hDsum : ∀ o, ∑ S ∈ C, D S o ≤ 1)
    (hQ : ∀ o, 0 ≤ Q o) (hQsum : ∑ o, Q o = 1) :
    (∑ S ∈ C, ∑ o, P S o*D S o)/(C.card : ℝ) ≤
      Real.exp u/C.card +
        (∑ S ∈ C, ∑ o, if Real.exp u*Q o < P S o then P S o else 0)/C.card := by
  let a := Real.exp u
  have ha : 0 ≤ a := Real.exp_nonneg u
  have h (S : U) (hS : S ∈ C) (o : O) :
      P S o*D S o ≤ a*Q o*D S o + (if a*Q o < P S o then P S o else 0) := by
    by_cases he : a*Q o < P S o
    · rw [if_pos he]
      have hd := (Finset.single_le_sum (f := fun S => D S o) (fun S _ => hD S o) hS).trans (hDsum o)
      have hmul := mul_le_of_le_one_right (hP S o) hd
      exact hmul.trans (by linarith [mul_nonneg (mul_nonneg ha (hQ o)) (hD S o)])
    · rw [if_neg he, add_zero]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt he) (hD S o)
  have hfirst : (∑ S ∈ C, ∑ o, a*Q o*D S o) ≤ a := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, mul_assoc]
    calc
      _ ≤ ∑ o, a*(Q o*1) := Finset.sum_le_sum fun o _ =>
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hDsum o) (hQ o)) ha
      _ = a := by simp only [mul_one, ← Finset.mul_sum, hQsum]
  calc
    _ ≤ ((∑ S ∈ C, ∑ o, a*Q o*D S o) +
        ∑ S ∈ C, ∑ o, if a*Q o < P S o then P S o else 0)/C.card := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun S hS => Finset.sum_le_sum (fun o _ => h S hS o))
    _ ≤ _ := by
      rw [add_div]
      exact add_le_add (div_le_div_of_nonneg_right hfirst (by positivity)) le_rfl

/-- Verdú–Han for the actual modified Bernoulli test and hub observation. -/
theorem modifiedDecoderSuccess_le_informationSpectrum {n k : ℕ} {Test : Type*}
    [Fintype Test] [DecidableEq Test] (pool : Test → Finset (Fin n)) (H : Finset (Fin n))
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) (u : ℝ)
    (D : Finset (Fin n) → (Finset (Fin n) × (Test → Bool)) → ℝ)
    (Q : Measure (Finset (Fin n) × (Test → Bool))) [IsProbabilityMeasure Q]
    (hD : ∀ S o, 0 ≤ D S o) (hDsum : ∀ o, ∑ S ∈ supports k, D S o ≤ 1) :
    modifiedDecoderSuccess p H pool k D ≤ Real.exp u/(n.choose k : ℝ) +
      (∑ S ∈ supports k, ∑ o, if Real.exp u*Q.real {o} < modifiedObservationMass p H pool S o
        then modifiedObservationMass p H pool S o else 0)/(n.choose k : ℝ) := by
  have hp' : p ≤ 1 := hp.2.le.trans (by norm_num)
  have hP (S) (o) : 0 ≤ modifiedObservationMass p H pool S o := by
    rw [← modifiedObservationMass_eq_real_probability p hp.1.le hp' H S pool]
    exact measureReal_nonneg
  have hQ : ∑ o, Q.real {o} = 1 := by
    simpa using (integral_fintype (μ := Q) (f := fun _ => (1 : ℝ)) Integrable.of_finite).symm
  have hh := finiteInformationSpectrum_le (supports k) (modifiedObservationMass p H pool) D
    (fun o => Q.real {o}) u hP hD hDsum (fun _ => measureReal_nonneg) hQ
  simpa [modifiedDecoderSuccess, supports, Finset.card_powersetCard] using hh

/-- The negative logarithm of the paper's reference Bernoulli probability for
a single revealed bit. -/
noncomputable def revealedBitInformation (q : ℝ) (b : Bool) : ℝ :=
  if b then -Real.log q else -Real.log (1-q)

/-- The revealed-coordinate term in the paper’s information density. -/
noncomputable def revealedInformation {n k : ℕ} (H S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ H, revealedBitInformation ((k : ℝ)/n) (decide (i ∈ S))

/-- Exact entropy cost of the revealed coordinates, under the actual uniform
(k)-subset and without any independence assumption on the coordinates. -/
theorem revealedInformation_integral {n k : ℕ} (hk : k ≤ n) (H : Finset (Fin n)) :
    (∫ S, revealedInformation (k := k) H S ∂completionSample Finset.univ k) =
      H.card*binaryEntropy ((k : ℝ)/n) := by
  let U : Finset (Fin n) := Finset.univ
  let P := completionSample U k
  letI : IsProbabilityMeasure P := completionSample_probability U (m := k) (by simpa [U] using hk)
  let q := (k : ℝ)/n
  have h (i : Fin n) :
      (∫ S, revealedBitInformation q (decide (i ∈ S)) ∂P) = binaryEntropy q := by
    let E : Set (Finset (Fin n)) := {S | i ∈ S}
    have hE : P.real E = q := by
      simpa [P,U,q,E] using completionSample_single U i (m := k) (by simpa [U] using hk) (by simp [U])
    have hEc : P.real Eᶜ = 1-q := (probReal_compl_eq_one_sub (Set.to_countable _).measurableSet).trans
      (by rw [hE])
    let f (S : Finset (Fin n)) := revealedBitInformation q (decide (i ∈ S))
    have h₁ : (∫ S in E, f S ∂P) = P.real E*(-Real.log q) := by
      rw [setIntegral_congr_fun (Set.to_countable _).measurableSet (g := fun _ => -Real.log q)]
      · rw [setIntegral_const, smul_eq_mul]
      · intro S hS
        have hi : i ∈ S := hS
        simp [f, revealedBitInformation, hi]
    have h₂ : (∫ S in Eᶜ, f S ∂P) = P.real Eᶜ*(-Real.log (1-q)) := by
      rw [setIntegral_congr_fun (Set.to_countable _).measurableSet (g := fun _ => -Real.log (1-q))]
      · rw [setIntegral_const, smul_eq_mul]
      · intro S hS
        have hi : i ∉ S := hS
        simp [f, revealedBitInformation, hi]
    change (∫ S, f S ∂P) = _
    rw [← integral_add_compl (Set.to_countable E).measurableSet Integrable.of_finite, h₁, h₂, hE, hEc]
    unfold binaryEntropy
    ring
  change (∫ S, ∑ i ∈ H, revealedBitInformation q (decide (i ∈ S)) ∂P) = _
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp only [h, Finset.sum_const, nsmul_eq_mul]
  rfl

open Lean in
run_cmd do
  for decl in #[``finiteInformationSpectrum_le, ``modifiedDecoderSuccess_le_informationSpectrum,
      ``revealedBitInformation, ``revealedInformation, ``revealedInformation_integral] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
