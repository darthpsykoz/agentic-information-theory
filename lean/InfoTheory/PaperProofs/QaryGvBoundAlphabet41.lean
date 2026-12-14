import InfoTheory.Bridge.MethodOfTypes
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.Simplex
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.Pole
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.Laplace

/-! Finite entropy and prefix-agreement identities for Taylor-jet alphabet restriction. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- The auxiliary pair law on the two retained letters, before drawing their jets. -/
noncomputable def letterPairWeight (q : ℕ) (δ : ℝ) (a b : Fin q) : ℝ :=
  if a = b then (1 - δ) / q else δ / ((q : ℝ) * ((q : ℝ) - 1))

/-- Total probability that the two conditionally independent draws belong to one cell. -/
noncomputable def pairAgreement {q : ℕ} (δ : ℝ) (p : Fin q → ℝ) : ℝ :=
  ∑ a, ∑ b, letterPairWeight q δ a b * (p a * p b)

private theorem pairAgreement_eq {q : ℕ} (hq : 2 ≤ q) (δ : ℝ) (p : Fin q → ℝ) :
    pairAgreement δ p =
      (δ * q / ((q : ℝ) - 1)) * ((∑ a, p a) / q)^2 +
        ((1 - δ * q / ((q : ℝ) - 1)) / q) * ∑ a, p a ^ 2 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hweight (a b : Fin q) :
      letterPairWeight q δ a b =
        δ / ((q : ℝ) * ((q : ℝ) - 1)) +
          if a = b then (1 - δ) / q - δ / ((q : ℝ) * ((q : ℝ) - 1)) else 0 := by
    unfold letterPairWeight
    split_ifs <;> ring
  unfold pairAgreement
  simp_rw [hweight, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdiag (a : Fin q) :
      (∑ b, (if a = b then (1 - δ) / (q : ℝ) - δ / ((q : ℝ) * ((q : ℝ) - 1))
        else 0) * (p a * p b)) =
          ((1 - δ) / (q : ℝ) - δ / ((q : ℝ) * ((q : ℝ) - 1))) * p a ^ 2 := by
    simp_rw [ite_mul, zero_mul]
    simp [pow_two]
  simp_rw [hdiag, ← Finset.mul_sum, ← Finset.sum_mul]
  field_simp [show (q : ℝ) ≠ 0 by positivity, (sub_pos.mpr hq').ne']
  ring

/-- The leaf mass of a letter on a given prefix. -/
noncomputable def prefixMass {K : Type*} [Fintype K] [DecidableEq K] {q r : ℕ}
    (p : Fin q → ProbDist (Fin r → K)) (j : Fin (r - 1)) (a : Fin q)
    (u : Fin (j.val + 1) → K) : ℝ :=
  ∑ x, if (fun i : Fin (j.val + 1) => x ⟨i.val, by omega⟩) = u then (p a).pmf x else 0

/-- Natural-log Shannon entropy, using the zero-mass convention of the paper. -/
noncomputable def jetEntropy {K : Type*} [Fintype K] (p : ProbDist K) : ℝ :=
  ∑ x, (p.pmf x) * Real.log (1 / p.pmf x)

/-- Proposition 2. The lower-level match probabilities expand by the letter-pair law.
At the last level, disjoint leaf supports remove all off-diagonal letter pairs. -/
theorem treeLevelThreshold {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q r ℓ : ℕ}
    (hq : 3 ≤ q) (_hr : 2 ≤ r) (hℓ : 2 ≤ ℓ) (hQ : Fintype.card K = ℓ ^ 2)
    (δ : ℝ) (_hδ : 0 < δ) (_hδ' : δ < 1 - 1 / (q : ℝ))
    (p : Fin q → ProbDist (Fin r → K))
    (disjoint : ∀ a b, a ≠ b → ∀ x, (p a).pmf x * (p b).pmf x = 0) :
    let Q : ℝ := Fintype.card K
    let L := Real.log Q
    let γ : ℝ := 1 / ((ℓ : ℝ) - 1)
    let H_GV := δ * Real.log (((q : ℝ) - 1) / δ) + (1 - δ) * Real.log (1 / (1 - δ))
    let H := (∑ a, jetEntropy (p a)) / q
    let a₀ := r + γ - (H_GV + H) / L
    let α := δ * q / ((q : ℝ) - 1)
    let C := L * (Q / (Q - 1)) * (1 - δ)
    let E := (∑ j : Fin (r - 1), ∑ u, pairAgreement δ (fun a => prefixMass p j a u)) +
      (Q / (Q - 1)) * ∑ x, pairAgreement δ (fun a => (p a).pmf x)
    L * (E - a₀) = H_GV - (r + γ) * L + H +
      L * (∑ j : Fin (r - 1), ∑ u,
        (α * ((∑ a, prefixMass p j a u) / q)^2 +
          ((1 - α) / q) * ∑ a, (prefixMass p j a u)^2)) +
      (C / q) * ∑ a, ∑ x, ((p a).pmf x)^2 := by
  dsimp only
  have hleaf (x : Fin r → K) :
      pairAgreement δ (fun a => (p a).pmf x) =
        ((1 - δ) / q) * ∑ a, ((p a).pmf x)^2 := by
    unfold pairAgreement
    have h (a b : Fin q) :
        letterPairWeight q δ a b * ((p a).pmf x * (p b).pmf x) =
          if a = b then ((1 - δ) / q) * ((p a).pmf x)^2 else 0 := by
      by_cases hab : a = b
      · subst b
        simp [letterPairWeight, pow_two]
      · simp [hab, disjoint a b hab]
    simp only [h, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
  simp_rw [hleaf, pairAgreement_eq (by omega : 2 ≤ q), ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x a => ((p a).pmf x)^2)]
  have hQ₁ : 1 < Fintype.card K := by rw [hQ]; nlinarith
  have hL := (Real.log_pos (by exact_mod_cast hQ₁ : 1 < (Fintype.card K : ℝ))).ne'
  field_simp
  ring

private theorem entropyLogSum {ι : Type*} (s : Finset ι) (t m : ι → ℝ)
    (ht : ∀ i ∈ s, 0 ≤ t i) (hm : ∀ i ∈ s, 0 ≤ m i)
    (hzero : ∀ i ∈ s, m i = 0 → t i = 0) :
    ∑ i ∈ s, t i * Real.log (m i / t i) ≤
      (∑ i ∈ s, t i) * Real.log ((∑ i ∈ s, m i) / (∑ i ∈ s, t i)) := by
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h := InfoTheory.Bridge.log_sum_inequality s t m ht hm hzero
  have hterm (i : ι) (hi : i ∈ s) :
      (if t i ≤ 0 then 0 else t i * log2 (t i / m i)) =
        -(t i * Real.log (m i / t i)) / Real.log 2 := by
    by_cases hz : t i = 0
    · simp [hz]
    · have hp : 0 < t i := lt_of_le_of_ne (ht i hi) (Ne.symm hz)
      rw [if_neg hp.not_ge, log2,
        show t i / m i = (m i / t i)⁻¹ by rw [inv_div],
        Real.log_inv, ← mul_div_assoc, mul_neg]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_neg_distrib,
    log2, ← mul_div_assoc, div_le_div_iff_of_pos_right hlog] at h
  have he :
      Real.log ((∑ i ∈ s, t i) / (∑ i ∈ s, m i)) =
        -Real.log ((∑ i ∈ s, m i) / (∑ i ∈ s, t i)) := by
    rw [← Real.log_inv, inv_div]
  rw [he, mul_neg] at h
  exact neg_le_neg_iff.mp h

/-- The two inequalities in Proposition 3, including zero-probability tiers. -/
theorem tierEntropyBound {ι X : Type*} [Fintype ι] (tier : ι → Finset X)
    (p : ι → X → ℝ) (hp : ∀ a, ∀ x ∈ tier a, 0 ≤ p a x)
    (M : ℕ) (hM : (∑ a, (tier a).card) ≤ M) :
    let t := fun a => ∑ x ∈ tier a, p a x
    let T := ∑ a, t a
    let bound := ∑ a, t a * Real.log ((tier a).card / t a)
    (∑ a, ∑ x ∈ tier a, p a x * Real.log (1 / p a x)) ≤ bound ∧
      bound ≤ T * Real.log (M / T) := by
  dsimp only
  let t (a : ι) := ∑ x ∈ tier a, p a x
  have ht (a : ι) : 0 ≤ t a := Finset.sum_nonneg (hp a)
  constructor
  · apply Finset.sum_le_sum
    intro a _
    simpa using entropyLogSum (tier a) (p a) (fun _ => 1) (hp a)
      (fun _ _ => zero_le_one) (fun _ _ h => (one_ne_zero h).elim)
  · have hz (a : ι) (h : ((tier a).card : ℝ) = 0) : t a = 0 := by
      have hn : (tier a).card = 0 := by exact_mod_cast h
      simp [t, Finset.card_eq_zero.mp hn]
    refine (entropyLogSum Finset.univ t (fun a => (tier a).card)
      (fun a _ => ht a) (fun _ _ => by positivity) (fun a _ => hz a)).trans ?_
    let T := ∑ a, t a
    change T * Real.log ((∑ a, ((tier a).card : ℝ)) / T) ≤ T * Real.log (M / T)
    by_cases hT : T = 0
    · simp [hT]
    · have hTp : 0 < T := lt_of_le_of_ne (Finset.sum_nonneg (fun a _ => ht a)) (Ne.symm hT)
      have hMass : 0 < ∑ a, ((tier a).card : ℝ) := by
        by_contra! h
        have hsum := le_antisymm h (Finset.sum_nonneg (fun a _ => Nat.cast_nonneg (tier a).card))
        have hall := (Finset.sum_eq_zero_iff_of_nonneg
          (fun a (_ : a ∈ Finset.univ) => Nat.cast_nonneg (α := ℝ) (tier a).card)).mp hsum
        exact hT (Finset.sum_eq_zero fun a ha => hz a (hall a ha))
      apply mul_le_mul_of_nonneg_left _ hTp.le
      apply Real.log_le_log (div_pos hMass hTp)
      exact div_le_div_of_nonneg_right (by exact_mod_cast hM) hTp.le

/-- With three singleton buckets at a tier of size 2352, all three densities are
one and all bucket laws are uniform. The final entropy inequality is strict. -/
theorem unallocatedTierLeaves_counterexample :
    (∑ _a : Fin 3, (1 : ℝ) * Real.log (1 / 1)) <
      (∑ _a : Fin 3, (1 : ℝ)) * Real.log (2352 / (∑ _a : Fin 3, (1 : ℝ))) := by
  norm_num [Fin.sum_univ_three]
  positivity

run_cmd do
  for result in #[``treeLevelThreshold, ``tierEntropyBound, ``unallocatedTierLeaves_counterexample, ``simplexScore_eq, ``twoValueSimplexLemma,
      ``poleObjective_infimum, ``poleProfile_cancellation, ``orderTwoLaplace_formula, ``laplacePhase_at_zero, ``laplaceCriterion_of_drift] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
