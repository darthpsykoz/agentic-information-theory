import InfoTheory.PaperProofs.NoisyCircuitLinearResponse

/-!
# Reliable computation forces unbounded uniform-input slopes

This proves the necessity direction for ordinary circuits in the December 12 attempt,
in the frozen model. The proof quantitatively bounds the uniform mean absolute spin
sum by its second and fourth moments.
-/

open scoped BigOperators
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold
open InfoTheory.PaperProofs.NoisyCircuitLinearResponse (spinSum reliable_majority_correlation)

namespace InfoTheory.Solutions.VonNeumannNoisyCircuitThresholdSupport

private lemma sum_spinSum_succ {n : ℕ} (f : ℝ → ℝ) :
    ∑ x : Fin (n + 1) → Bool, f (spinSum x) =
      ∑ x : Fin n → Bool, (f (spinSum x + 1) + f (spinSum x - 1)) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  rw [← e.sum_comp (fun x => f (spinSum x)), Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.univ_bool]
  simp [e, Fin.consEquiv_apply, spinSum, Fin.sum_univ_succ, add_comm, sub_eq_add_neg]

private lemma spinSum_moments (n : ℕ) :
    (∑ x : Fin n → Bool, spinSum x ^ 2) = (2 : ℝ)^n * n ∧
      (∑ x : Fin n → Bool, spinSum x ^ 4) = (2 : ℝ)^n * (3 * (n : ℝ)^2 - 2 * n) := by
  induction n with
  | zero => simp [spinSum]
  | succ n ih =>
    have hcard : (∑ _ : Fin n → Bool, (1 : ℝ)) = (2 : ℝ)^n := by
      simp
    have h2 : (∑ x : Fin n → Bool, ((spinSum x + 1)^2 + (spinSum x - 1)^2)) =
        2 * (∑ x : Fin n → Bool, spinSum x ^ 2) + 2 * (2 : ℝ)^n := by
      rw [Finset.mul_sum, ← hcard, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    have h4 : (∑ x : Fin n → Bool, ((spinSum x + 1)^4 + (spinSum x - 1)^4)) =
        2 * (∑ x : Fin n → Bool, spinSum x ^ 4) +
        12 * (∑ x : Fin n → Bool, spinSum x ^ 2) + 2 * (2 : ℝ)^n := by
      rw [Finset.mul_sum, Finset.mul_sum, ← hcard, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    constructor
    · rw [sum_spinSum_succ (fun s => s ^ 2), h2, ih.1, pow_succ, Nat.cast_succ]
      ring
    · rw [sum_spinSum_succ (fun s => s ^ 4), h4, ih.1, ih.2, pow_succ, Nat.cast_succ]
      ring

/-- On a square number of independent fair bits the mean absolute spin sum grows at
least linearly in the side length. -/
theorem spinSum_abs_lower (k : ℕ) (hk : 0 < k) :
    (k : ℝ) / 2 ≤ (∑ x : Fin (k ^ 2) → Bool, |spinSum x|) / (2 : ℝ)^(k ^ 2) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let m : ℝ := 2 * k
  have hm : 0 < m := by dsimp [m]; positivity
  have hpoint (s : ℝ) : 3 * m^2 * s^2 - s^4 ≤ 2 * m^3 * |s| := by
    have h := mul_nonneg (mul_nonneg (sq_nonneg (|s| - m)) (abs_nonneg s))
      (add_nonneg (abs_nonneg s) (by positivity : 0 ≤ 2 * m))
    have hfactor : (|s| - m)^2 * |s| * (|s| + 2 * m) =
        2 * m^3 * |s| - (3 * m^2 * |s|^2 - |s|^4) := by ring
    have habs : |s|^4 = s^4 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
    rw [hfactor, sq_abs, habs] at h
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (x : Fin (k ^ 2) → Bool) _ =>
    hpoint (spinSum x))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    (spinSum_moments (k^2)).1, (spinSum_moments (k^2)).2, Nat.cast_pow] at hsum
  have hpow : 0 < (2 : ℝ)^(k^2) := by positivity
  apply (le_div_iff₀ hpow).2
  apply le_of_mul_le_mul_left (a := 2 * m^3) _ (by positivity)
  calc
    2 * m^3 * ((k : ℝ) / 2 * (2 : ℝ)^(k^2))
        ≤ 3 * m^2 * ((2 : ℝ)^(k^2) * (k : ℝ)^2) -
            (2 : ℝ)^(k^2) * (3 * ((k : ℝ)^2)^2 - 2 * (k : ℝ)^2) := by
      dsimp [m]
      have hnonneg := mul_nonneg hpow.le (add_nonneg
        (pow_nonneg hkR.le 4) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg (k : ℝ))))
      nlinarith only [hnonneg]
    _ ≤ 2 * m^3 * ∑ x : Fin (k^2) → Bool, |spinSum x| := hsum

/-- Uniform mean of output contrast times input spin sum. -/
noncomputable def uniformInputSlope {n K G : ℕ} (C : BoolCircuit n K G) (δ : ℝ) : ℝ :=
  (∑ x : Fin n → Bool, (2 * circuitOutputProb C δ x - 1) * spinSum x) / (2 : ℝ)^n

/-- Output contrast on independent inputs with common spin mean `t`, extended as a
polynomial in `t` beyond the probability range. -/
noncomputable def biasedContrast {n K G : ℕ} (C : BoolCircuit n K G) (δ t : ℝ) : ℝ :=
  (∑ x : Fin n → Bool, (2 * circuitOutputProb C δ x - 1) *
    ∏ i, (1 + t * (if x i then (1 : ℝ) else -1))) / (2 : ℝ)^n

private lemma hasDerivAt_biasProduct {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    HasDerivAt (fun t : ℝ => ∏ i ∈ s, (1 + t * a i)) (∑ i ∈ s, a i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | insert i s hi ih =>
    have ha : HasDerivAt (fun t : ℝ => 1 + t * a i) (a i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a i)).const_add 1
    simpa [Finset.prod_insert hi, Finset.sum_insert hi, add_comm] using ha.fun_mul ih

/-- The uniform-input correlation is the derivative of the output contrast at zero. -/
theorem hasDerivAt_biasedContrast {n K G : ℕ} (C : BoolCircuit n K G) (δ : ℝ) :
    HasDerivAt (biasedContrast C δ) (uniformInputSlope C δ) 0 := by
  unfold biasedContrast uniformInputSlope
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro x _
  exact (hasDerivAt_biasProduct Finset.univ (fun i => if x i then 1 else -1)).const_mul _

/-- A fixed reliable noise rate admits finite circuits of arbitrarily large slope. -/
theorem exists_slope_gt_of_reliable {δ : ℝ} (h : IsReliablyComputable 3 δ) (B : ℝ) :
    ∃ (n G : ℕ) (C : BoolCircuit n 3 G), 1 ≤ n ∧ B < uniformInputSlope C δ := by
  obtain ⟨ε, hε, hreliable⟩ := reliable_majority_correlation h
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (B / ε))
  have hk0 : 0 < k := by exact_mod_cast ((le_max_left 0 (B / ε)).trans_lt hk)
  have hn : 1 ≤ k^2 := one_le_pow₀ hk0
  obtain ⟨G, C, hC⟩ := hreliable (k^2) hn
  refine ⟨k^2, G, C, hn, ?_⟩
  have hpow : 0 < (2 : ℝ)^(k^2) := by positivity
  have hB := (div_lt_iff₀ hε).mp ((le_max_right 0 (B / ε)).trans_lt hk)
  calc
    B < 2 * ε * ((k : ℝ) / 2) := by linarith
    _ ≤ 2 * ε * ((∑ x : Fin (k^2) → Bool, |spinSum x|) / (2 : ℝ)^(k^2)) :=
      mul_le_mul_of_nonneg_left (spinSum_abs_lower k hk0) (by positivity)
    _ ≤ uniformInputSlope C δ := by
      rw [← mul_div_assoc]
      exact (div_le_div_iff_of_pos_right hpow).2 hC

run_cmd do
  for result in #[``spinSum_abs_lower, ``uniformInputSlope, ``biasedContrast,
      ``hasDerivAt_biasedContrast, ``exists_slope_gt_of_reliable] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.VonNeumannNoisyCircuitThresholdSupport
