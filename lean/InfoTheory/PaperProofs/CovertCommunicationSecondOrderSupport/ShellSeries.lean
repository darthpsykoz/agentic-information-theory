import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellOverlap
import Mathlib.Analysis.Real.Sqrt

/-! The binary shell versus sparse product comparison, in scalar form.
The cancellation through order one occurs before the estimates are applied. -/

open Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {n w j : ℕ}

/-- The probability that a prescribed set of j coordinates lies inside a
uniform w-subset of n positions, for j ≤ n. -/
def shellInclusion (n w j : ℕ) : ℝ :=
  (w.descFactorial j : ℝ) / n.descFactorial j

private theorem inclusion_choose (w : ℕ) (hj : j ≤ n) :
    (n.choose j : ℝ) * shellInclusion n w j = w.choose j := by
  have hc : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [shellInclusion, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_mul]
  field_simp

private theorem padded_binomial (x : ℝ) (hw : w ≤ n) :
    (1 + x) ^ w = ∑ j ∈ range (n + 1), x ^ j * (w.choose j : ℝ) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one]
  apply sum_subset (range_mono (Nat.succ_le_succ hw))
  intro i _ hi
  simp [Nat.choose_eq_zero_of_lt (show w < i by simp only [mem_range] at hi; omega)]

/-- Exact squared-coefficient expansion after subtracting the cross term. -/
theorem shellSeries_eq (S : Finset (Fin n)) (hw : S.card = w) (χ : ℝ) :
    shellMean w (fun T => (1 + χ) ^ (S ∩ T).card) -
        2 * (1 + χ * ((w : ℝ) / n)) ^ w + (1 + χ * ((w : ℝ) / n) ^ 2) ^ n =
      ∑ j ∈ range (n + 1), (n.choose j : ℝ) * χ ^ j *
        (((w : ℝ) / n) ^ j - shellInclusion n w j) ^ 2 := by
  have hwn : w ≤ n := by simpa [hw] using card_le_univ S
  have hmgf : shellMean w (fun T => (1 + χ) ^ (S ∩ T).card) =
      ∑ j ∈ range (n + 1), χ ^ j * ((w.choose j : ℝ) * shellInclusion n w j) := by
    rw [shellOverlap_mgf_eq S hw, add_sub_cancel_left]
    simp only [shellInclusion, mul_div_assoc]
    apply sum_subset (range_mono (Nat.succ_le_succ hwn))
    intro i _ hi
    simp [Nat.choose_eq_zero_of_lt (show w < i by simp only [mem_range] at hi; omega)]
  rw [hmgf, padded_binomial _ hwn, padded_binomial _ (le_refl n),
    mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [← inclusion_choose w (Nat.le_of_lt_succ (mem_range.mp hj)), mul_pow, mul_pow,
    ← pow_mul, Nat.mul_comm 2 j, pow_mul]
  ring

private theorem inclusion_step (hn : 0 < n) (hw : w ≤ n) (j : ℕ) :
    let q := ((w - j : ℕ) : ℝ) / (n - j : ℕ)
    q ≤ (w : ℝ) / n ∧ (w : ℝ) / n - q ≤ (j : ℝ) / n := by
  dsimp
  have hn' : (0 : ℝ) < n := by positivity
  by_cases h : w ≤ j
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div, sub_zero]
    exact ⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast h) hn'.le⟩
  have hjw : j < w := lt_of_not_ge h
  have hjn : j < n := hjw.trans_le hw
  have hw' : (w : ℝ) ≤ n := by exact_mod_cast hw
  have hjw' : (j : ℝ) < w := by exact_mod_cast hjw
  have hn'' : (0 : ℝ) < n - (j : ℝ) := sub_pos.mpr (hjw'.trans_le hw')
  rw [Nat.cast_sub hjw.le, Nat.cast_sub hjn.le]
  constructor
  · rw [div_le_div_iff₀ hn'' hn']
    nlinarith
  · rw [sub_le_comm, ← sub_div]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hjw'.le) hn'' (by simp)

private theorem inclusion_le (hn : 0 < n) (hw : w ≤ n) (j : ℕ) :
    shellInclusion n w j ≤ ((w : ℝ) / n) ^ j := by
  induction j with
  | zero => simp [shellInclusion]
  | succ j ih =>
    rw [shellInclusion, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_mul, mul_div_mul_comm, pow_succ']
    exact mul_le_mul (inclusion_step hn hw j).1 ih (by positivity) (by positivity)

/-- Loss from sampling without replacement, allowing the event to become
impossible when the selected subset is larger than the weight. -/
theorem shellInclusion_gap (hn : 0 < n) (hw : w ≤ n) (j : ℕ) :
    ((w : ℝ) / n) ^ (j + 1) - shellInclusion n w (j + 1) ≤
      (2 : ℝ) ^ j * ((w : ℝ) / n) ^ j / n := by
  induction j with
  | zero => simp [shellInclusion]
  | succ j ih =>
    let p : ℝ := (w : ℝ) / n
    let q : ℝ := ((w - (j + 1) : ℕ) : ℝ) / (n - (j + 1) : ℕ)
    let a := shellInclusion n w (j + 1)
    have hp : 0 ≤ p := by unfold p; positivity
    have ha : 0 ≤ a := by unfold a shellInclusion; positivity
    have hs : shellInclusion n w (j + 1 + 1) = q * a := by
      unfold a q shellInclusion
      rw [Nat.descFactorial_succ w (j + 1), Nat.descFactorial_succ n (j + 1),
        Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
    have hq : p - q ≤ (2 : ℝ) ^ j / n := by
      refine (inclusion_step hn hw (j + 1)).2.trans
        (div_le_div_of_nonneg_right ?_ (by positivity))
      exact_mod_cast (show j + 1 ≤ 2 ^ j from Nat.lt_two_pow_self)
    change p ^ (j + 1 + 1) - shellInclusion n w (j + 1 + 1) ≤ 2 ^ (j + 1) * p ^ (j + 1) / n
    rw [hs]
    calc
      _ = p * (p ^ (j + 1) - a) + (p - q) * a := by ring
      _ ≤ p * (2 ^ j * p ^ j / n) + (2 ^ j / n) * p ^ (j + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hp)
          (mul_le_mul hq (inclusion_le hn hw _) ha (by positivity))
      _ = _ := by ring

private theorem series_term (hn : 0 < n) (hw : w ≤ n) {χ : ℝ} (hχ : 0 ≤ χ) (j : ℕ) :
    let p := (w : ℝ) / n
    (n.choose (j + 2) : ℝ) * χ ^ (j + 2) *
        (p ^ (j + 2) - shellInclusion n w (j + 2)) ^ 2 ≤
      (4 * χ ^ 2 * p ^ 2) * ((4 * χ * (n * p ^ 2)) ^ j / j.factorial) := by
  intro p
  have hchoose : (n.choose (j + 2) : ℝ) ≤ (n : ℝ) ^ (j + 2) / j.factorial := by
    refine (Nat.choose_le_pow_div _ _).trans ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast Nat.factorial_le (Nat.le_add_right j 2)
  have hgap := pow_le_pow_left₀ (sub_nonneg.mpr (inclusion_le hn hw _))
    (shellInclusion_gap hn hw (j + 1)) 2
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hchoose (pow_nonneg hχ _))
    hgap (sq_nonneg _) (by positivity)).trans_eq ?_
  change (n : ℝ) ^ (j + 2) / j.factorial * χ ^ (j + 2) *
    (2 ^ (j + 1) * p ^ (j + 1) / n) ^ 2 = _
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_add, pow_add, pow_succ, pow_succ p]
  field_simp
  ring_nf
  rw [Nat.mul_comm j 2, pow_mul, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]

/-- Uniform O((w/n)²) bound with explicit coefficient. The first two terms
in the series vanish identically. The remaining terms are dominated by the
exponential series with argument 4χ n (w/n)². -/
theorem shellSeries_le (hn : 0 < n) (S : Finset (Fin n)) (hw : S.card = w)
    {χ C : ℝ} (hχ : 0 ≤ χ) (hs : (w : ℝ) ≤ C * Real.sqrt n) :
    shellMean w (fun T => (1 + χ) ^ (S ∩ T).card) -
        2 * (1 + χ * ((w : ℝ) / n)) ^ w + (1 + χ * ((w : ℝ) / n) ^ 2) ^ n ≤
      (4 * χ ^ 2 * Real.exp (4 * χ * C ^ 2)) * ((w : ℝ) / n) ^ 2 := by
  let p := (w : ℝ) / n
  have hwn : w ≤ n := by simpa [hw] using card_le_univ S
  have hscale : (n : ℝ) * p ^ 2 ≤ C ^ 2 := by
    have h : (w : ℝ) ^ 2 ≤ C ^ 2 * n := by
      simpa [mul_pow, Real.sq_sqrt] using pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2
    unfold p
    rw [div_pow]
    field_simp
    simpa only [mul_comm] using h
  have he : Real.exp (4 * χ * (n * p ^ 2)) ≤ Real.exp (4 * χ * C ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hscale (by positivity))
  rw [shellSeries_eq S hw]
  let f (i : ℕ) := (n.choose i : ℝ) * χ ^ i * (p ^ i - shellInclusion n w i) ^ 2
  have hf0 : f 0 = 0 := by simp [f, shellInclusion]
  have hf1 : f 1 = 0 := by simp [f, shellInclusion, p]
  change ∑ i ∈ range (n + 1), f i ≤ 4 * χ ^ 2 * Real.exp (4 * χ * C ^ 2) * p ^ 2
  rw [show n + 1 = n - 1 + 1 + 1 by omega, sum_range_succ', sum_range_succ',
    hf0, hf1, add_zero, add_zero]
  calc
    _ ≤ ∑ j ∈ range (n - 1), (4 * χ ^ 2 * p ^ 2) *
          ((4 * χ * (n * p ^ 2)) ^ j / j.factorial) :=
      sum_le_sum (fun j _ => series_term hn hwn hχ j)
    _ ≤ 4 * χ ^ 2 * p ^ 2 * Real.exp (4 * χ * C ^ 2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((Real.sum_le_exp_of_nonneg (by positivity) _).trans he)
        (by positivity)
    _ = _ := by ring

end

run_cmd do
  for result in #[``shellSeries_eq, ``shellInclusion_gap, ``shellSeries_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
