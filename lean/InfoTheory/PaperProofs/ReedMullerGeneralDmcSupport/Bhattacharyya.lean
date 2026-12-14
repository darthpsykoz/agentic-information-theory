import InfoTheory.Bridge.Mathlib
import InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter
import Mathlib.InformationTheory.Hamming

/-! The pairwise decoding estimate for an arbitrary finite binary-input DMC. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open scoped BigOperators
open InfoTheory InfoTheory.Bridge Finset
open InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter

variable {Y : Type*} [Fintype Y]

private theorem bhatt_eq_one_iff_rows (W : DMC Bool Y) :
    bhatt W = 1 ↔ ∀ y, W.trans true y = W.trans false y := by
  have hs : (∑ y, (Real.sqrt (W.trans true y) - Real.sqrt (W.trans false y)) ^ 2) =
      2 - 2 * bhatt W := by
    calc
      _ = ∑ y, (W.trans true y + W.trans false y -
          2 * Real.sqrt (W.trans true y * W.trans false y)) := by
        refine sum_congr rfl fun y _ => ?_
        rw [Real.sqrt_mul (W.nonneg true y)]
        nlinarith [Real.sq_sqrt (W.nonneg true y), Real.sq_sqrt (W.nonneg false y)]
      _ = _ := by
        rw [sum_sub_distrib, sum_add_distrib, W.sum_one, W.sum_one, ← mul_sum]
        unfold bhatt
        ring
  constructor
  · intro h y
    have hz : (∑ z, (Real.sqrt (W.trans true z) - Real.sqrt (W.trans false z)) ^ 2) = 0 := by
      rw [hs, h]
      norm_num
    have hy := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz y (mem_univ y)
    have hsqrt : Real.sqrt (W.trans true y) = Real.sqrt (W.trans false y) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hy)
    exact Real.sqrt_inj (W.nonneg true y) (W.nonneg false y) |>.mp hsqrt
  · intro h
    unfold bhatt
    simp only [h, Real.sqrt_mul_self (W.nonneg false _), W.sum_one]

private theorem uniformMI_eq_zero_iff_rows (W : DMC Bool Y) :
    W.mutualInfo ProbDist.uniform = 0 ↔ ∀ y, W.trans true y = W.trans false y := by
  let J := W.joint ProbDist.uniform
  have hu (b : Bool) : (ProbDist.uniform : ProbDist Bool).pmf b = 1 / 2 := by
    norm_num [ProbDist.uniform]
  have hfst (b : Bool) : J.fst.pmf b = 1 / 2 := by
    change ∑ y, (ProbDist.uniform : ProbDist Bool).pmf b * W.trans b y = 1 / 2
    rw [← mul_sum, W.sum_one, mul_one, hu]
  have hj (b : Bool) (y : Y) : J.pmf (b, y) = (1 / 2) * W.trans b y := by
    change (ProbDist.uniform : ProbDist Bool).pmf b * W.trans b y = _
    rw [hu]
  change mutualInfo J = 0 ↔ _
  rw [mutualInfo_eq_zero_iff_indep J]
  constructor
  · intro h y
    have hs (b : Bool) : W.trans b y = J.snd.pmf y := by
      have hh := congrArg (fun P : ProbDist (Bool × Y) => P.pmf (b, y)) h
      change J.pmf (b, y) = J.fst.pmf b * J.snd.pmf y at hh
      rw [hj, hfst] at hh
      linarith
    exact (hs true).trans (hs false).symm
  · intro h
    have ext_pmf (P Q : ProbDist (Bool × Y)) (hpq : P.pmf = Q.pmf) : P = Q := by
      cases P
      cases Q
      simpa only [ProbDist.mk.injEq] using hpq
    apply ext_pmf
    funext xy
    obtain ⟨b, y⟩ := xy
    change J.pmf (b, y) = J.fst.pmf b * J.snd.pmf y
    have hs : J.snd.pmf y = W.trans false y := by
      change ∑ a : Bool, J.pmf (a, y) = W.trans false y
      rw [Fintype.sum_bool, hj false, hj true, h]
      ring
    rw [hj, hfst, hs]
    cases b <;> simp [h]

/-- Lemma 8(1). The coefficient is below one precisely when the uniform
input carries positive information about the output. -/
theorem bhattacharyya_lt_one_iff_uniformMI_pos (W : DMC Bool Y) :
    bhatt W < 1 ↔ 0 < W.mutualInfo ProbDist.uniform := by
  have hzero := (bhatt_eq_one_iff_rows W).trans (uniformMI_eq_zero_iff_rows W).symm
  constructor
  · intro h
    exact lt_of_le_of_ne (mutualInfo_nonneg (W.joint _)) (fun he => h.ne (hzero.mpr he.symm))
  · intro h
    exact lt_of_le_of_ne (bhatt_le_one W) (fun he => h.ne (hzero.mp he).symm)

/-- Lemma 8(2). The sum includes likelihood ties, and the result holds
also for words at distance zero and for channels with zero transitions. -/
theorem pairwise_likelihood_error_le (W : DMC Bool Y) (n : ℕ) (c c' : Fin n → Bool) :
    (∑ y : Fin n → Y, if (W.power n).trans c y ≤ (W.power n).trans c' y
      then (W.power n).trans c y else 0) ≤ bhatt W ^ hammingDist c c' := by
  calc
    _ ≤ ∑ y, Real.sqrt ((W.power n).trans c y * (W.power n).trans c' y) := by
      refine sum_le_sum fun y _ => ?_
      split_ifs with h
      · exact Real.le_sqrt_of_sq_le (by
          simpa only [pow_two] using mul_le_mul_of_nonneg_left h ((W.power n).nonneg c y))
      · exact Real.sqrt_nonneg _
    _ = _ := by
      rw [power_pair_bhatt]
      simp [kern, agree, hammingDist, Finset.prod_ite]

run_cmd do
  for result in #[``bhattacharyya_lt_one_iff_uniformMI_pos, ``pairwise_likelihood_error_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
