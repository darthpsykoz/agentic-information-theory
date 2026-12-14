import InfoTheory.Known.Coding
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul

/-! Deterministic sign-list reduction in the real square-design converse. -/

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

open Finset Matrix
open scoped BigOperators

/-- Label `+1` by `1` and `-1` by `0`, including the manuscript's tie at zero. -/
noncomputable def signBit (x : ℝ) : Fin 2 := if 0 ≤ x then 1 else 0

noncomputable def binaryEntropyNats (ρ : ℝ) : ℝ :=
  -ρ * Real.log ρ - (1-ρ) * Real.log (1-ρ)

noncomputable def realEnergy {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, (x i)^2

private theorem mismatch_sq_ge {v w : ℝ} (h : signBit w ≠ signBit v) : v^2 ≤ (w-v)^2 := by
  unfold signBit at h
  by_cases hv : 0 ≤ v <;> by_cases hw : 0 ≤ w
  · simp [hv, hw] at h
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hw) hv, sq_nonneg w]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hw (le_of_not_ge hv), sq_nonneg w]
  · simp [hv, hw] at h

private theorem signBit_neg {x : ℝ} (h : x ≠ 0) : signBit (-x) = 1 - signBit x := by
  rcases lt_or_gt_of_ne h with h₀ | h₀
  · simp [signBit, h₀.le, show ¬ 0 ≤ x by linarith]
  · simp [signBit, h₀.le, show ¬ 0 ≤ -x by linarith]

/-- For high-magnitude coordinates, every sign mismatch costs at least `threshold^2`. -/
theorem sign_hamming_le_of_measurement_error {d : ℕ} (v w : Fin d → ℝ)
    {threshold budget : ℝ} (ht : 0 < threshold) (_hb : 0 ≤ budget)
    (hsmall : (((univ : Finset (Fin d)).filter (fun i => |v i| < threshold)).card : ℝ) ≤ budget / 2)
    (herror : realEnergy (w-v) ≤ (budget/2) * threshold^2) :
    (hammingDistVec (fun i => signBit (w i)) (fun i => signBit (v i)) : ℝ) ≤ budget := by
  let bad := (univ : Finset (Fin d)).filter (fun i => signBit (w i) ≠ signBit (v i))
  let low := (univ : Finset (Fin d)).filter (fun i => |v i| < threshold)
  let high := bad \ low
  have hh : (high.card : ℝ) * threshold^2 ≤ realEnergy (w-v) := by
    calc
      _ = ∑ _ ∈ high, threshold^2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ high, ((w-v) i)^2 := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hbI, hn⟩ := mem_sdiff.mp hi
        have hv : threshold ≤ |v i| := le_of_not_gt fun h => hn (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hle := (pow_le_pow_left₀ ht.le hv 2).trans_eq (sq_abs (v i))
        exact hle.trans (mismatch_sq_ge (mem_filter.mp hbI).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
  have hh' : (high.card : ℝ) ≤ budget/2 :=
    le_of_mul_le_mul_right (hh.trans herror) (sq_pos_of_pos ht)
  have hc : bad.card ≤ high.card + low.card := by
    have hdis := card_sdiff_add_card_eq_card (s := bad ∩ low) (t := bad) inter_subset_left
    rw [sdiff_inter_self_left] at hdis
    exact hdis.ge.trans (Nat.add_le_add_left (card_le_card inter_subset_right) _)
  change (bad.card : ℝ) ≤ _
  have hc' : (bad.card : ℝ) ≤ (high.card : ℝ) + low.card := by exact_mod_cast hc
  exact hc'.trans (by linarith only [hh', hsmall])

/-- The actual square-design distortion-to-Hamming implication from Theorem 2(b). -/
theorem real_square_sign_hamming {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ)
    (x xhat : Fin d → ℝ) {ρ C₀ : ℝ} (hρ : 0 < ρ) (hC : 0 < C₀)
    (hOp : ∀ v : Fin d → ℝ, realEnergy (A *ᵥ v) ≤ C₀^2 * (d : ℝ) * realEnergy v)
    (hsmall : (((univ : Finset (Fin d)).filter (fun i => |(A *ᵥ x) i| < (ρ/8) * Real.sqrt d)).card : ℝ)
      ≤ ρ * d / 2)
    (hzero : ∀ i, (A *ᵥ x) i ≠ 0)
    (herror : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      realEnergy (xhat - σ • x) ≤ (ρ * (ρ/8)^2 / (2*C₀^2)) * d) :
    ∃ flipped : Bool,
      (hammingDistVec (fun i => signBit ((A *ᵥ xhat) i))
        (fun i => if flipped then 1 - signBit ((A *ᵥ x) i) else signBit ((A *ᵥ x) i)) : ℝ) ≤ ρ * d := by
  obtain ⟨σ,hσ,herr⟩ := herror
  let t := (ρ/8) * Real.sqrt d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ht : 0 < t := mul_pos (by linarith) (Real.sqrt_pos.2 hd')
  have hA : A *ᵥ (σ • x) = σ • (A *ᵥ x) := mulVec_smul A σ x
  have hpow : t^2 = (ρ/8)^2 * d := by dsimp [t]; rw [mul_pow, Real.sq_sqrt hd'.le]
  have hmeasure : realEnergy (A *ᵥ xhat - A *ᵥ (σ • x)) ≤ (ρ * d / 2) * t^2 := by
    rw [← mulVec_sub]
    refine (hOp _).trans ?_
    have hb := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ C₀^2 * (d : ℝ))
    rw [hpow]
    convert hb using 1
    field_simp [hC.ne']
  have hsmall' : (((univ : Finset (Fin d)).filter (fun i => |(A *ᵥ (σ • x)) i| < t)).card : ℝ)
      ≤ (ρ*d)/2 := by
    rw [hA]
    rcases hσ with h | h
    · simpa only [h, one_smul] using hsmall
    · simpa only [h, neg_smul, one_smul, Pi.neg_apply, abs_neg] using hsmall
  have H := sign_hamming_le_of_measurement_error (A *ᵥ (σ • x)) (A *ᵥ xhat)
    ht (by positivity : 0 ≤ ρ * (d : ℝ)) hsmall' hmeasure
  rw [hA] at H
  rcases hσ with he | he
  · refine ⟨false, ?_⟩
    simpa only [he, one_smul, Bool.false_eq_true, ite_false] using H
  · refine ⟨true, ?_⟩
    simpa only [he, neg_smul, one_smul, Pi.neg_apply, signBit_neg (hzero _), ite_true] using H

/-- The Hamming ball cardinality estimate with the exact binary entropy exponent. -/
theorem binary_hammingBall_card_le {d r : ℕ} (s : Fin d → Fin 2) {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1/2) (hr : (r : ℝ) ≤ ρ*d) :
    ((Known.hammingBall s r).card : ℝ) ≤ Real.exp (d * binaryEntropyNats ρ) := by
  have hρ₂ : 0 < 1-ρ := by linarith
  have hlog : Real.log ρ ≤ Real.log (1-ρ) := Real.log_le_log hρ₀ (by linarith)
  have hr' : r ≤ d := by
    have hcap : ρ * (d : ℝ) ≤ (d : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right (show ρ ≤ 1 by linarith) (Nat.cast_nonneg d)
    exact_mod_cast hr.trans hcap
  have hm (j : ℕ) (hj : j ∈ range (r+1)) :
      Real.exp (-(d * binaryEntropyNats ρ)) ≤ ρ^j * (1-ρ)^(d-j) := by
    have hjr : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
    have hjd : j ≤ d := hjr.trans hr'
    have hj' : (j : ℝ) ≤ ρ*d := (Nat.cast_le.mpr hjr).trans hr
    have hpos : 0 < ρ^j * (1-ρ)^(d-j) := by positivity
    rw [← Real.exp_log hpos, Real.exp_le_exp, Real.log_mul (pow_ne_zero _ hρ₀.ne')
      (pow_ne_zero _ hρ₂.ne'), Real.log_pow, Real.log_pow, Nat.cast_sub hjd]
    unfold binaryEntropyNats
    have he := mul_nonneg (sub_nonneg.mpr hj') (sub_nonneg.mpr hlog)
    nlinarith only [he]
  have hs : ∑ j ∈ range (d+1), (d.choose j : ℝ) * (ρ^j * (1-ρ)^(d-j)) = 1 := by
    have h := add_pow ρ (1-ρ) d
    rw [add_sub_cancel ρ 1, one_pow] at h
    convert h.symm using 1
    apply sum_congr rfl
    intro j _
    ring
  have hcard : ((Known.hammingBall s r).card : ℝ) * Real.exp (-(d * binaryEntropyNats ρ)) ≤ 1 := by
    rw [Known.card_hammingBall]
    norm_num [Nat.cast_sum, sum_mul]
    calc
      _ ≤ ∑ j ∈ range (r+1), (d.choose j : ℝ) * (ρ^j * (1-ρ)^(d-j)) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hm j hj) (by positivity)
      _ ≤ ∑ j ∈ range (d+1), (d.choose j : ℝ) * (ρ^j * (1-ρ)^(d-j)) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hr')) (fun j _ _ => by positivity)
      _ = _ := hs
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul] at hcard
  exact hcard

/-- The finite phase list for a decoder with a given set of messages. -/
noncomputable def realDecoderList {d M : ℕ} (s : Fin M → Fin d → Fin 2) (r : ℕ) :
    Finset (Fin d → Fin 2) := by
  classical
  exact univ.biUnion fun j => Known.hammingBall (s j) r ∪ Known.hammingBall (fun i => 1 - s j i) r

theorem realDecoderList_card_le {d M r : ℕ} (s : Fin M → Fin d → Fin 2) {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1/2) (hr : (r : ℝ) ≤ ρ*d) :
    ((realDecoderList s r).card : ℝ) ≤ 2 * M * Real.exp (d * binaryEntropyNats ρ) := by
  classical
  unfold realDecoderList
  calc
    _ ≤ ∑ j : Fin M, ((Known.hammingBall (s j) r ∪ Known.hammingBall (fun i => 1 - s j i) r).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ _ : Fin M, (2 * Real.exp (d * binaryEntropyNats ρ)) := by
      refine sum_le_sum fun j _ => ?_
      have ha := binary_hammingBall_card_le (s j) hρ₀ hρ₁ hr
      have hb := binary_hammingBall_card_le (fun i => 1 - s j i) hρ₀ hρ₁ hr
      have hc := card_union_le (Known.hammingBall (s j) r) (Known.hammingBall (fun i => 1 - s j i) r)
      have hc' : ((Known.hammingBall (s j) r ∪ Known.hammingBall (fun i => 1 - s j i) r).card : ℝ) ≤
          (Known.hammingBall (s j) r).card + (Known.hammingBall (fun i => 1 - s j i) r).card := by
        exact_mod_cast hc
      linarith
    _ = _ := by simp [nsmul_eq_mul]; ring

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
