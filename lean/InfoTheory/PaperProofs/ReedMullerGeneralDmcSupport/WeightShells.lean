import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.DirectionalAsymptotics
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.MinimumDistance

/-! The dyadic competitor-weight estimate in the block decoding proof. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open scoped BigOperators

private noncomputable local instance codeFintype (m r : ℕ) :
    Fintype (reedMullerCode m r) := Fintype.ofFinite _

private theorem dyadic_shell_cover {m r L w : ℕ} (hr : r < m) (hLo : 2^(m-r) ≤ w) (hHi : w ≤ 2^(m-L)) :
    ∃ q ∈ Icc (m-r) (m-L), 2^(q-1) < w ∧ w ≤ 2^q := by
  have hEx : ∃ q : ℕ, w ≤ 2^q := ⟨m-L, hHi⟩
  let q := Nat.find hEx
  have hq := Nat.find_spec hEx
  have hqHi : q ≤ m-L := Nat.find_min' hEx hHi
  have hqLo : m-r ≤ q := by
    by_contra! h
    exact (not_lt_of_ge (hLo.trans hq)) (Nat.pow_lt_pow_right (by decide) h)
  refine ⟨q, mem_Icc.mpr ⟨hqLo,hqHi⟩, ?_, hq⟩
  exact lt_of_not_ge (Nat.find_min hEx (show q-1 < q by omega))

private theorem card_rm_weight_filter (m r w : ℕ) :
    (univ.filter (fun f : reedMullerCode m r => rmWordWeight f.val ≤ w)).card = rmLowWeightCount m r w := by
  classical
  unfold rmLowWeightCount
  let e : {f : reedMullerCode m r // rmWordWeight f.val ≤ w} ≃
      {f // f ∈ (univ.filter (fun f : reedMullerCode m r => rmWordWeight f.val ≤ w))} :=
    { toFun := fun f => ⟨f.val, mem_filter.mpr ⟨mem_univ _, f.property⟩⟩
      invFun := fun f => ⟨f.val, (mem_filter.mp f.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- If the enumerator bounds hold over the admissible dyadic scales,
the unconditional list-competitor sum has a double-exponential bound. -/
theorem rm_competitor_shell_sum {m r L : ℕ} (hL : 1 ≤ L) (hLr : L ≤ r) (hr : r < m)
    {B : ℝ} (hB₀ : 0 < B) (hB₁ : B < 1)
    (hCount : ∀ ℓ : ℕ, L ≤ ℓ → ℓ ≤ r →
      log2 ((rmLowWeightCount m r (2^(m-ℓ)) : ℕ) : ℝ) ≤ (-log2 B / 4) * (2:ℝ)^(m-ℓ)) :
    (by classical exact ∑ f : reedMullerCode m r,
      if f ≠ 0 ∧ rmWordWeight f.val ≤ 2^(m-L) then B ^ rmWordWeight f.val else 0) ≤
      (m:ℝ) * Real.exp ((Real.log B / 4) * (2:ℝ)^(m-r)) := by
  classical
  let Q := Icc (m-r) (m-L)
  let A (q : ℕ) (f : reedMullerCode m r) : ℝ :=
    if 2^(q-1) < rmWordWeight f.val ∧ rmWordWeight f.val ≤ 2^q then B ^ rmWordWeight f.val else 0
  have hA (q : ℕ) (f : reedMullerCode m r) : 0 ≤ A q f := by
    dsimp [A]
    split_ifs <;> positivity
  have hLogB : Real.log B < 0 := Real.log_neg hB₀ hB₁
  have hLn : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hShell (q : ℕ) (hq : q ∈ Q) :
      ∑ f : reedMullerCode m r, A q f ≤ Real.exp ((Real.log B / 4)*(2:ℝ)^q) := by
    obtain ⟨hq₀, hq₁⟩ := mem_Icc.mp hq
    have hqPos : 0 < q := by omega
    have hqM : q ≤ m := by omega
    let ℓ := m-q
    have hqEq : m-ℓ = q := by dsimp [ℓ]; omega
    have hC := hCount ℓ (by dsimp [ℓ]; omega) (by dsimp [ℓ]; omega)
    rw [hqEq] at hC
    have hPos : 0 < (rmLowWeightCount m r (2^q) : ℝ) := by exact_mod_cast rmLowWeightCount_pos m r (2^q)
    have hCountExp : (rmLowWeightCount m r (2^q) : ℝ) ≤ Real.exp (-(Real.log B/4) * (2:ℝ)^q) := by
      rw [← Real.exp_log hPos]
      apply Real.exp_le_exp.mpr
      unfold log2 at hC
      have h := (div_le_iff₀ hLn).mp hC
      calc
        _ ≤ _ := h
        _ = _ := by field_simp
    have hOne : (2:ℝ)^(q-1) * 2 = (2:ℝ)^q := by
      nth_rw 2 [show q = (q-1)+1 by omega]
      rw [pow_succ]
    have hScale : B ^ (2^(q-1):ℕ) = Real.exp ((Real.log B/2) * (2:ℝ)^q) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB₀]
      congr 1
      push_cast
      nlinarith only [congrArg (fun x : ℝ => x*Real.log B) hOne]
    calc
      _ ≤ ∑ f : reedMullerCode m r,
          if rmWordWeight f.val ≤ 2^q then B ^ (2^(q-1):ℕ) else 0 := by
        apply sum_le_sum
        intro f _
        dsimp [A]
        split_ifs with hIn hW hW
        · exact pow_le_pow_of_le_one hB₀.le hB₁.le hIn.1.le
        · exact False.elim (hW hIn.2)
        · positivity
        · exact le_rfl
      _ = (rmLowWeightCount m r (2^q) : ℝ) * B ^ (2^(q-1):ℕ) := by
        rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, card_rm_weight_filter]
      _ ≤ Real.exp (-(Real.log B/4) * (2:ℝ)^q) * Real.exp ((Real.log B/2) * (2:ℝ)^q) := by
        rw [hScale]
        exact mul_le_mul_of_nonneg_right hCountExp (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ ∑ f : reedMullerCode m r, ∑ q ∈ Q, A q f := by
      apply sum_le_sum
      intro f _
      split_ifs with hf
      · have hwt := reedMuller_minimum_weight hr.le f.property
          (fun hz => hf.1 (Subtype.ext hz))
        obtain ⟨q, hq, hLower, hUpper⟩ := dyadic_shell_cover hr hwt hf.2
        have hSingle := single_le_sum (fun i _ => hA i f) hq
        simpa only [A, hLower, hUpper, true_and, ↓reduceIte] using hSingle
      · exact sum_nonneg fun i _ => hA i f
    _ = ∑ q ∈ Q, ∑ f : reedMullerCode m r, A q f := sum_comm
    _ ≤ ∑ _q ∈ Q, Real.exp ((Real.log B / 4) * (2:ℝ)^(m-r)) := by
      apply sum_le_sum
      intro q hq
      have hq' := (mem_Icc.mp hq).1
      apply (hShell q hq).trans
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (pow_le_pow_right₀ (by norm_num) hq') (by linarith)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact_mod_cast (show Q.card ≤ m by
        dsimp [Q]
        rw [Nat.card_Icc]
        omega)

/-- At a zero Bhattacharyya coefficient every nonzero-word term vanishes. -/
theorem rm_competitor_shell_sum_zero {m r L : ℕ} :
    (by classical exact ∑ f : reedMullerCode m r,
      if f ≠ 0 ∧ rmWordWeight f.val ≤ 2^(m-L) then (0:ℝ)^rmWordWeight f.val else 0) = (0:ℝ) := by
  classical
  apply sum_eq_zero
  intro f _
  split_ifs with hf
  · exact zero_pow (rmWordWeight_pos_of_ne_zero (fun hz => hf.1 (Subtype.ext hz))).ne'
  · rfl

run_cmd do
  for result in #[``rm_competitor_shell_sum, ``rm_competitor_shell_sum_zero] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
