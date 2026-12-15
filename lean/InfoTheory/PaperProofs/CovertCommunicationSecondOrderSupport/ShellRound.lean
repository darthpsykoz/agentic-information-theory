import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceKL

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

open Filter

/-- Integer shell weights can be chosen within a constant of the KL radius,
while leaving enough slack for a positive inverse-square-root remainder. -/
theorem shell_round_kl {δ χ L : ℝ} (hδ : 0 < δ) (hχ : 0 < χ) (hL : 0 < L) :
    let a := Real.sqrt (2*δ) / Real.sqrt χ
    ∃ H > 0, ∀ N : ℕ, ∀ᶠ n : ℕ in atTop, ∃ w : ℕ,
      N ≤ w ∧ w ≤ n ∧ (w : ℝ) ≤ a * Real.sqrt n ∧
      a * Real.sqrt n ≤ (w : ℝ) + H ∧
      (w : ℝ)^2 * χ / (2*n) + L / Real.sqrt n ≤ δ := by
  dsimp only
  let a := Real.sqrt (2*δ) / Real.sqrt χ
  let B := 2*L/(a*χ)
  have ha : 0 < a := div_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 hχ)
  have hB : 0 < B := div_pos (by positivity) (by positivity)
  have ha2 : a^2*χ = 2*δ := by
    dsimp [a]
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hχ.le]
    field_simp
  have hBident : B*a*χ = 2*L := by
    dsimp [B]
    field_simp [ha.ne', hχ.ne']
  refine ⟨B+1, by positivity, ?_⟩
  intro N
  let T : ℝ := max (a+1) ((B+(N:ℝ)+1)/a)
  have hT : 0 < T := lt_of_lt_of_le (by positivity : 0 < a+1) (le_max_left _ _)
  obtain ⟨K, hK⟩ := exists_nat_ge (T^2)
  filter_upwards [eventually_ge_atTop (max K 1)] with n hn
  have hnK : K ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
  have hroot : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hnpos
  have hsquare : Real.sqrt (n:ℝ)^2 = n := Real.sq_sqrt hnpos.le
  have hTn : T^2 ≤ (n:ℝ) := hK.trans (by exact_mod_cast hnK)
  have hTx : T ≤ Real.sqrt (n:ℝ) := by
    have h := Real.sqrt_le_sqrt hTn
    simpa [Real.sqrt_sq hT.le] using h
  have hax : a + 1 ≤ Real.sqrt (n:ℝ) := (le_max_left _ _).trans hTx
  have hNx : (B+(N:ℝ)+1)/a ≤ Real.sqrt (n:ℝ) := (le_max_right _ _).trans hTx
  have hNax : B+(N:ℝ)+1 ≤ a*Real.sqrt (n:ℝ) := by
    have := (div_le_iff₀ ha).1 hNx
    nlinarith
  let w : ℕ := ⌊a*Real.sqrt (n:ℝ)-B⌋₊
  have hnon : 0 ≤ a*Real.sqrt (n:ℝ)-B := by linarith [show (0:ℝ) ≤ (N:ℝ) from Nat.cast_nonneg N]
  have hwup : (w:ℝ) ≤ a*Real.sqrt (n:ℝ)-B := Nat.floor_le hnon
  have hwlow : a*Real.sqrt (n:ℝ)-B < (w:ℝ)+1 := Nat.lt_floor_add_one _
  have hwN : N ≤ w := by exact_mod_cast (show (N:ℝ) ≤ w by linarith)
  have hwn : w ≤ n := by
    have hsq : a*Real.sqrt (n:ℝ) ≤ (n:ℝ) := by nlinarith [mul_nonneg (show 0 ≤ Real.sqrt (n:ℝ)-a by linarith) hroot.le]
    exact_mod_cast (show (w:ℝ) ≤ n by linarith)
  refine ⟨w, hwN, hwn, by linarith, by linarith, ?_⟩
  have hw_non : 0 ≤ (w:ℝ) := Nat.cast_nonneg _
  have hmul : (w:ℝ)^2 ≤ (a*Real.sqrt (n:ℝ)-B)*(a*Real.sqrt (n:ℝ)) := by
    have h1 := mul_self_le_mul_self hw_non (show (w:ℝ) ≤ a*Real.sqrt (n:ℝ) by linarith)
    have h2 := mul_le_mul_of_nonneg_right hwup (mul_nonneg ha.le hroot.le)
    nlinarith
  have hmulχ := mul_le_mul_of_nonneg_right hmul hχ.le
  have hbudget : (w:ℝ)^2*χ + 2*L*Real.sqrt (n:ℝ) ≤ 2*δ*(n:ℝ) := by
    nlinarith [ha2, hBident]
  apply (le_sub_iff_add_le).1 ?_
  apply (div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))).2
  have hd : L / Real.sqrt (n:ℝ) * (2*(n:ℝ)) = 2*L*Real.sqrt (n:ℝ) := by
    field_simp [hroot.ne']
    nlinarith [hsquare]
  nlinarith [hd]

run_cmd do
  for result in #[``shell_round_kl] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
