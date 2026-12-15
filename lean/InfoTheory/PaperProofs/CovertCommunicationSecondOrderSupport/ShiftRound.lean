import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellRound

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder
open Filter

/-- A shifted integer shell leaves an inverse-square-root testing margin. -/
theorem shell_round_shift {s χ L p : ℝ} (hs : 0 < s) (hχ : 0 < χ)
    (hL : 0 < L) (hp : 0 < p) :
    let a := s / Real.sqrt χ
    ∃ H > 0, ∀ N : ℕ, ∀ᶠ n : ℕ in atTop, ∃ w : ℕ,
      N ≤ w ∧ w ≤ n ∧ (w : ℝ) ≤ a * Real.sqrt n ∧
      a * Real.sqrt n ≤ (w : ℝ) + H ∧
      (w : ℝ) * Real.sqrt (χ / n) ≤ s ∧
      L / Real.sqrt n ≤ p * (s - (w : ℝ) * Real.sqrt (χ / n)) := by
  dsimp only
  let a := s / Real.sqrt χ
  let B := L / (p * Real.sqrt χ)
  have hc : 0 < Real.sqrt χ := Real.sqrt_pos.2 hχ
  have ha : 0 < a := div_pos hs hc
  have hB : 0 < B := div_pos hL (mul_pos hp hc)
  have haident : a * Real.sqrt χ = s := by dsimp [a]; field_simp
  have hBident : p * B * Real.sqrt χ = L := by dsimp [B]; field_simp
  refine ⟨B + 1, by positivity, ?_⟩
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
  have hratio : Real.sqrt (χ / (n:ℝ)) = Real.sqrt χ / Real.sqrt (n:ℝ) := Real.sqrt_div hχ.le (n:ℝ)
  have hmargin : L ≤ p * (s - (w:ℝ) * Real.sqrt (χ/(n:ℝ))) * Real.sqrt (n:ℝ) := by
    rw [hratio]
    have hmul := mul_le_mul_of_nonneg_right hwup hc.le
    have heq : (w:ℝ) * (Real.sqrt χ / Real.sqrt (n:ℝ)) * Real.sqrt (n:ℝ) = (w:ℝ)*Real.sqrt χ := by field_simp
    have haident' := congrArg (fun x : ℝ => x * Real.sqrt (n:ℝ)) haident
    have hx : B * Real.sqrt χ ≤ s * Real.sqrt (n:ℝ) - (w:ℝ)*Real.sqrt χ := by
      nlinarith [hmul, haident']
    have hprod : p * (s - (w:ℝ) * (Real.sqrt χ / Real.sqrt (n:ℝ))) * Real.sqrt (n:ℝ) =
        p * (s * Real.sqrt (n:ℝ) - (w:ℝ) * Real.sqrt χ) := by
      rw [← heq]
      ring
    rw [hprod, ← hBident]
    nlinarith [mul_le_mul_of_nonneg_left hx hp.le]
  have hbudget : L / Real.sqrt (n:ℝ) ≤ p * (s - (w:ℝ) * Real.sqrt (χ/(n:ℝ))) :=
    (div_le_iff₀ hroot).2 hmargin
  refine ⟨w, hwN, hwn, by linarith, by linarith, ?_, hbudget⟩
  have : 0 < L / Real.sqrt (n:ℝ) := div_pos hL hroot
  nlinarith

run_cmd do
  for result in #[``shell_round_shift] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
