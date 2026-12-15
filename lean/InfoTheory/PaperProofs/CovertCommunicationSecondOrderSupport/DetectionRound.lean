import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShiftRound

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder
open Filter

theorem detection_round {s χ B : ℝ} (hs : 0 < s) (hχ : 0 < χ) (hb : 0 < B) :
    let a := s / Real.sqrt χ
    ∃ H > 0, ∀ᶠ n : ℕ in atTop, ∃ w : ℕ,
      1 ≤ w ∧ 2*w ≤ n ∧ 1 ≤ a*Real.sqrt n ∧
      a*Real.sqrt n ≤ (w:ℝ) ∧ (w:ℝ) ≤ a*Real.sqrt n+H ∧
      B ≤ Real.sqrt n ∧ s+B/Real.sqrt n ≤ (w:ℝ)*Real.sqrt (χ/n) ∧
      (w:ℝ)*Real.sqrt (χ/n) ≤ s+1 := by
  dsimp only
  let c := Real.sqrt χ
  let a := s / c
  let d := B / c
  let H := d + 1
  have hc : 0 < c := Real.sqrt_pos.mpr hχ
  have ha : 0 < a := div_pos hs hc
  have hd : 0 < d := div_pos hb hc
  have hH : 0 < H := by dsimp [H]; positivity
  have hac : a*c = s := by dsimp [a]; field_simp
  have hdc : d*c = B := by dsimp [d]; field_simp
  let T : ℝ := max (max (max B (1/a)) 1) (max (2*(a+H)) (H*c))
  have hT : 0 < T := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
    ((le_max_right (max B (1/a)) 1).trans (le_max_left _ _))
  obtain ⟨K, hK⟩ := exists_nat_ge (T^2)
  refine ⟨H, hH, ?_⟩
  filter_upwards [eventually_ge_atTop (max K 1)] with n hn
  have hnK : K ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
  have hx : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hnpos
  have hsquare : Real.sqrt (n:ℝ)^2 = n := Real.sq_sqrt hnpos.le
  have hTn : T^2 ≤ (n:ℝ) := hK.trans (by exact_mod_cast hnK)
  have hTx : T ≤ Real.sqrt (n:ℝ) := by
    have h := Real.sqrt_le_sqrt hTn
    simpa [Real.sqrt_sq hT.le] using h
  have hB : B ≤ Real.sqrt (n:ℝ) := (le_max_left B (1/a)).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hTx))
  have hi : 1/a ≤ Real.sqrt (n:ℝ) := (le_max_right B (1/a)).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hTx))
  have hx1 : 1 ≤ Real.sqrt (n:ℝ) := (le_max_right (max B (1/a)) 1).trans ((le_max_left _ _).trans hTx)
  have hx2 : 2*(a+H) ≤ Real.sqrt (n:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hTx)
  have hx3 : H*c ≤ Real.sqrt (n:ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hTx)
  have hax : 1 ≤ a * Real.sqrt (n:ℝ) := by
    have hh := (div_le_iff₀ ha).mp hi
    nlinarith
  let w : ℕ := ⌈a*Real.sqrt (n:ℝ)+d⌉₊
  have hwlo : a*Real.sqrt (n:ℝ)+d ≤ (w:ℝ) := Nat.le_ceil _
  have hwhi : (w:ℝ) ≤ a*Real.sqrt (n:ℝ)+H := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ a*Real.sqrt (n:ℝ)+d by positivity)
    dsimp [w, H] at *
    linarith
  have hw1 : 1 ≤ w := by exact_mod_cast (show (1:ℝ) ≤ w by linarith)
  have hw2 : 2*w ≤ n := by
    have hh := mul_nonneg (show 0 ≤ Real.sqrt (n:ℝ) - 2*(a+H) by linarith) hx.le
    have hh2 := mul_nonneg hH.le (show 0 ≤ Real.sqrt (n:ℝ)-1 by linarith)
    have hwreal : (2:ℝ)*w ≤ n := by nlinarith [hsquare]
    exact_mod_cast hwreal
  have hratio : Real.sqrt (χ / (n:ℝ)) = c / Real.sqrt (n:ℝ) := Real.sqrt_div hχ.le (n:ℝ)
  have hlow : s+B/Real.sqrt (n:ℝ) ≤ (w:ℝ)*Real.sqrt (χ/n) := by
    rw [hratio, ← mul_div_assoc]
    apply (le_div_iff₀ hx).mpr
    have hh := mul_le_mul_of_nonneg_right hwlo hc.le
    have he : (s + B / Real.sqrt (n:ℝ))*Real.sqrt (n:ℝ) = s*Real.sqrt (n:ℝ)+B := by field_simp
    rw [he]
    nlinarith [hac, hdc]
  have hupp : (w:ℝ)*Real.sqrt (χ/n) ≤ s+1 := by
    rw [hratio, ← mul_div_assoc, div_le_iff₀ hx]
    have hh := mul_le_mul_of_nonneg_right hwhi hc.le
    nlinarith [hac]
  exact ⟨w, hw1, hw2, hax, by linarith, hwhi, hB, hlow, hupp⟩

run_cmd do
  for result in #[``detection_round] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
