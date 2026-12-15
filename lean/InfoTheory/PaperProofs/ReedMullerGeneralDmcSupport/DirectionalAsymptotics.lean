import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.DirectionalEnumerator
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.BinomialLowerTail

/-! The eventual directional-derivative weight-enumerator bound. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory Finset
open scoped BigOperators

private theorem polynomial_overhead_le {m q : ℕ} (hm : 0 < m)
    (hq : (m : ℝ)/4 ≤ (q : ℝ)) :
    (m : ℝ)^2 / (2 : ℝ)^q ≤ (24 / (Real.log 2 / 4)^4) / (m : ℝ)^2 := by
  let c := Real.log 2 / 4
  let C := 24 / c^4
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hC : 0 < C := div_pos (by norm_num) (pow_pos hc _)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hp : 0 < (2 : ℝ)^q := by positivity
  have hDen : Real.exp (c*(m:ℝ)) ≤ (2 : ℝ)^q := calc
    _ ≤ Real.exp ((q : ℝ) * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      unfold c
      nlinarith only [mul_le_mul_of_nonneg_right hq (Real.log_pos (by norm_num : (1:ℝ)<2)).le]
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hTaylor : (c*(m:ℝ))^4 / 24 ≤ Real.exp (c*(m:ℝ)) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (c*(m:ℝ)) (mul_nonneg hc.le hm'.le) 4
  have hNorm : (m : ℝ)^4 / C = (c*(m:ℝ))^4 / 24 := by
    unfold C
    field_simp [hc.ne']
  have hExpPow : (m : ℝ)^4 ≤ (2 : ℝ)^q * C :=
    (div_le_iff₀ hC).mp (by rw [hNorm]; exact hTaylor.trans hDen)
  change (m : ℝ)^2 / (2 : ℝ)^q ≤ C / (m : ℝ)^2
  apply (div_le_div_iff₀ hp (sq_pos_of_pos hm')).mpr
  calc
    _ = (m : ℝ)^4 := by ring
    _ ≤ _ := by rw [mul_comm]; exact hExpPow

private theorem fair_binomial_quotient_le {m d q s : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hdm : d ≤ m) (hs : s ≤ d) (hdq : d = q+3) {u L : ℝ} (hu : 0 < u) (hL : 0 ≤ L)
    (hLog : L * Real.log 2 = Real.log (m : ℝ)) (hScale : 16 * Real.log 2 ≤ u^2 * L)
    (hΔ : u/4 * Real.sqrt (m:ℝ) * L ≤ (d : ℝ)/2 - (s : ℝ)) :
    (∑ j ∈ range (s+1), (d.choose j : ℝ)) / (2 : ℝ)^q ≤ 8 / (m : ℝ)^2 := by
  let Δ := (d : ℝ)/2 - (s : ℝ)
  have hMp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hDp : 0 < (d : ℝ) := by exact_mod_cast hd
  have hA : 0 ≤ u/4 * Real.sqrt (m:ℝ) * L := by positivity
  have hΔ₀ : 0 ≤ Δ := hA.trans hΔ
  have hb := binomial_cumulative_lower_tail d s hd hs hΔ₀
  have hRate : (u^2/8)*L^2 ≤ 2*Δ^2/(d:ℝ) := by
    apply (le_div_iff₀ hDp).mpr
    calc
      _ ≤ (u^2/8)*L^2*(m:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hdm) (by positivity)
      _ = 2*(u/4 * Real.sqrt (m:ℝ) * L)^2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hMp.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hΔ 2) (by norm_num)
  have hLogRate : 2 * Real.log (m : ℝ) ≤ (u^2/8)*L^2 := by
    have h := mul_le_mul_of_nonneg_right hScale hL
    rw [← hLog]
    nlinarith only [h]
  have hExp : Real.exp (-2*Δ^2/(d:ℝ)) ≤ 1 / (m : ℝ)^2 := calc
    _ ≤ Real.exp (-(2 * Real.log (m : ℝ))) := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_div]
      exact neg_le_neg (hLogRate.trans hRate)
    _ = _ := by rw [Real.exp_neg, show (2:ℝ)=↑(2:ℕ) from rfl, Real.exp_nat_mul, Real.exp_log hMp, one_div]
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^q)).mpr
  calc
    _ ≤ (2 : ℝ)^d * Real.exp (-2*Δ^2/(d:ℝ)) := hb
    _ ≤ (2 : ℝ)^d * (1/(m : ℝ)^2) := mul_le_mul_of_nonneg_left hExp (by positivity)
    _ = _ := by rw [hdq, pow_add]; norm_num; ring

set_option maxHeartbeats 1000000 in
/-- Lemma 7. The directional weight enumerator has sublinear logarithm,
uniformly over the stated range of `ℓ` and with the printed order window. -/
theorem reed_muller_directional_derivative_weight_enumerator_uniform {K u : ℝ}
    (hK : 0 ≤ K) (hu : 0 < u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m₂ : ℕ, 1 ≤ m₂ ∧ ∀ r : ℕ → ℕ,
      (∀ m : ℕ, 1 ≤ m → r m ≤ m ∧ |(r m : ℝ) - (m : ℝ)/2| ≤ K * Real.sqrt (m:ℝ)) →
      ∀ m : ℕ, m₂ ≤ m → ∀ ell : ℕ,
      u * Real.sqrt (m : ℝ) * log2 (m : ℝ) ≤ (ell : ℝ) → ell ≤ r m →
      log2 (rmLowWeightCount m (r m) (2 ^ (m-ell)) : ℝ) ≤ δ * (2 : ℝ)^(m-ell) := by
  let c := Real.log 2 / 4
  let C := 24 / c^4
  let z := max (4*(K+2)/u) (16 * Real.log 2 / u^2)
  let B := max 1 (max ((4*K)^2) (max (Real.exp (z*Real.log 2)) (5*(C+8)/δ)))
  have hLn : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := div_pos hLn (by norm_num)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt B
  have hm₂' : 1 ≤ m₂ := by
    exact_mod_cast (le_max_left 1 (max ((4*K)^2) (max (Real.exp (z*Real.log 2)) (5*(C+8)/δ)))).trans hm₂.le
  refine ⟨m₂, hm₂', fun r hOrd m hm ell hEll hEllr => ?_⟩
  have hBounds : B ≤ (m : ℝ) := hm₂.le.trans (Nat.cast_le.mpr hm)
  simp only [B, max_le_iff] at hBounds
  obtain ⟨hm1, hKlim, hLogLim, hTgt⟩ := hBounds
  have hmPos : 0 < (m : ℝ) := zero_lt_one.trans_le hm1
  have hmNat : 0 < m := by exact_mod_cast hmPos
  have hS₀ : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
  have hS₁ : 1 ≤ Real.sqrt (m : ℝ) := Real.one_le_sqrt.mpr hm1
  have hSK : 4*K ≤ Real.sqrt (m : ℝ) := Real.le_sqrt_of_sq_le hKlim
  have hr := (hOrd m (hm₂'.trans hm)).1
  have hSafe := (abs_le.mp (hOrd m (hm₂'.trans hm)).2).2
  let L := log2 (m : ℝ)
  have hL : z ≤ L := by
    unfold L log2
    apply (le_div_iff₀ hLn).mpr
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hLogLim
  have hL₀ : 0 ≤ L := (show 0 ≤ z from (div_nonneg (by positivity) hu.le).trans (le_max_left _ _)).trans hL
  have hScale : 16 * Real.log 2 ≤ u^2*L := by
    have h := (div_le_iff₀ (sq_pos_of_pos hu)).mp ((le_max_right _ _).trans hL)
    exact h.trans_eq (mul_comm _ _)
  have hLow : 4*(K+2) ≤ u*L := by
    have h := (div_le_iff₀ hu).mp ((le_max_left _ _).trans hL)
    exact h.trans_eq (mul_comm _ _)
  have hMin : 4*(K+2)*Real.sqrt (m:ℝ) ≤ (ell : ℝ) := calc
    _ ≤ (u*L)*Real.sqrt (m:ℝ) := mul_le_mul_of_nonneg_right hLow hS₀
    _ = u*Real.sqrt (m:ℝ)*L := by ring
    _ ≤ _ := hEll
  have hEll₀ : 3 ≤ ell := by
    have h₈ : (8 : ℝ) ≤ (ell : ℝ) := calc
      _ ≤ 4*(K+2) := by linarith
      _ ≤ 4*(K+2)*Real.sqrt (m:ℝ) := le_mul_of_one_le_right (by positivity) hS₁
      _ ≤ _ := hMin
    have h' : (3:ℝ) ≤ (ell:ℝ) := by linarith
    exact_mod_cast h'
  let t := ell-3
  let d := m-t
  let s := r m-t
  let q := m-ell
  have ht : t ≤ m := by dsimp [t]; omega
  have hts : t ≤ r m := by dsimp [t]; omega
  have hq0 : ell ≤ m := hEllr.trans hr
  have hD : d = q+3 := by dsimp [d,q,t]; omega
  have hd : 0 < d := by omega
  have hdm : d ≤ m := Nat.sub_le _ _
  have hs : s ≤ d := Nat.sub_le_sub_right hr t
  have hΔ : u/4*Real.sqrt (m:ℝ)*L ≤ (d : ℝ)/2 - (s : ℝ) := by
    have hTcast : (t:ℝ) = (ell:ℝ)-3 := by dsimp only [t]; rw [Nat.cast_sub hEll₀, Nat.cast_ofNat]
    have hΔEq : (d:ℝ)/2 - (s:ℝ) = ((ell:ℝ)-3)/2 + ((m:ℝ)/2 - (r m:ℝ)) := by
      dsimp only [d,s]
      rw [Nat.cast_sub ht, Nat.cast_sub hts, hTcast]
      ring
    rw [hΔEq]
    change u*Real.sqrt (m:ℝ)*L ≤ (ell:ℝ) at hEll
    nlinarith only [hEll, hMin, hSafe, hS₁]
  have hLogMul : L * Real.log 2 = Real.log (m : ℝ) := div_mul_cancel₀ _ hLn.ne'
  have hBin : (∑ j ∈ range (s+1), (d.choose j : ℝ)) / (2:ℝ)^q ≤ 8/(m:ℝ)^2 :=
    fair_binomial_quotient_le hmNat hd hdm hs hD hu hL₀ hLogMul hScale hΔ
  have hQ : (m:ℝ)/4 ≤ (q:ℝ) := by
    have hSK' := mul_le_mul_of_nonneg_right hSK hS₀
    have hRoot := Real.sq_sqrt hmPos.le
    have hUpper : (ell:ℝ) ≤ (r m:ℝ) := by exact_mod_cast hEllr
    dsimp only [q]
    rw [Nat.cast_sub hq0]
    nlinarith only [hSK', hRoot, hUpper, hSafe]
  have hPoly := polynomial_overhead_le hmNat hQ
  have hDen : 0 < (2 : ℝ)^q := by positivity
  let S := ∑ j ∈ range (s+1), (d.choose j : ℝ)
  have hCount : log2 (rmLowWeightCount m (r m) (2^q) : ℝ) ≤ (4*(m:ℝ)+1)*((m:ℝ)^2 + S) :=
    rm_low_weight_log_le_directional hEll₀ hEllr hr
  change _ ≤ δ * (2 : ℝ)^q
  apply (div_le_iff₀ hDen).mp
  calc
    _ ≤ ((4*(m:ℝ)+1)*((m:ℝ)^2 + S)) / (2:ℝ)^q := div_le_div_of_nonneg_right hCount hDen.le
    _ = (4*(m:ℝ)+1) * ((m:ℝ)^2/(2:ℝ)^q + S/(2:ℝ)^q) := by ring
    _ ≤ (4*(m:ℝ)+1) * (C/(m:ℝ)^2 + 8/(m:ℝ)^2) := mul_le_mul_of_nonneg_left (add_le_add hPoly hBin) (by positivity)
    _ ≤ 5*(m:ℝ) * (C/(m:ℝ)^2 + 8/(m:ℝ)^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 5*(C+8)/(m:ℝ) := by field_simp [hmPos.ne']
    _ ≤ δ := (div_le_iff₀ hmPos).mpr (by
      have h := (div_le_iff₀ hδ).mp hTgt
      simpa only [mul_comm] using h)

/-- Apply the uniform threshold of Lemma 7 to a fixed order sequence. -/
theorem reed_muller_directional_derivative_weight_enumerator (r : ℕ → ℕ) {K u : ℝ}
    (hK : 0 ≤ K) (hu : 0 < u)
    (hOrd : ∀ m : ℕ, 1 ≤ m → r m ≤ m ∧ |(r m : ℝ) - (m : ℝ)/2| ≤ K * Real.sqrt (m:ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m₂ : ℕ, 1 ≤ m₂ ∧ ∀ m : ℕ, m₂ ≤ m → ∀ ell : ℕ,
      u * Real.sqrt (m : ℝ) * log2 (m : ℝ) ≤ (ell : ℝ) → ell ≤ r m →
      log2 (rmLowWeightCount m (r m) (2 ^ (m-ell)) : ℝ) ≤ δ * (2 : ℝ)^(m-ell) := by
  obtain ⟨m₂, hm₂, h⟩ := reed_muller_directional_derivative_weight_enumerator_uniform hK hu hδ
  exact ⟨m₂, hm₂, h r hOrd⟩

run_cmd do
  for result in #[``reed_muller_directional_derivative_weight_enumerator_uniform,
      ``reed_muller_directional_derivative_weight_enumerator] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
