import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The power budget, scalar minimization, and thresholds of the Gaussian MAC converse. -/

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

def a (ρ : ℝ) : ℝ := 1 + ρ
def b (ρ : ℝ) : ℝ := 1 - ρ
def T (ρ p : ℝ) : ℝ := 1 + 2 * a ρ * p
def C (ρ p : ℝ) : ℝ := a ρ * (1 + 2*p)
noncomputable def u (ρ p : ℝ) : ℝ := Real.sqrt (a ρ * C ρ p / b ρ)
noncomputable def tStar (ρ p : ℝ) : ℝ := max 1 (C ρ p / (ρ + u ρ p))
noncomputable def F (ρ p t : ℝ) : ℝ := (a ρ * t / (C ρ p - ρ*t) + b ρ / t) / 2
noncomputable def Φ (ρ p : ℝ) : ℝ :=
  Real.sqrt ((1-ρ)/(1+2*p)) + ρ*(1-ρ)/(2*(1+ρ)*(1+2*p))
noncomputable def uncodedThreshold (ρ : ℝ) : ℝ :=
  (3*ρ - 1 + Real.sqrt ((1+ρ)*(1+5*ρ-4*ρ^2))) / (4*(1-ρ^2))
noncomputable def hybridThreshold (ρ : ℝ) : ℝ := 2 / ((a ρ)^2 * b ρ) - 1/2

private theorem a_pos {ρ : ℝ} (h : 0 < ρ) : 0 < a ρ := by unfold a; positivity
private theorem b_pos {ρ : ℝ} (h : ρ < 1) : 0 < b ρ := by unfold b; linarith
private theorem C_pos {ρ p : ℝ} (h : 0 < ρ) (hp : 0 ≤ p) : 0 < C ρ p := by
  unfold C
  exact mul_pos (a_pos h) (by positivity)
private theorem T_pos {ρ p : ℝ} (h : 0 < ρ) (hp : 0 ≤ p) : 0 < T ρ p := by
  have := a_pos h
  unfold T
  positivity
private theorem u_pos {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p) : 0 < u ρ p :=
  Real.sqrt_pos.2 (div_pos (mul_pos (a_pos h₀) (C_pos h₀ hp)) (b_pos h₁))

theorem C_eq_T_add (ρ p : ℝ) : C ρ p = T ρ p + ρ := by unfold C T a; ring

theorem u_sq {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p) :
    u ρ p ^ 2 = a ρ * C ρ p / b ρ :=
  Real.sq_sqrt (div_nonneg (mul_nonneg (a_pos h₀).le (C_pos h₀ hp).le) (b_pos h₁).le)

private theorem tInterior_pos {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p) :
    0 < C ρ p / (ρ + u ρ p) := div_pos (C_pos h₀ hp) (add_pos h₀ (u_pos h₀ h₁ hp))

private theorem high_coordinate {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p) :
    let t := C ρ p / (ρ+u ρ p)
    C ρ p - ρ*t = u ρ p * t := by
  dsimp only
  field_simp [ne_of_gt (add_pos h₀ (u_pos h₀ h₁ hp))]
  ring

private theorem F_in_coordinate {ρ p t x : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (ht : 0 < t) (hx : 0 < x) (he : C ρ p - ρ*t = x*t) :
    F ρ p t = (b ρ / (2*C ρ p)) * (ρ + x + u ρ p ^ 2 / x) := by
  have hux : a ρ = b ρ / C ρ p * u ρ p ^ 2 := by
    rw [u_sq h₀ h₁ hp]
    field_simp [(b_pos h₁).ne', (C_pos h₀ hp).ne']
  have hcx : C ρ p = (ρ+x)*t := by linarith only [he]
  have ht' : b ρ / t = (b ρ / C ρ p) * (ρ+x) := by
    field_simp [ht.ne', (C_pos h₀ hp).ne']
    rw [hcx]
    ring
  unfold F
  rw [he, ht', hux]
  field_simp [hx.ne', ht.ne', (C_pos h₀ hp).ne']
  ring

private theorem coordinate_le_T {ρ p t : ℝ} (h₀ : 0 < ρ) (hp : 0 ≤ p) (ht : 1 ≤ t) :
    (C ρ p - ρ*t)/t ≤ T ρ p := by
  apply (div_le_iff₀ (by linarith : 0 < t)).mpr
  rw [C_eq_T_add]
  have hmul := mul_nonneg (add_nonneg (T_pos h₀ hp).le h₀.le) (sub_nonneg.mpr ht)
  nlinarith only [hmul]

theorem F_one {ρ p : ℝ} (h₀ : 0 < ρ) (hp : 0 ≤ p) :
    F ρ p 1 = (1 + a ρ * b ρ * p) / T ρ p := by
  have h : C ρ p - ρ = T ρ p := by rw [C_eq_T_add]; ring
  unfold F
  rw [mul_one, mul_one, h, div_one]
  field_simp [(T_pos h₀ hp).ne']
  unfold T a b
  ring

private theorem rootTerm {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p) :
    b ρ*u ρ p/C ρ p = Real.sqrt ((1-ρ)/(1+2*p)) := by
  have hpos := div_nonneg (mul_nonneg (b_pos h₁).le (u_pos h₀ h₁ hp).le) (C_pos h₀ hp).le
  have hsq : (b ρ*u ρ p/C ρ p)^2 = (1-ρ)/(1+2*p) := by
    rw [div_pow, mul_pow, u_sq h₀ h₁ hp]
    have hden : 0 < 1+2*p := by positivity
    field_simp [(b_pos h₁).ne', (C_pos h₀ hp).ne', hden.ne']
    unfold C b
    ring
  rw [← hsq, Real.sqrt_sq hpos]

/-- Evaluation at the unconstrained minimizer, including the exact high-SNR formula. -/
theorem F_interior {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p) :
    F ρ p (C ρ p / (ρ+u ρ p)) = Φ ρ p := by
  have h := F_in_coordinate h₀ h₁ hp (tInterior_pos h₀ h₁ hp) (u_pos h₀ h₁ hp)
    (high_coordinate h₀ h₁ hp)
  rw [h, show u ρ p ^ 2 / u ρ p = u ρ p by field_simp [(u_pos h₀ h₁ hp).ne']]
  unfold Φ
  rw [← rootTerm h₀ h₁ hp]
  have he : ρ*(1-ρ)/(2*(1+ρ)*(1+2*p)) = ρ*b ρ/(2*C ρ p) := by
    unfold b C a
    ring
  rw [he]
  field_simp [(C_pos h₀ hp).ne']
  ring

/-- Step 5 of Theorem 1: the minimum on the entire feasible interval is attained
at the manuscript's clamped critical point. -/
theorem outer_minimization {ρ p t : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (ht : 1 ≤ t) (hd : 0 < C ρ p - ρ*t) : F ρ p (tStar ρ p) ≤ F ρ p t := by
  have ht₀ : 0 < t := by linarith
  let x := (C ρ p - ρ*t)/t
  have hx : 0 < x := div_pos hd ht₀
  have hx' : C ρ p - ρ*t = x*t := by dsimp [x]; field_simp
  have htval := F_in_coordinate h₀ h₁ hp ht₀ hx hx'
  have hmul := div_nonneg (b_pos h₁).le (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (C_pos h₀ hp).le)
  have hsum : 0 < ρ + u ρ p := add_pos h₀ (u_pos h₀ h₁ hp)
  by_cases hc : C ρ p / (ρ+u ρ p) ≤ 1
  · rw [tStar, max_eq_left hc, htval]
    have htu : T ρ p ≤ u ρ p := by
      have hh := (div_le_iff₀ hsum).mp hc
      rw [C_eq_T_add] at hh
      linarith
    have hT := T_pos h₀ hp
    have hxt : x ≤ T ρ p := coordinate_le_T h₀ hp ht
    have hcoord : C ρ p - ρ*1 = T ρ p * 1 := by rw [C_eq_T_add]; ring
    rw [F_in_coordinate h₀ h₁ hp (by norm_num) hT hcoord]
    apply mul_le_mul_of_nonneg_left _ hmul
    have hfac : 0 ≤ u ρ p^2 - T ρ p*x := by
      have h₁' := mul_le_mul_of_nonneg_left hxt hT.le
      have h₂' := pow_le_pow_left₀ hT.le htu 2
      nlinarith only [h₁', h₂']
    have hprod := mul_nonneg (sub_nonneg.mpr hxt) hfac
    have hidentity : (x + u ρ p^2/x - (T ρ p + u ρ p^2/T ρ p)) * (x*T ρ p) =
        (T ρ p - x)*(u ρ p^2 - T ρ p*x) := by
      field_simp [hx.ne', hT.ne']
      ring
    have hdiff : 0 ≤ x + u ρ p^2/x - (T ρ p + u ρ p^2/T ρ p) :=
      nonneg_of_mul_nonneg_left (hidentity.symm ▸ hprod) (mul_pos hx hT)
    linarith only [hdiff]
  · have hh : 1 < C ρ p / (ρ+u ρ p) := lt_of_not_ge hc
    rw [tStar, max_eq_right hh.le, htval,
      F_in_coordinate h₀ h₁ hp (tInterior_pos h₀ h₁ hp) (u_pos h₀ h₁ hp)
        (high_coordinate h₀ h₁ hp)]
    apply mul_le_mul_of_nonneg_left _ hmul
    have hux : u ρ p^2 / u ρ p = u ρ p := by field_simp [(u_pos h₀ h₁ hp).ne']
    rw [hux]
    have hdif : 0 ≤ x + u ρ p^2/x - 2*u ρ p := by
      have hidentity : (x + u ρ p^2/x - 2*u ρ p)*x = (x-u ρ p)^2 := by
        field_simp [hx.ne']
        ring
      exact nonneg_of_mul_nonneg_left (hidentity.symm ▸ sq_nonneg _) hx
    linarith only [hdif]

/-- The piecewise value in Theorem 1. -/
theorem outer_value {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p) :
    F ρ p (tStar ρ p) =
      if T ρ p^2 ≤ a ρ*C ρ p/b ρ then (1+a ρ*b ρ*p)/T ρ p else Φ ρ p := by
  have hsum := add_pos h₀ (u_pos h₀ h₁ hp)
  have he : C ρ p / (ρ+u ρ p) ≤ 1 ↔ T ρ p^2 ≤ a ρ*C ρ p/b ρ := by
    rw [div_le_iff₀ hsum, one_mul, ← u_sq h₀ h₁ hp, C_eq_T_add]
    have hh : T ρ p + ρ ≤ ρ+u ρ p ↔ T ρ p ≤ u ρ p := by
      constructor <;> intro h <;> linarith
    rw [hh, pow_le_pow_iff_left₀ (T_pos h₀ hp).le (u_pos h₀ h₁ hp).le (by norm_num)]
  by_cases hcase : T ρ p^2 ≤ a ρ*C ρ p/b ρ
  · rw [ite_eq_left hcase, tStar, max_eq_left (he.mpr hcase), F_one h₀ hp]
  · rw [ite_eq_right hcase, tStar, max_eq_right (lt_of_not_ge (mt he.mp hcase)).le, F_interior h₀ h₁ hp]

/-- The correlation and contraction inequalities in Steps 1–2 yield the channel
power budget `H + ρ J ≤ C`. `mW` and `mA` are squared conditional-mean norms. -/
theorem power_budget {ρ p P₁ P₂ c₁₂ mW mA H J : ℝ} (hρ : 0 < ρ)
    (h₁ : P₁ ≤ p) (h₂ : P₂ ≤ p) (hc : 4*c₁₂ ≤ mW)
    (hcontract : mW ≤ (2*ρ/a ρ)*mA) (hH : H = 1+P₁+P₂+2*c₁₂) (hJ : J = H-mA) :
    H+ρ*J ≤ C ρ p := by
  have ha := a_pos hρ
  have hcm := mul_le_mul_of_nonneg_left (hc.trans hcontract) ha.le
  have hh : a ρ * ((2*ρ/a ρ)*mA) = 2*ρ*mA := by field_simp [ha.ne']
  rw [hh] at hcm
  have hp := mul_le_mul_of_nonneg_left (show P₁+P₂ ≤ 2*p by linarith) ha.le
  rw [hJ, hH]
  unfold C a at *
  nlinarith only [hcm, hp]

/-- The exact numerical conclusion of Theorem 1 from its budget, both entropy
bounds in multiplicative form, and the squared-error comparison. -/
theorem distortion_ge_outerValue {ρ p H J dA dB D : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (hp : 0 ≤ p) (hH : 1 ≤ H) (hdB : 0 < dB) (hdBmax : dB ≤ b ρ)
    (hbudget : H+ρ*J ≤ C ρ p) (hAB : a ρ*b ρ ≤ (dA*dB)*H)
    (hB : b ρ ≤ dB*J) (hD : (dA+dB)/2 ≤ D) : F ρ p (tStar ρ p) ≤ D := by
  let t := b ρ/dB
  have ht : 1 ≤ t := (one_le_div hdB).mpr hdBmax
  have htJ : t ≤ J := (div_le_iff₀ hdB).mpr (by linarith only [hB])
  have hcap : H ≤ C ρ p - ρ*t := by linarith only [hbudget, mul_le_mul_of_nonneg_left htJ h₀.le]
  have hpos : 0 < C ρ p - ρ*t := by linarith only [hcap, hH]
  have hH₀ : 0 < H := by linarith
  have ht₀ : 0 < t := by linarith
  have ha : a ρ*t/H ≤ dA := by
    apply (div_le_iff₀ hH₀).mpr
    dsimp [t]
    rw [← mul_div_assoc, div_le_iff₀ hdB]
    nlinarith only [hAB]
  have ha' := (div_le_div_of_nonneg_left (mul_nonneg (a_pos h₀).le ht₀.le) hH₀ hcap).trans ha
  have hb' : b ρ/t = dB := by dsimp [t]; field_simp [(b_pos h₁).ne', hdB.ne']
  refine (outer_minimization h₀ h₁ hp ht hpos).trans ?_
  unfold F
  rw [hb']
  linarith only [ha', hD]

/-- The quadratic condition for the low-power branch, with both the closed and
open comparisons at the manuscript's uncoded threshold. -/
theorem uncoded_branch_threshold {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p) :
    (T ρ p^2 ≤ a ρ*C ρ p/b ρ ↔ p ≤ uncodedThreshold ρ) ∧
      (T ρ p^2 < a ρ*C ρ p/b ρ ↔ p < uncodedThreshold ρ) := by
  let δ := (1+ρ)*(1+5*ρ-4*ρ^2)
  let s := Real.sqrt δ
  let x := 4*a ρ*b ρ*p+1-3*ρ
  have hab := mul_pos (a_pos h₀) (b_pos h₁)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hρsq : ρ^2 ≤ ρ := by nlinarith only [mul_nonneg h₀.le (sub_nonneg.mpr h₁.le)]
  have hδ : 0 < δ := mul_pos (a_pos h₀) (by nlinarith only [hρsq, h₀])
  have hss : s^2 = δ := Real.sq_sqrt hδ.le
  have hq : (1-3*ρ)^2 < s^2 := by
    rw [hss]
    have he : δ - (1-3*ρ)^2 = 4*b ρ*(a ρ^2-b ρ) := by dsimp [δ, a, b]; ring
    have hpos : 0 < a ρ^2 - b ρ := by unfold a b; nlinarith only [h₀, sq_nonneg ρ]
    exact sub_pos.mp (he.symm ▸ mul_pos (mul_pos (by norm_num) (b_pos h₁)) hpos)
  have hx : 0 < x+s := by
    have hh := (abs_lt.mp (by simpa only [abs_of_nonneg hs] using sq_lt_sq.mp hq)).1
    have hpos := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (4 : ℝ)) hab.le) hp
    dsimp [x]
    nlinarith only [hh, hpos]
  have he : (x-s)*(x+s) = 4*b ρ*(b ρ*T ρ p^2-a ρ*C ρ p) := by
    rw [show (x-s)*(x+s) = x^2-s^2 by ring, hss]
    dsimp [x, δ, T, C, a, b]
    ring
  have hone : 1-ρ^2 = a ρ*b ρ := by unfold a b; ring
  have hden : 0 < 4*(1-ρ^2) := by rw [hone]; positivity
  constructor
  · calc
      T ρ p^2 ≤ a ρ*C ρ p/b ρ ↔ b ρ*T ρ p^2-a ρ*C ρ p ≤ 0 := by
        rw [le_div_iff₀ (b_pos h₁), mul_comm (T ρ p^2), sub_nonpos]
      _ ↔ (x-s)*(x+s) ≤ 0 := by
        rw [he]
        conv_rhs => rw [← mul_zero (4*b ρ)]
        exact (mul_le_mul_iff_of_pos_left (mul_pos (by norm_num) (b_pos h₁))).symm
      _ ↔ x - s ≤ 0 := by
        conv_lhs => rw [← zero_mul (x+s)]
        exact mul_le_mul_iff_of_pos_right hx
      _ ↔ p ≤ uncodedThreshold ρ := by
        rw [sub_nonpos, uncodedThreshold, le_div_iff₀ hden, hone]
        dsimp [x, s, δ]
        constructor <;> intro h <;> nlinarith only [h]
  · calc
      T ρ p^2 < a ρ*C ρ p/b ρ ↔ b ρ*T ρ p^2-a ρ*C ρ p < 0 := by
        rw [lt_div_iff₀ (b_pos h₁), mul_comm (T ρ p^2), sub_neg]
      _ ↔ (x-s)*(x+s) < 0 := by
        rw [he]
        conv_rhs => rw [← mul_zero (4*b ρ)]
        exact (mul_lt_mul_iff_of_pos_left (mul_pos (by norm_num) (b_pos h₁))).symm
      _ ↔ x - s < 0 := by
        conv_lhs => rw [← zero_mul (x+s)]
        exact mul_lt_mul_iff_of_pos_right hx
      _ ↔ p < uncodedThreshold ρ := by
        rw [sub_neg, uncodedThreshold, lt_div_iff₀ hden, hone]
        dsimp [x, s, δ]
        constructor <;> intro h <;> nlinarith only [h]

/-- The extension of the uncoded threshold over the Lapidoth--Tinguely threshold
in Corollary 1. -/
theorem uncodedThreshold_gt {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) :
    ρ/(1-ρ^2) < uncodedThreshold ρ := by
  let p := ρ/(a ρ*b ρ)
  have ha := a_pos h₀
  have hb := b_pos h₁
  have hp : 0 ≤ p := div_nonneg h₀.le (mul_nonneg ha.le hb.le)
  have hT : T ρ p = a ρ/b ρ := by
    dsimp [T, p]
    field_simp [ha.ne', hb.ne']
    unfold a b
    ring
  have hex : a ρ*C ρ p/b ρ - T ρ p^2 = a ρ*ρ/b ρ := by
    rw [C_eq_T_add, hT]
    ring
  have hg : T ρ p^2 < a ρ*C ρ p/b ρ := sub_pos.mp (hex.symm ▸ div_pos (mul_pos ha h₀) hb)
  have hp' : p = ρ/(1-ρ^2) := by dsimp [p, a, b]; ring
  rw [← hp']
  exact (uncoded_branch_threshold h₀ h₁ hp).2.mp hg

/-- The high-power threshold in Theorem 2 is equivalent to `b u ≥ 2`, including
its boundary. -/
theorem hybrid_branch_threshold {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p) :
    (hybridThreshold ρ ≤ p ↔ 2 ≤ b ρ*u ρ p) ∧
      (hybridThreshold ρ < p ↔ 2 < b ρ*u ρ p) := by
  have hden : 0 < a ρ^2*b ρ := mul_pos (pow_pos (a_pos h₀) _) (b_pos h₁)
  have hub : 0 ≤ b ρ*u ρ p := mul_nonneg (b_pos h₁).le (u_pos h₀ h₁ hp).le
  have he : (b ρ*u ρ p)^2 = (a ρ^2*b ρ)*(1+2*p) := by
    rw [mul_pow, u_sq h₀ h₁ hp]
    field_simp [(b_pos h₁).ne']
    unfold C
    ring
  constructor
  · rw [← sq_le_sq₀ (by norm_num : 0 ≤ (2 : ℝ)) hub, he, hybridThreshold,
      sub_le_iff_le_add, div_le_iff₀ hden]
    constructor <;> intro h <;> nlinarith only [h]
  · rw [← sq_lt_sq₀ (by norm_num : 0 ≤ (2 : ℝ)) hub, he, hybridThreshold,
      sub_lt_iff_lt_add, div_lt_iff₀ hden]
    constructor <;> intro h <;> nlinarith only [h]

private theorem threshold_denominator_lt_four {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) :
    a ρ^2*b ρ < 4 := by
  have ha := a_pos h₀
  have ha₂ : a ρ < 2 := by unfold a; linarith
  have hb₁ : b ρ < 1 := by unfold b; linarith
  have h := mul_lt_mul_of_pos_left hb₁ (pow_pos ha 2)
  have hh : a ρ^2 < (2 : ℝ)^2 := (sq_lt_sq₀ ha.le (by norm_num)).mpr ha₂
  exact (show a ρ^2*b ρ < a ρ^2 by simpa only [mul_one] using h).trans (by norm_num at hh ⊢; exact hh)

theorem hybridThreshold_pos {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) : 0 < hybridThreshold ρ := by
  unfold hybridThreshold
  have hd := mul_pos (pow_pos (a_pos h₀) 2) (b_pos h₁)
  apply sub_pos.mpr
  rw [lt_div_iff₀ hd]
  linarith only [threshold_denominator_lt_four h₀ h₁]

/-- The region `b u > 2` in Lemma 3 supplies positive power and exactly the
strict hybrid-threshold hypothesis used in the algebraic calculations. -/
theorem hybrid_hypotheses_of_bu_gt_two {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (h : 2 < b ρ*u ρ p) : 0 < p ∧ hybridThreshold ρ < p := by
  have hb := b_pos h₁
  have hu : 0 < u ρ p := (mul_pos_iff_of_pos_left hb).mp (lt_trans (by norm_num) h)
  have harg : 0 < a ρ*C ρ p/b ρ := Real.sqrt_pos.mp hu
  have hs : (b ρ*u ρ p)^2 = (a ρ^2*b ρ)*(1+2*p) := by
    rw [mul_pow, show u ρ p^2 = a ρ*C ρ p/b ρ from Real.sq_sqrt harg.le]
    field_simp [hb.ne']
    unfold C
    ring
  have hh : (2 : ℝ)^2 < (a ρ^2*b ρ)*(1+2*p) := by
    rw [← hs]
    exact (sq_lt_sq₀ (by norm_num) (mul_pos hb hu).le).mpr h
  have hden := mul_pos (pow_pos (a_pos h₀) 2) hb
  have hp : 0 < p := by
    by_contra! hn
    have hn' := mul_nonpos_of_nonneg_of_nonpos hden.le hn
    nlinarith only [hh, threshold_denominator_lt_four h₀ h₁, hn']
  exact ⟨hp,(hybrid_branch_threshold h₀ h₁ hp.le).2.mpr h⟩

/-- The high-power condition puts the minimizer strictly above one, even at the
threshold. The value is the expression in Theorem 2. -/
theorem outer_value_high {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ ≤ p) :
    1 < tStar ρ p ∧ F ρ p (tStar ρ p) = Φ ρ p := by
  have hub := (hybrid_branch_threshold h₀ h₁ hp).1.mp hh
  have hu := u_pos h₀ h₁ hp
  have ha := a_pos h₀
  have hb := b_pos h₁
  have hr : 0 < 2-a ρ*ρ := by
    unfold a
    nlinarith only [h₀, h₁, mul_pos h₀ (sub_pos.mpr h₁)]
  have hs : 0 < b ρ*u ρ p^2-a ρ*u ρ p-a ρ*ρ := by
    have he : b ρ*u ρ p^2-a ρ*u ρ p-a ρ*ρ =
        (b ρ*u ρ p-2)*(u ρ p+1)+(2-a ρ*ρ) := by unfold a b; ring
    rw [he]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hub) (by positivity)) hr
  have he : a ρ * C ρ p = b ρ*u ρ p^2 := by
    rw [u_sq h₀ h₁ hp]
    field_simp [hb.ne']
  have hmul : a ρ*(ρ+u ρ p) < a ρ*C ρ p := by rw [he]; nlinarith only [hs]
  have hlt := (mul_lt_mul_iff_of_pos_left ha).mp hmul
  have ht : 1 < C ρ p / (ρ+u ρ p) := (one_lt_div (add_pos h₀ hu)).mpr hlt
  rw [tStar, max_eq_right ht.le]
  exact ⟨ht, F_interior h₀ h₁ hp⟩

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
