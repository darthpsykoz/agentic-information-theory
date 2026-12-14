import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The normalized scalar argument and deficit in the sharp reverse EPI proof. -/

open Set Real

namespace InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

private theorem log_pade_lower {z : ℝ} (hz : 1 ≤ z) :
    2 * (z - 1) / (z + 1) ≤ Real.log z := by
  let f (t : ℝ) := Real.log t - 2 * (t - 1) / (t + 1)
  have hder (t : ℝ) (ht : 1 ≤ t) :
      HasDerivAt f ((t - 1) ^ 2 / (t * (t + 1) ^ 2)) t := by
    have ht0 : t ≠ 0 := by linarith
    have ht1 : t + 1 ≠ 0 := by linarith
    have hn : HasDerivAt (fun u : ℝ => 2 * (u - 1)) 2 t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2
    have hd := (hasDerivAt_id t).add_const 1
    convert (Real.hasDerivAt_log ht0).sub (hn.div hd ht1) using 1
    · rfl
    · simp only [id_eq]
      field_simp [ht0, ht1]
      ring
  have hm : MonotoneOn f (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun t ht =>
      (hder t ht).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht
      exact (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 1 ≤ t := interior_subset ht
      rw [(hder t ht').deriv]
      positivity
  have hh := hm (show (1 : ℝ) ∈ Ici 1 from Set.mem_Ici.mpr le_rfl) (show z ∈ Ici 1 from hz) hz
  simpa [f, sub_nonneg] using hh

private theorem scale_pos {r : ℝ} (hr : 1 ≤ r) : 0 < laplaceScale r := by
  unfold laplaceScale
  linarith

private theorem scale_ge_one {r : ℝ} (hr : 1 ≤ r) : 1 ≤ laplaceScale r := by
  unfold laplaceScale
  linarith

private theorem deficit_factor_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ certificateCutoff) :
    0 < collisionFactor x ∧ collisionFactor x ≤ 1 ∧ 0 < correctedCollision x := by
  have hcut : x ≤ (27 / 100 : ℝ) := hx1
  have hxSq : x ^ 2 ≤ (27 / 100 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hx0 hcut 2
  have hd : 0 < collisionFactor x := by unfold collisionFactor; linarith
  refine ⟨hd, ?_, mul_pos (by linarith) hd⟩
  unfold collisionFactor
  nlinarith [sq_nonneg x]

/-- The scalar function `Ψ` from the deficit proof. -/
noncomputable def psi (r x s : ℝ) : ℝ :=
  let L := laplaceScale r
  1 + Real.log ((s ^ 2 + 1) / (2 * L ^ 2)) -
    (r + (1 - L ^ 2) * ((1 - x) / (s + (1 - x)))) / L

/-- The tangent entropy upper bound after using the hazard-rate inequalities. -/
noncomputable def tangentEntropyBound (r x s : ℝ) : ℝ :=
  let L := laplaceScale r
  Real.log (2 * L) + 1 / 2 +
    (r + (1 - L ^ 2) * ((1 - x) / (s + (1 - x)))) / (2 * L)

/-- The ratio when the input entropy scales are `s` and `b`. -/
noncomputable def entropyRatio (h s b : ℝ) : ℝ :=
  Real.exp (2 * h - 2) / (s ^ 2 + b ^ 2)

private theorem entropyRatio_pos {h s b : ℝ} (hs : 0 < s) :
    0 < entropyRatio h s b := by
  have hh : 0 < s ^ 2 + b ^ 2 := add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg b)
  unfold entropyRatio
  positivity

private theorem psi_increment {r x s t : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 9 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ht : 1 ≤ t) (hst : t ≤ s) :
    psi r x t + (671 / 816) * Real.log (s / t) ≤ psi r x s := by
  let L := laplaceScale r
  let z := 1 - x
  have hL : 0 < L := scale_pos hr
  have hL1 : 1 ≤ L := scale_ge_one hr
  have hLmax : L ≤ 17 / 12 := by dsimp [L, laplaceScale]; linarith
  have hz0 : 0 ≤ z := by dsimp [z]; linarith
  have hz1 : z ≤ 1 := by dsimp [z]; linarith
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := ht0.trans_le hst
  have hc0 : 0 ≤ (L ^ 2 - 1) / L := div_nonneg (by nlinarith) hL.le
  have hst1 : 1 ≤ s / t := (le_div_iff₀ ht0).mpr (by simpa using hst)
  have hlog0 : 0 ≤ Real.log (s / t) := Real.log_nonneg hst1
  have hlogs : Real.log (s / t) ≤ Real.log (s ^ 2 + 1) - Real.log (t ^ 2 + 1) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    apply (div_le_div_iff₀ ht0 (by positivity : 0 < t ^ 2 + 1)).mpr
    have hprod : 0 ≤ (s - t) * (s * t - 1) := mul_nonneg (sub_nonneg.mpr hst) (by
      nlinarith [mul_nonneg (show 0 ≤ s - 1 by linarith) (show 0 ≤ t - 1 by linarith)])
    nlinarith only [hprod]
  have hlog2 : 2 * (s - t) / (s + t) ≤ Real.log (s / t) := by
    have hp := log_pade_lower hst1
    convert hp using 1
    field_simp
  have htz : 0 < t + z := by positivity
  have hsz : 0 < s + z := by positivity
  have hstpos : 0 < s + t := by positivity
  have hrat : z / (t + z) - z / (s + z) ≤ Real.log (s / t) / 4 := calc
    _ = z * (s - t) / ((t + z) * (s + z)) := by
      field_simp [htz.ne', hsz.ne']
      ring
    _ ≤ (s - t) / (2 * (s + t)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hprod : 0 ≤ (s - t) * ((s - z) * (t - z)) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      nlinarith only [hprod]
    _ ≤ _ := by
      rw [show (s - t) / (2 * (s + t)) = (2 * (s - t) / (s + t)) / 4 by
        field_simp [hstpos.ne']
        ring]
      linarith
  have hcoef : ((L ^ 2 - 1) / L) / 4 ≤ 145 / 816 := by
    have hpoly : L ^ 2 - 1 ≤ (145 / 204) * L := by
      have hp : 0 ≤ (17 / 12 - L) * (L + 12 / 17) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith only [hp]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4), div_le_iff₀ hL]
    linarith
  have hcorr : (L ^ 2 - 1) / L * (z / (t + z) - z / (s + z)) ≤
      (145 / 816) * Real.log (s / t) := calc
    _ ≤ (L ^ 2 - 1) / L * (Real.log (s / t) / 4) :=
      mul_le_mul_of_nonneg_left hrat hc0
    _ = ((L ^ 2 - 1) / L / 4) * Real.log (s / t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hlog0
  change 1 + Real.log ((t ^ 2 + 1) / (2 * L ^ 2)) - (r + (1 - L ^ 2) * (z / (t + z))) / L +
    (671 / 816) * Real.log (s / t) ≤
      1 + Real.log ((s ^ 2 + 1) / (2 * L ^ 2)) - (r + (1 - L ^ 2) * (z / (s + z))) / L
  rw [Real.log_div (x := t ^ 2 + 1) (y := 2 * L ^ 2) (by positivity) (by positivity),
    Real.log_div (x := s ^ 2 + 1) (y := 2 * L ^ 2) (by positivity) (by positivity)]
  linarith [show (L ^ 2 - 1) / L * (z / (t + z) - z / (s + z)) =
      ((r + (1 - L ^ 2) * (z / (s + z))) / L -
        (r + (1 - L ^ 2) * (z / (t + z))) / L) by ring]

private theorem psi_lower_at_base {r x : ℝ} (hr : 1 ≤ r) (hx0 : 0 ≤ x)
    (hx1 : x ≤ certificateCutoff) :
    scalarPolynomial (r - 1) x /
        ((numeratorA r x + numeratorB r x) * laplaceScale r * (r + correctedCollision x)) ≤
      psi r x (r / collisionFactor x) := by
  let L := laplaceScale r
  let d := collisionFactor x
  let c := correctedCollision x
  let A := numeratorA r x
  let B := numeratorB r x
  have hL : 0 < L := scale_pos hr
  have hL1 : 1 ≤ L := scale_ge_one hr
  have hr0 : 0 < r := by linarith
  obtain ⟨hd, hd1, hc⟩ := deficit_factor_bounds hx0 hx1
  have hd0 : 0 < d := hd
  have hc' : 0 < c := hc
  have hrc : 0 < r + c := by positivity
  have hxlt : 0 < 1 - x := by dsimp [certificateCutoff] at hx1; linarith
  have hA : 0 < A := by dsimp [A, numeratorA]; positivity
  have hB : 0 < B := by dsimp [B, numeratorB]; positivity
  have hAB : B ≤ A := by
    have hLL : 0 ≤ 2 * L ^ 2 - 1 := by nlinarith
    have hLL' : 2 * L ^ 2 - 1 ≤ r ^ 2 := by
      have h := mul_nonneg (show 0 ≤ 7 * r - 1 by linarith) (sub_nonneg.mpr hr)
      dsimp [L, laplaceScale]
      nlinarith only [h]
    have hd2 : d ^ 2 ≤ 1 := by nlinarith
    have ht := (mul_le_mul_of_nonneg_left hd2 hLL).trans (by simpa using hLL')
    change 2 * L ^ 2 * d ^ 2 ≤ r ^ 2 + d ^ 2
    nlinarith only [ht]
  have hp := log_pade_lower ((le_div_iff₀ hB).mpr (by simpa using hAB))
  have he1 : ((r / d) ^ 2 + 1) / (2 * L ^ 2) = A / B := by
    dsimp [A, B, numeratorA, numeratorB, d, L]
    field_simp
  have he2 : (1 - x) / (r / d + (1 - x)) = c / (r + c) := by
    change (1 - x) / (r / d + (1 - x)) = (1 - x) * d / (r + (1 - x) * d)
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    field_simp [hd0.ne']
  have heP : scalarPolynomial (r - 1) x = (3 * A - B) * L * (r + c) -
      (A + B) * (r * (r + c) + (1 - L ^ 2) * c) := by
    unfold scalarPolynomial
    rw [show 1 + (r - 1) = r by ring]
  change scalarPolynomial (r - 1) x / ((A + B) * L * (r + c)) ≤
    1 + Real.log (((r / d) ^ 2 + 1) / (2 * L ^ 2)) -
      (r + (1 - L ^ 2) * ((1 - x) / (r / d + (1 - x)))) / L
  rw [he1, he2, heP]
  have hApB : 0 < A + B := by positivity
  have hab : 2 * (A / B - 1) / (A / B + 1) = 2 * (A - B) / (A + B) := by
    apply (div_eq_div_iff (by positivity) hApB.ne').mpr
    field_simp [hB.ne']
  calc
    _ = 1 + 2 * (A - B) / (A + B) -
        (r + (1 - L ^ 2) * (c / (r + c))) / L := by
      field_simp [hL.ne', hrc.ne', hApB.ne']
      ring
    _ ≤ _ := by linarith

/-- The explicit deficit inequality used in the near-equality proof. -/
theorem normalized_deficit_lower_bound {r x s b h : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 9 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ certificateCutoff)
    (hs : r / collisionFactor x ≤ s) (hb : 1 ≤ b) (hh : h ≤ tangentEntropyBound r x s) :
    Real.log ((s ^ 2 + b ^ 2) / (s ^ 2 + 1)) +
          (671 / 816) * Real.log (s * collisionFactor x / r) +
        scalarPolynomial (r - 1) x /
          ((numeratorA r x + numeratorB r x) * laplaceScale r * (r + correctedCollision x)) ≤
      -Real.log (entropyRatio h s b / 2) := by
  let L := laplaceScale r
  have hL := scale_pos hr
  have hr0 : 0 < r := by linarith
  obtain ⟨hd, hd1, hc⟩ := deficit_factor_bounds hx0 hx1
  have hx' : x ≤ 1 := by dsimp [certificateCutoff] at hx1; linarith
  have ht : 1 ≤ r / collisionFactor x :=
    (le_div_iff₀ hd).mpr (by simpa using hd1.trans hr)
  have hs0 : 0 < s := by linarith
  have hsb : 0 < s ^ 2 + b ^ 2 := add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg b)
  have hm := psi_increment hr hr' hx0 hx' ht hs
  have hp := psi_lower_at_base hr hx0 hx1
  rw [div_div_eq_mul_div] at hm
  suffices he : Real.log ((s ^ 2 + b ^ 2) / (s ^ 2 + 1)) + psi r x s ≤
      -Real.log (entropyRatio h s b / 2) by linarith
  dsimp only [psi, entropyRatio] at ⊢
  dsimp only [tangentEntropyBound] at hh
  rw [Real.log_div hsb.ne' (by positivity),
    Real.log_div (by positivity : s ^ 2 + 1 ≠ 0) (by positivity),
    Real.log_div (by positivity) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_div (Real.exp_ne_zero _) hsb.ne', Real.log_exp]
  have hlog : Real.log (2 * laplaceScale r ^ 2) =
      2 * Real.log (2 * laplaceScale r) - Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) hL.ne']
    ring
  rw [hlog]
  have hc' : 2 * ((r + (1 - laplaceScale r ^ 2) * ((1 - x) / (s + (1 - x)))) /
      (2 * laplaceScale r)) =
        (r + (1 - laplaceScale r ^ 2) * ((1 - x) / (s + (1 - x)))) / laplaceScale r := by
    field_simp [hL.ne']
  linarith

/-- The sum's Gini upper bound after using the single-crossing inequality. -/
noncomputable def giniSumCeiling (r : ℝ) : ℝ := (r ^ 2 + r + 1) / (r + 1)

private theorem giniSumCeiling_pos {r : ℝ} (hr : 1 ≤ r) : 0 < giniSumCeiling r := by
  have hr0 : 0 < r := by linarith
  unfold giniSumCeiling
  positivity

private theorem giniSumCeiling_sq_bound {r : ℝ} (hr : 9 / 4 ≤ r) :
    giniSumCeiling r ^ 2 / (r ^ 2 + 1) ≤ 17689 / 16393 := by
  let u := r - 9 / 4
  have hu : 0 ≤ u := sub_nonneg.mpr hr
  have hr0 : 0 < r := by linarith
  have hp : 0 ≤ 1296 * u ^ 4 + 14256 * u ^ 3 + 43061 * u ^ 2 + (77805 / 2) * u := by
    positivity
  have he : 1296 * (r + 1) ^ 2 * (r ^ 2 + 1) - 16393 * r ^ 2 =
      1296 * u ^ 4 + 14256 * u ^ 3 + 43061 * u ^ 2 + (77805 / 2) * u := by
    dsimp [u]
    ring
  have he' : 16393 * (r ^ 2 + r + 1) ^ 2 ≤ 17689 * ((r + 1) ^ 2 * (r ^ 2 + 1)) := by
    nlinarith only [he, hp]
  unfold giniSumCeiling
  rw [div_pow, div_div]
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16393)).mpr
  simpa [mul_comm] using he'

private theorem ratio_lt_of_large_gini {r s b h : ℝ} (hr : 9 / 4 ≤ r) (hs : r ≤ s)
    (hb : 1 ≤ b) (hh : h ≤ 2 + Real.log (giniSumCeiling r / 2)) :
    entropyRatio h s b < 499 / 250 := by
  have hr' : 1 ≤ r := by linarith
  have hg := giniSumCeiling_pos hr'
  have hsc : r ^ 2 + 1 ≤ s ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (s-r), mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.mpr hs)]
  have hexp : Real.exp (2 * h - 2) ≤ (Real.exp 1) ^ 2 * (giniSumCeiling r / 2) ^ 2 := calc
    _ ≤ Real.exp (2 * (2 + Real.log (giniSumCeiling r / 2)) - 2) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = _ := by
      rw [show 2 * (2 + Real.log (giniSumCeiling r / 2)) - 2 =
        (1 + Real.log (giniSumCeiling r / 2)) + (1 + Real.log (giniSumCeiling r / 2)) by ring]
      simp only [Real.exp_add, Real.exp_log (by positivity : 0 < giniSumCeiling r / 2)]
      ring
  have he : Real.exp 1 < 68 / 25 := Real.exp_one_lt_d9.trans (by norm_num)
  calc
    entropyRatio h s b ≤ ((Real.exp 1) ^ 2 * (giniSumCeiling r / 2) ^ 2) / (s ^ 2 + b ^ 2) :=
      div_le_div_of_nonneg_right hexp (by positivity)
    _ ≤ _ / (r ^ 2 + 1) := div_le_div_of_nonneg_left (by positivity) (by positivity) hsc
    _ = ((Real.exp 1) ^ 2 / 4) * (giniSumCeiling r ^ 2 / (r ^ 2 + 1)) := by ring
    _ ≤ ((Real.exp 1) ^ 2 / 4) * (17689 / 16393) :=
      mul_le_mul_of_nonneg_left (giniSumCeiling_sq_bound hr) (by positivity)
    _ < ((68 / 25 : ℝ) ^ 2 / 4) * (17689 / 16393) := by
      have he' : Real.exp 1 ^ 2 < (68 / 25 : ℝ) ^ 2 := by
        nlinarith [Real.exp_pos 1, mul_pos (sub_pos.mpr he) (by positivity : 0 < 68 / 25 + Real.exp 1)]
      linarith
    _ < 499 / 250 := by norm_num

private theorem ratio_lt_of_mode_bound {r s b h : ℝ} (hr : 1 ≤ r) (hs : r ≤ s)
    (hb : 1 ≤ b) (hh : h < 1 + Real.log (2 * laplaceScale r)) :
    entropyRatio h s b < 2 := by
  have hL := scale_pos hr
  have hss : r ^ 2 + 1 ≤ s ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (s-r), mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.mpr hs)]
  have hexp : Real.exp (2 * h - 2) < 4 * laplaceScale r ^ 2 := calc
    _ < Real.exp (Real.log (2 * laplaceScale r) + Real.log (2 * laplaceScale r)) :=
      Real.exp_lt_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log (by positivity)]; ring
  have hsc : 2 * laplaceScale r ^ 2 ≤ r ^ 2 + 1 := by
    have h := mul_nonneg (show 0 ≤ 7 * r - 1 by linarith) (sub_nonneg.mpr hr)
    unfold laplaceScale
    nlinarith only [h]
  unfold entropyRatio
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

/-- Scalar conclusion of Theorem 1, including the equality constraints on the
normalized Gini and entropy scales and collision deficit. The entropy bounds
are the numerical conclusions supplied by the preceding analytic arguments. -/
theorem normalized_ratio_le_two {r x s b h : ℝ} (hr : 1 ≤ r)
    (hx0 : 0 ≤ x) (hx1 : x ≤ certificateCutoff) (hs : r / collisionFactor x ≤ s)
    (hb : 1 ≤ b) (hG : h ≤ 2 + Real.log (giniSumCeiling r / 2))
    (hupper : h < 1 + Real.log (2 * laplaceScale r) ∨ h ≤ tangentEntropyBound r x s) :
    entropyRatio h s b ≤ 2 ∧
      (entropyRatio h s b = 2 → r = 1 ∧ x = 0 ∧ s = 1 ∧ b = 1) := by
  obtain ⟨hd, hd1, hc⟩ := deficit_factor_bounds hx0 hx1
  have hr0 : 0 < r := by linarith
  have hrs : r ≤ s := ((le_div_iff₀ hd).mpr (by nlinarith [mul_nonneg hr0.le (sub_nonneg.mpr hd1)])).trans hs
  have hs0 : 0 < s := hr0.trans_le hrs
  by_cases hlarge : 9 / 4 ≤ r
  · have hlt := (ratio_lt_of_large_gini hlarge hrs hb hG).trans (by norm_num : (499 / 250 : ℝ) < 2)
    exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩
  obtain hM | hT := hupper
  · have hlt := ratio_lt_of_mode_bound hr hrs hb hM
    exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩
  have hr' : r ≤ 9 / 4 := (lt_of_not_ge hlarge).le
  have hD := normalized_deficit_lower_bound hr hr' hx0 hx1 hs hb hT
  let denom := (numeratorA r x + numeratorB r x) * laplaceScale r * (r + correctedCollision x)
  have hden : 0 < denom := by
    have hL := scale_pos hr
    have hd' : 0 < collisionFactor x := hd
    dsimp [denom, numeratorA, numeratorB]
    positivity
  have hP : 0 ≤ scalarPolynomial (r - 1) x := by
    by_cases hzero : r = 1 ∧ x = 0
    · rcases hzero with ⟨rfl, rfl⟩
      simp
    · have hp : r - 1 ≠ 0 ∨ x ≠ 0 := by
        by_contra! he
        exact hzero ⟨by linarith [he.1], he.2⟩
      exact (scalarPolynomial_pos (by linarith) (by linarith) hx0 hx1 hp).le
  have h₁ : 0 ≤ Real.log ((s ^ 2 + b ^ 2) / (s ^ 2 + 1)) :=
    Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by nlinarith))
  have h₂ : 0 ≤ Real.log (s * collisionFactor x / r) :=
    Real.log_nonneg
      ((le_div_iff₀ hr0).mpr (by simpa using (div_le_iff₀ hd).mp hs))
  have h₃ : 0 ≤ scalarPolynomial (r - 1) x / denom := div_nonneg hP hden.le
  have hrpos := entropyRatio_pos (h := h) (b := b) hs0
  have hlog : Real.log (entropyRatio h s b / 2) ≤ 0 := by
    change Real.log ((s ^ 2 + b ^ 2) / (s ^ 2 + 1)) +
      671 / 816 * Real.log (s * collisionFactor x / r) + scalarPolynomial (r - 1) x / denom ≤ _ at hD
    linarith
  have hn : entropyRatio h s b / 2 ≤ 1 :=
    (Real.log_le_log_iff (by positivity) (by norm_num)).mp (by simpa using hlog)
  refine ⟨by linarith, ?_⟩
  intro he
  rw [he, div_self (by norm_num), Real.log_one, neg_zero] at hD
  have hP0 : scalarPolynomial (r - 1) x = 0 := by
    have heP : scalarPolynomial (r - 1) x / denom = 0 := by linarith
    exact (div_eq_zero_iff.mp heP).resolve_right hden.ne'
  have h0 : r = 1 ∧ x = 0 := by
    by_contra he'
    have hp : r - 1 ≠ 0 ∨ x ≠ 0 := by
      by_contra! hs'
      exact he' ⟨by linarith [hs'.1], hs'.2⟩
    exact (scalarPolynomial_pos (by linarith) (by linarith) hx0 hx1 hp).ne' hP0
  obtain ⟨hr1, hxzero⟩ := h0
  have hs_eq : Real.log (s * collisionFactor x / r) = 0 := by linarith
  rw [hr1, hxzero] at hs_eq
  norm_num [collisionFactor] at hs_eq
  have hs1 : s = 1 :=
    (Real.strictMonoOn_log.injOn (show s ∈ Ioi 0 from hs0) (by norm_num)) (by simpa using hs_eq)
  have hb_eq : Real.log ((s ^ 2 + b ^ 2) / (s ^ 2 + 1)) ≤ Real.log 1 := by
    rw [Real.log_one]
    linarith
  have hb' := (Real.log_le_log_iff (by positivity) (by norm_num)).mp hb_eq
  have hb1 : b = 1 := by
    have hbn := (div_le_one (by positivity : 0 < s ^ 2 + 1)).mp hb'
    nlinarith
  exact ⟨hr1, hxzero, hs1, hb1⟩

/-- The sharp entropy-power bound implies the max-entropy inequality of
Corollary 1, with equality exactly when the entropy-power inequality is
tight and the two input entropies coincide. -/
theorem max_entropy_of_reverse_power {a b h : ℝ}
    (hE : Real.exp (2 * h) ≤ 2 * (Real.exp (2 * a) + Real.exp (2 * b))) :
    h ≤ max a b + Real.log 2 ∧
      (h = max a b + Real.log 2 ↔ a = b ∧
        Real.exp (2 * h) = 2 * (Real.exp (2 * a) + Real.exp (2 * b))) := by
  have ha : Real.exp (2 * a) ≤ Real.exp (2 * max a b) :=
    Real.exp_le_exp.mpr (by linarith [le_max_left a b])
  have hb : Real.exp (2 * b) ≤ Real.exp (2 * max a b) :=
    Real.exp_le_exp.mpr (by linarith [le_max_right a b])
  have hM : Real.exp (2 * (max a b + Real.log 2)) = 4 * Real.exp (2 * max a b) := by
    rw [show 2 * (max a b + Real.log 2) =
      2 * max a b + (Real.log 2 + Real.log 2) by ring, Real.exp_add, Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  have he : Real.exp (2 * h) ≤ Real.exp (2 * (max a b + Real.log 2)) := by
    rw [hM]
    linarith
  refine ⟨by linarith [Real.exp_le_exp.mp he], ?_⟩
  constructor
  · intro hh
    rw [hh, hM] at hE
    have ha' : Real.exp (2 * a) = Real.exp (2 * max a b) := by linarith
    have hb' : Real.exp (2 * b) = Real.exp (2 * max a b) := by linarith
    refine ⟨?_, ?_⟩
    · linarith [Real.exp_injective (ha'.trans hb'.symm)]
    · rw [hh, hM, ha', hb']
      ring
  · rintro ⟨hab, heq⟩
    have heq' : Real.exp (2 * h) = Real.exp (2 * (max a b + Real.log 2)) := by
      rw [hM, heq, hab, max_self]
      ring
    linarith [Real.exp_injective heq']

end InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant
