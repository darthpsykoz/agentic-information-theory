import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! The scalar stationarity equation in the large-alphabet deletion expansion. -/

open Set

namespace InfoTheory.PaperProofs.QaryDeletionLargeAlphabet

/-- The repetition deficit (r(x)) in the manuscript. -/
noncomputable def repetitionDeficit (x : ℝ) : ℝ :=
  1 - (1 - Real.exp (-x)) / x

private noncomputable def scaledSlope (x : ℝ) : ℝ :=
  (1 - (1 + x) * Real.exp (-x)) / x

private theorem exp_neg_derivative (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
  simpa [Function.comp_def, mul_neg] using
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg

private theorem numerator_derivative (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - (1 + y) * Real.exp (-y)) (x * Real.exp (-x)) x := by
  convert (hasDerivAt_const x (1 : ℝ)).sub
    (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).mul (exp_neg_derivative x)) using 1
  · funext y
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, id_eq]
  · simp only [Pi.add_apply, id_eq]
    ring

private theorem scaledSlope_continuousAt {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt scaledSlope x :=
  (numerator_derivative x).continuousAt.div continuousAt_id hx

private theorem mul_deriv_repetitionDeficit {x : ℝ} (hx : 0 < x) :
    x * deriv repetitionDeficit x = scaledSlope x := by
  have hd := (hasDerivAt_const x (1 : ℝ)).sub
    (((hasDerivAt_const x (1 : ℝ)).sub (exp_neg_derivative x)).div
      (hasDerivAt_id x) hx.ne')
  change HasDerivAt repetitionDeficit _ x at hd
  rw [hd.deriv]
  unfold scaledSlope
  dsimp
  field_simp
  ring

private theorem scaledSlope_bounds {x : ℝ} (hx : 0 < x) :
    x * Real.exp (-x) / 2 ≤ scaledSlope x ∧ scaledSlope x < x / 2 := by
  let lower := fun y : ℝ => 1 - (1 + y) * Real.exp (-y) - y ^ 2 * Real.exp (-y) / 2
  let upper := fun y : ℝ => y ^ 2 / 2 - (1 - (1 + y) * Real.exp (-y))
  have hlowDeriv (y : ℝ) : HasDerivAt lower (y ^ 2 * Real.exp (-y) / 2) y := by
    have hd := (numerator_derivative y).sub
      ((((hasDerivAt_id y).pow 2).mul (exp_neg_derivative y)).div_const 2)
    change HasDerivAt lower _ y at hd
    convert hd using 1
    dsimp
    ring
  have hlo : MonotoneOn lower (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y _ => (hlowDeriv y).continuousAt.continuousWithinAt)
      (fun y _ => (hlowDeriv y).differentiableAt.differentiableWithinAt) fun y _ => ?_
    rw [(hlowDeriv y).deriv]
    positivity
  have hhi : StrictMonoOn upper (Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by dsimp [upper]; fun_prop)
    intro y hy
    rw [interior_Icc] at hy
    have hd := (((hasDerivAt_id y).pow 2).div_const 2).sub (numerator_derivative y)
    change HasDerivAt upper _ y at hd
    rw [hd.deriv]
    have hp := mul_pos hy.1 (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy.1)))
    convert hp using 1
    dsimp
    ring
  have h0 : (0 : ℝ) ∈ Icc 0 x := ⟨le_rfl, hx.le⟩
  have h1 : x ∈ Icc 0 x := ⟨hx.le, le_rfl⟩
  have hlow := hlo h0 h1 hx.le
  have hupp := hhi h0 h1 hx
  simp [lower] at hlow
  simp [upper] at hupp
  unfold scaledSlope
  constructor
  · apply (le_div_iff₀ hx).mpr
    nlinarith
  · apply (div_lt_iff₀ hx).mpr
    linarith

private theorem scaledSlope_strictMono : StrictMonoOn scaledSlope (Ioc 0 (1 / 2)) := by
  have he (x : ℝ) (hx : 0 < x) (hx' : x < 1 / 2) : Real.exp x < 1 + 2 * x := by
    refine (Real.exp_bound_div_one_sub_of_interval' hx (by linarith)).trans_le ?_
    apply (div_le_iff₀ (by linarith : 0 < 1 - x)).mpr
    nlinarith [mul_nonneg hx.le (show 0 ≤ 1 - 2 * x by linarith)]
  have hexp (x : ℝ) (hx : 0 < x) (hx' : x < 1 / 2) : Real.exp x < 1 + x + x ^ 2 := by
    let g := fun y : ℝ => 1 + y + y ^ 2 - Real.exp y
    have hg : StrictMonoOn g (Icc 0 x) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by dsimp [g]; fun_prop)
      intro y hy
      rw [interior_Icc] at hy
      have hd := (((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).add
        ((hasDerivAt_id y).pow 2)).sub (Real.hasDerivAt_exp y)
      change HasDerivAt g _ y at hd
      rw [hd.deriv]
      have hp := sub_pos.mpr (he y hy.1 (hy.2.trans hx'))
      convert hp using 1
      dsimp
      ring
    have hp := hg ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx
    simpa [g, sub_pos] using hp
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) ?_ ?_
  · intro x hx
    exact (scaledSlope_continuousAt hx.1.ne').continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hd := (numerator_derivative x).div (hasDerivAt_id x) hx.1.ne'
    change HasDerivAt scaledSlope _ x at hd
    rw [hd.deriv]
    apply div_pos _ (sq_pos_of_pos hx.1)
    have hp := mul_lt_mul_of_pos_right (hexp x hx.1 hx.2) (Real.exp_pos (-x))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hp
    dsimp
    nlinarith

private theorem coeff_bounds {B x : ℝ} (hB : 1024 ≤ B)
    (hx : x ∈ Icc (2 / B) (3 / B)) :
    (99 / 100) * B ≤ B + Real.log (Real.exp x - 1) ∧
      B + Real.log (Real.exp x - 1) ≤ B := by
  have hBpos : 0 < B := by linarith
  have hlo : 0 < 2 / B := by positivity
  have hxpos := hlo.trans_le hx.1
  have huu : x ≤ 1 / 100 := hx.2.trans ((div_le_iff₀ hBpos).mpr (by linarith))
  have hxe : Real.exp x - 1 < 1 := by
    have he := Real.exp_bound_div_one_sub_of_interval hxpos.le (by linarith)
    have hd : 1 / (1 - x) < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    linarith [he.trans_lt hd]
  have hxePos : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hxpos)
  have hlog_upper := Real.log_nonpos hxePos.le hxe.le
  have hlog_lower : -B / 100 ≤ Real.log (Real.exp x - 1) := by
    have hexp := Real.add_one_le_exp x
    have hxelo : 2 / B ≤ Real.exp x - 1 := hx.1.trans (by linarith)
    refine le_trans ?_ (Real.log_le_log hlo hxelo)
    have h512 : Real.log 512 < 9 := by
      have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr Real.exp_one_gt_two
      rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]
      norm_num
      linarith
    have hlogB := Real.log_le_sub_one_of_pos (show 0 < B / 1024 by positivity)
    have hidentity : Real.log (B / 2) = Real.log 512 + Real.log (B / 1024) := by
      rw [← Real.log_mul (by norm_num : (512 : ℝ) ≠ 0) (by positivity : B / 1024 ≠ 0)]
      congr 1
      ring
    have hlog_inv : Real.log (2 / B) = -Real.log (B / 2) := by
      rw [← Real.log_inv]
      congr 1
      field_simp
    rw [hlog_inv, hidentity]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Theorem 4's unique stationary point at the stated threshold and interval.
The range parameter is allowed to be any real (B) with (B ge 1024), in
particular (B = ln q) for the alphabet size (q). -/
theorem existsUnique_repetition_stationary {B : ℝ} (hB : 1024 ≤ B) :
    ∃! s : ℝ, s ∈ Icc (2 / B) (3 / B) ∧
      (B + Real.log (Real.exp s - 1)) * s * deriv repetitionDeficit s = 1 := by
  let F := fun x : ℝ => (B + Real.log (Real.exp x - 1)) * scaledSlope x
  have hBpos : 0 < B := by linarith
  have hlo : 0 < 2 / B := by positivity
  have hle : 2 / B ≤ 3 / B := by gcongr <;> norm_num
  have hhi : 3 / B ≤ 1 / 100 := (div_le_iff₀ hBpos).mpr (by linarith)
  have hpos {x : ℝ} (hx : x ∈ Icc (2 / B) (3 / B)) : 0 < x := hlo.trans_le hx.1
  have hF (x : ℝ) (hx : x ∈ Icc (2 / B) (3 / B)) : F x =
      (B + Real.log (Real.exp x - 1)) * x * deriv repetitionDeficit x := by
    simp only [F, ← mul_deriv_repetitionDeficit (hpos hx), mul_assoc]
  have hcont : ContinuousOn F (Icc (2 / B) (3 / B)) := by
    intro x hx
    have h1 : Real.exp x - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (hpos hx))).ne'
    have he : ContinuousAt (fun y : ℝ => Real.exp y - 1) x := by fun_prop
    have hc := he.log h1
    have hc' := scaledSlope_continuousAt (hpos hx).ne'
    change ContinuousWithinAt (fun y : ℝ =>
      (B + Real.log (Real.exp y - 1)) * scaledSlope y) _ x
    exact ((continuousAt_const.add hc).mul hc').continuousWithinAt
  have hstrict : StrictMonoOn F (Icc (2 / B) (3 / B)) := by
    intro x hx y hy hxy
    have hm : scaledSlope x < scaledSlope y :=
      scaledSlope_strictMono ⟨hpos hx, hx.2.trans (hhi.trans (by norm_num))⟩
        ⟨hpos hy, hy.2.trans (hhi.trans (by norm_num))⟩ hxy
    have ha : 0 < B + Real.log (Real.exp x - 1) :=
      (show 0 < (99 / 100) * B by positivity).trans_le (coeff_bounds hB hx).1
    have hb : B + Real.log (Real.exp x - 1) ≤ B + Real.log (Real.exp y - 1) := by
      have hxexp : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (hpos hx))
      exact add_le_add_right (Real.log_le_log hxexp (sub_le_sub_right (Real.exp_le_exp.mpr hxy.le) 1)) B
    have hypos := hpos hy
    have hs : 0 ≤ scaledSlope y := le_trans (by positivity) (scaledSlope_bounds hypos).1
    exact (mul_lt_mul_of_pos_left hm ha).trans_le (mul_le_mul_of_nonneg_right hb hs)
  have hleft : F (2 / B) < 1 := by
    have hx : (2 / B) ∈ Icc (2 / B) (3 / B) := ⟨le_rfl, hle⟩
    have hs := (scaledSlope_bounds hlo).2
    have hr : 0 ≤ scaledSlope (2 / B) :=
      le_trans (by positivity) (scaledSlope_bounds hlo).1
    calc
      _ ≤ B * scaledSlope (2 / B) := mul_le_mul_of_nonneg_right (coeff_bounds hB hx).2 hr
      _ < B * ((2 / B) / 2) := mul_lt_mul_of_pos_left hs hBpos
      _ = 1 := by field_simp
  have hright : 1 < F (3 / B) := by
    have hx : (3 / B) ∈ Icc (2 / B) (3 / B) := ⟨hle, le_rfl⟩
    have hs := (scaledSlope_bounds (hpos hx)).1
    have he : (99 / 100 : ℝ) ≤ Real.exp (-(3 / B)) := by
      linarith [Real.add_one_le_exp (-(3 / B))]
    have hss : (3 / B) * (99 / 100) / 2 ≤ scaledSlope (3 / B) := by
      refine le_trans ?_ hs
      gcongr
    calc
      1 < (99 / 100 * B) * ((3 / B) * (99 / 100) / 2) := by
        field_simp
        linarith
      _ ≤ F (3 / B) := mul_le_mul (coeff_bounds hB hx).1 hss (by positivity)
        (le_trans (by positivity) (coeff_bounds hB hx).1)
  obtain ⟨s, hsi, hse⟩ := intermediate_value_Icc hle hcont ⟨hleft.le, hright.le⟩
  refine ⟨s, ⟨hsi, (hF s hsi).symm.trans hse⟩, ?_⟩
  intro y hy
  exact hstrict.injOn hy.1 hsi ((hF y hy.1).trans (hy.2.trans hse.symm))

/-- The stationary point statement for the alphabet size and threshold in Theorem 4. -/
theorem existsUnique_alphabet_stationary (q : ℕ) (hq : 1024 ≤ Real.log (q : ℝ)) :
    let B := Real.log (q : ℝ)
    ∃! s : ℝ, s ∈ Icc (2 / B) (3 / B) ∧
      (B + Real.log (Real.exp s - 1)) * s * deriv repetitionDeficit s = 1 :=
  existsUnique_repetition_stationary hq

run_cmd do
  for result in #[``repetitionDeficit, ``existsUnique_repetition_stationary,
      ``existsUnique_alphabet_stationary] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.QaryDeletionLargeAlphabet
