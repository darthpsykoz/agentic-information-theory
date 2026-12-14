import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Radial shell integrals and the two-root envelope argument. -/

open Set MeasureTheory

namespace InfoTheory.PaperProofs.LatticeQuantizerSliceCap

noncomputable section

/-- The radial antiderivative of the clipped quadratic, before clipping. -/
theorem radialQuadratic_integral (d : ℕ) (hd : 0 < d) (T x : ℝ) :
    (∫ t in (0 : ℝ)..x, (T - 4 * t^2) * t^(d-1)) =
      (((d : ℝ) + 2)*T - 4*d*x^2)*x^d / ((d : ℝ)*((d : ℝ)+2)) := by
  have hpow (t : ℝ) : t^2 * t^(d-1) = t^(d+1) := by
    rw [← pow_add, show 2+(d-1) = d+1 by omega]
  simp_rw [sub_mul, mul_assoc, hpow]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun t : ℝ => T * t^(d-1)).intervalIntegrable ..)
      ((by fun_prop : Continuous fun t : ℝ => 4 * t^(d+1)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, show d-1+1 = d by omega]
  have hc : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc2 : (d : ℝ) + 2 ≠ 0 := by positivity
  simp only [zero_pow hd.ne', zero_pow (show d+1+1 ≠ 0 by omega), sub_zero,
    Nat.cast_add, Nat.cast_one, show (d+1 : ℕ) + 1 = d+2 by omega]
  have hcast : ((d - 1 : ℕ) : ℝ) + 1 = d := by exact_mod_cast (show d - 1 + 1 = d by omega)
  rw [hcast]
  rw [show x^(d+2) = x^d*x^2 by rw [pow_add]]
  field_simp
  ring

/-- The unsaturated shell coefficient as a function of radius `x = √z`. -/
def shellBase (d : ℕ) (L x : ℝ) : ℝ := (((d : ℝ)+2)*L - x^2)*x^d

theorem shellBase_deriv (d : ℕ) (hd : 0 < d) (L x : ℝ) :
    HasDerivAt (shellBase d L)
      (((d : ℝ)+2)*x^(d-1)*((d : ℝ)*L - x^2)) x := by
  have h2 : HasDerivAt (fun x : ℝ => x^2) (2*x) x := by simpa using hasDerivAt_pow 2 x
  have h := ((hasDerivAt_const x (((d : ℝ)+2)*L)).sub h2).mul (hasDerivAt_pow d x)
  have hxd : x^d = x^(d-1)*x := by
    rw [← pow_succ, show d-1+1 = d by omega]
  change HasDerivAt (((fun _ : ℝ => ((d : ℝ)+2)*L) - (fun x : ℝ => x^2)) *
    (fun x : ℝ => x^d)) _ x
  convert h using 1
  change ((d : ℝ)+2)*x^(d-1)*((d : ℝ)*L-x^2) =
    (0-2*x)*x^d + (((d : ℝ)+2)*L-x^2)*((d : ℝ)*x^(d-1))
  rw [hxd]
  ring

private theorem shellBase_continuous (d : ℕ) (L : ℝ) : Continuous (shellBase d L) := by
  unfold shellBase
  fun_prop

theorem shellBase_strictMonoOn (d : ℕ) (hd : 0 < d) (L : ℝ) (hL : 0 < L) :
    StrictMonoOn (shellBase d L) (Icc 0 (Real.sqrt ((d : ℝ)*L))) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (shellBase_continuous d L).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(shellBase_deriv d hd L x).deriv]
  have hdL : 0 ≤ (d : ℝ)*L := by positivity
  have hh := Real.sq_sqrt hdL
  have hpos : 0 < x := hx.1
  have hxq : x^2 < (d : ℝ)*L := by
    nlinarith [mul_pos (sub_pos.mpr hx.2) (add_pos hpos (Real.sqrt_pos.mpr (by positivity : 0 < (d : ℝ)*L)))]
  positivity

theorem shellBase_strictAntiOn (d : ℕ) (hd : 0 < d) (L : ℝ) (hL : 0 < L) :
    StrictAntiOn (shellBase d L) (Ici (Real.sqrt ((d : ℝ)*L))) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (shellBase_continuous d L).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(shellBase_deriv d hd L x).deriv]
  have hdL : 0 ≤ (d : ℝ)*L := by positivity
  have hh := Real.sq_sqrt hdL
  have hpos : 0 < x := (Real.sqrt_nonneg _).trans_lt hx
  have hxq : (d : ℝ)*L < x^2 := by
    nlinarith [mul_pos (sub_pos.mpr hx) (add_pos hpos (Real.sqrt_pos.mpr (by positivity : 0 < (d : ℝ)*L)))]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hxq)

/-- The cutoff deficit in the shell coefficient, expressed in the radius
variable. The unsaturated shell is evaluated at `min x R`. -/
def capShellDeficit (d : ℕ) (R x : ℝ) : ℝ :=
  (2 : ℝ)^(d+1) * d *
    (shellBase d (R^2/d) R - shellBase d (R^2/d) (min x R))

theorem capShellDeficit_cutoff (d : ℕ) (R x : ℝ) (hx : R ≤ x) :
    capShellDeficit d R x = 0 := by
  simp [capShellDeficit, min_eq_right hx]

/-- The deficit agrees with the manuscript's powers after writing
`z = x²` and `T = (2R)²`. -/
theorem capShellDeficit_exact (d : ℕ) (hd : 0 < d) (R x : ℝ) :
    capShellDeficit d R x = if x < R then
      (2*R)^(d+2) - (2 : ℝ)^(d-1) *
        ((((d : ℝ)+2)*(4*R^2) - 4*d*x^2)*x^d) else 0 := by
  by_cases hx : x < R
  · rw [ite_eq_left hx, capShellDeficit, min_eq_left hx.le]
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have he (y : ℝ) : shellBase d (R^2/d) y = ((((d : ℝ)+2)*R^2 - d*y^2)*y^d) / d := by
      unfold shellBase
      field_simp
    have h₂ : (2 : ℝ)^(d+1) = 4 * (2 : ℝ)^(d-1) := by
      rw [show d+1 = (d-1)+2 by omega, pow_add]
      ring
    rw [he, he, mul_pow, pow_succ (2 : ℝ) (d+1), pow_add R d 2, h₂]
    field_simp
    ring
  · rw [ite_eq_right hx, capShellDeficit_cutoff _ _ _ (le_of_not_gt hx)]

theorem capShellDeficit_anti (d : ℕ) (hd : 0 < d) (R : ℝ) (hR : 0 < R) :
    AntitoneOn (capShellDeficit d R) (Ici 0) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have H := shellBase_strictMonoOn d hd (R^2/d) (by positivity)
  rw [show (d : ℝ) * (R^2/d) = R^2 by field_simp, Real.sqrt_sq hR.le] at H
  intro x hx y hy hxy
  unfold capShellDeficit
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sub_le_sub_left (H.monotoneOn ⟨le_min hx hR.le, min_le_right _ _⟩
    ⟨le_min hy hR.le, min_le_right _ _⟩ (min_le_min_right R hxy)) _

/-- The complete shell-sign coefficient from Theorem 2. -/
def capShell (d : ℕ) (L b R q x : ℝ) : ℝ :=
  shellBase d L x - shellBase d L b - 4*q*capShellDeficit d R x

private theorem capShell_continuous (d : ℕ) (L b R q : ℝ) :
    Continuous (capShell d L b R q) := by
  unfold capShell capShellDeficit shellBase
  fun_prop

theorem capShell_strictMonoOn (d : ℕ) (hd : 0 < d) (L b R q : ℝ)
    (hL : 0 < L) (hR : 0 < R) (hq : 0 ≤ q) :
    StrictMonoOn (capShell d L b R q) (Icc 0 (Real.sqrt ((d : ℝ)*L))) := by
  intro x hx y hy hxy
  have hbase := shellBase_strictMonoOn d hd L hL hx hy hxy
  have hcap := capShellDeficit_anti d hd R hR hx.1 hy.1 hxy.le
  have hw := mul_le_mul_of_nonneg_left hcap (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hq)
  unfold capShell
  linarith

theorem capShell_strictAntiOn (d : ℕ) (hd : 0 < d) (L b R q : ℝ)
    (hL : 0 < L) (hc : R ≤ Real.sqrt ((d : ℝ)*L)) :
    StrictAntiOn (capShell d L b R q) (Ici (Real.sqrt ((d : ℝ)*L))) := by
  intro x hx y hy hxy
  have hbase := shellBase_strictAntiOn d hd L hL hx hy hxy
  unfold capShell
  rw [capShellDeficit_cutoff _ _ _ (hc.trans (show _ ≤ x from hx)),
    capShellDeficit_cutoff _ _ _ (hc.trans (show _ ≤ y from hy))]
  linarith

private theorem capShell_endpoints (d : ℕ) (hd : 0 < d) (L b R q : ℝ)
    (hR : 0 < R) (hq : 0 ≤ q) (hRb : R ≤ b) (hb : 0 < b)
    (hbL : b^2 < ((d : ℝ)+2)*L) :
    capShell d L b R q 0 < 0 ∧ capShell d L b R q b = 0 := by
  have hfb : capShell d L b R q b = 0 := by
    simp [capShell, capShellDeficit_cutoff _ _ _ hRb]
  have hdef : 0 ≤ capShellDeficit d R 0 := by
    have h := capShellDeficit_anti d hd R hR (mem_Ici.mpr (le_rfl (a := (0 : ℝ)))) hR.le hR.le
    simpa [capShellDeficit_cutoff d R R le_rfl] using h
  have hB : 0 < shellBase d L b := mul_pos (sub_pos.mpr hbL) (pow_pos hb _)
  have hq' := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hq) hdef
  refine ⟨?_, hfb⟩
  unfold capShell
  rw [show shellBase d L 0 = 0 by simp [shellBase, zero_pow hd.ne']]
  linarith

theorem capShell_two_roots (d : ℕ) (hd : 0 < d) (L b R q : ℝ)
    (hL : 0 < L) (hb : 0 < b) (hR : 0 < R) (hq : 0 ≤ q)
    (hc : R^2 ≤ (d : ℝ)*L) (hcb : (d : ℝ)*L < b^2) (hbL : b^2 < ((d : ℝ)+2)*L) :
    ∃ x₀ ∈ Ioo 0 (Real.sqrt ((d : ℝ)*L)), capShell d L b R q x₀ = 0 ∧
      capShell d L b R q b = 0 ∧
      (∀ x ∈ Ico 0 x₀, capShell d L b R q x < 0) ∧
      (∀ x ∈ Ioo x₀ b, 0 < capShell d L b R q x) ∧
      (∀ x ∈ Ioi b, capShell d L b R q x < 0) := by
  let c := Real.sqrt ((d : ℝ)*L)
  let f := capShell d L b R q
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hRle : R ≤ c := (Real.le_sqrt hR.le (by positivity)).mpr hc
  have hcb' : c < b := (Real.sqrt_lt (by positivity) hb.le).mpr hcb
  have hmono : StrictMonoOn f (Icc 0 c) := capShell_strictMonoOn d hd L b R q hL hR hq
  have hanti : StrictAntiOn f (Ici c) := capShell_strictAntiOn d hd L b R q hL hRle
  obtain ⟨hf0, hfb⟩ := capShell_endpoints d hd L b R q hR hq (hRle.trans hcb'.le) hb hbL
  have hfc : 0 < f c := hfb ▸ hanti (mem_Ici.mpr le_rfl) hcb'.le hcb'
  obtain ⟨x₀, hx₀, hv₀⟩ := intermediate_value_Icc hc0.le
    (capShell_continuous d L b R q).continuousOn (show (0 : ℝ) ∈ Icc (f 0) (f c) from ⟨hf0.le, hfc.le⟩)
  have hxo : x₀ ∈ Ioo 0 c := by
    constructor
    · refine lt_of_le_of_ne hx₀.1 ?_
      intro he
      rw [← he] at hv₀
      exact hf0.ne hv₀
    · refine lt_of_le_of_ne hx₀.2 ?_
      intro he
      rw [he] at hv₀
      exact hfc.ne' hv₀
  refine ⟨x₀, hxo, hv₀, hfb, ?_, ?_, ?_⟩
  all_goals change f x₀ = 0 at hv₀
  all_goals change f b = 0 at hfb
  · intro x hx
    simpa [hv₀] using hmono ⟨hx.1, hx.2.le.trans hx₀.2⟩ hx₀ hx.2
  · intro x hx
    by_cases hxc : x ≤ c
    · simpa [hv₀] using hmono hx₀ ⟨hx₀.1.trans hx.1.le, hxc⟩ hx.1
    · simpa [hfb] using hanti (le_of_not_ge hxc) hcb'.le hx.2
  · intro x hx
    simpa [hfb] using hanti hcb'.le (hcb'.le.trans hx.le) hx

end

end InfoTheory.PaperProofs.LatticeQuantizerSliceCap
