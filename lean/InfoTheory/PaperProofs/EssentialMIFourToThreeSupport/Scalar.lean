import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Claim 1 for the four-to-three lower bound: the scalar inequality

Support file for `InfoTheory.PaperProofs.EssentialMIFourToThree`
(the lower bound `25 / 42 ≤ a(4, 3)` for Abu-Mostafa's essential
average mutual information).  This file proves Claim 1 of the
2026-12-07 codex attempt at `b = 4 / 7`: the complementary-pair
scalar inequality used to repay the singleton penalty in the
weighted pair-merge average.  It is self-contained apart from
Mathlib.
-/

namespace InfoTheory.PaperProofs.EssentialMIFourToThree

/-! ## Claim 1: the scalar complementary-pair inequality (`b = 4/7`) -/

/- Claim 1 of the 2026-12-07 codex attempt, b = 4/7 case:
   for p ∈ (0,1), q ∈ [0,1], a = 3/14 + (4/7) p,
   (q-p)^2 ≤ a * B(q,p) + (1-a) * B(1-q,1-p),
   B(x,r) = x * log (x/r) - x + r.
   We use B(x,r) = x log x - x log r - x + r, equal for r > 0 (also at x = 0). -/

open Real Set

/-- Bregman-style term, in the `x log x` form. -/
private noncomputable def Bterm (x r : ℝ) : ℝ := x * Real.log x - x * Real.log r - x + r

/-- The weight `a = 3/14 + (4/7) p`. -/
private noncomputable def aOf (p : ℝ) : ℝ := 3 / 14 + 4 * p / 7

/-- `G p q = a B(q,p) + (1-a) B(1-q,1-p) - (q-p)^2`. -/
private noncomputable def Gfun (p q : ℝ) : ℝ :=
  aOf p * Bterm q p + (1 - aOf p) * Bterm (1 - q) (1 - p) - (q - p) ^ 2

/-- Derivative of `G p ·` on `(0,1)`. -/
private noncomputable def Gderiv (p q : ℝ) : ℝ :=
  aOf p * (Real.log q - Real.log p)
    - (1 - aOf p) * (Real.log (1 - q) - Real.log (1 - p)) - 2 * (q - p)

/-- Second derivative of `G p ·` on `(0,1)`. -/
private noncomputable def Gderiv2 (p q : ℝ) : ℝ :=
  aOf p / q + (1 - aOf p) / (1 - q) - 2

/-- Monotonicity helper: derivative nonnegative on `Icc 0 X` implies `f 0 ≤ f x`. -/
private lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {X : ℝ} (hX : 0 ≤ X)
    (hd : ∀ x ∈ Set.Icc 0 X, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Icc 0 X, 0 ≤ f' x)
    {x : ℝ} (hx : x ∈ Set.Icc 0 X) : f 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Icc 0 X) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 X)
    · intro y hy
      exact (hd y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hd y ⟨hy.1.le, hy.2.le⟩).hasDerivWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact hpos y ⟨hy.1.le, hy.2.le⟩
  exact hmono (Set.left_mem_Icc.mpr hX) hx hx.1

/-- Derivative of `log (1/2 - x)`. -/
private lemma hasDerivAt_log_half_sub {x : ℝ} (hx : x < 1 / 2) :
    HasDerivAt (fun x => Real.log (1 / 2 - x)) (-(1 / (1 / 2 - x))) x := by
  have hne : (1 / 2 - x) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by linarith))
  have h := (Real.hasDerivAt_log hne).comp x
    ((hasDerivAt_const x (1 / 2 : ℝ)).sub (hasDerivAt_id x))
  convert h using 1
  · funext z; simp
  · ring

/-- Derivative of `log (1/2 + x)`. -/
private lemma hasDerivAt_log_half_add {x : ℝ} (_hx : x < 1 / 2) (hx0 : 0 ≤ x) :
    HasDerivAt (fun x => Real.log (1 / 2 + x)) (1 / (1 / 2 + x)) x := by
  have hne : (1 / 2 + x) ≠ 0 := ne_of_gt (by linarith)
  have h := (Real.hasDerivAt_log hne).comp x
    ((hasDerivAt_const x (1 / 2 : ℝ)).add (hasDerivAt_id x))
  convert h using 1
  · funext z; simp
  · ring

/-- Log bound: `log (1/2+x) - log (1/2-x) ≤ 4x + 16x^3/(3(1-4x^2))` for `0 ≤ x < 1/2`.
    Difference has derivative `128 x^4 / (3 (1-4x^2)^2) ≥ 0` and vanishes at `0`. -/
private lemma log_half_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 2) :
    Real.log (1 / 2 + x) - Real.log (1 / 2 - x)
      ≤ 4 * x + 16 * x ^ 3 / (3 * (1 - 4 * x ^ 2)) := by
  set f : ℝ → ℝ := fun x =>
    4 * x + 16 * x ^ 3 / (3 * (1 - 4 * x ^ 2))
      - (Real.log (1 / 2 + x) - Real.log (1 / 2 - x)) with hf
  have hd : ∀ y ∈ Set.Icc 0 x,
      HasDerivAt f (128 * y ^ 4 / (3 * (1 - 4 * y ^ 2) ^ 2)) y := by
    intro y hy
    have hy1 : y < 1 / 2 := lt_of_le_of_lt hy.2 hx
    have hden : (1 - 4 * y ^ 2) ≠ 0 := by
      have : 4 * y ^ 2 < 1 := by nlinarith [hy.1, hy1]
      exact ne_of_gt (by linarith)
    have hrat : HasDerivAt (fun y => 16 * y ^ 3 / (3 * (1 - 4 * y ^ 2)))
        ((48 * y ^ 2 * (3 * (1 - 4 * y ^ 2)) - 16 * y ^ 3 * (3 * (-8 * y)))
          / (3 * (1 - 4 * y ^ 2)) ^ 2) y := by
      refine HasDerivAt.div (c := fun y => 16 * y ^ 3) (d := fun y => 3 * (1 - 4 * y ^ 2))
        (c' := 48 * y ^ 2) (d' := 3 * (-8 * y)) ?_ ?_ ?_
      · convert ((hasDerivAt_pow 3 y).const_mul (16:ℝ)) using 1
        ring_nf
      · convert ((hasDerivAt_pow 2 y).const_mul (-12:ℝ)).const_add (3:ℝ) using 1
        · funext z
          show (3:ℝ) * (1 - 4 * z ^ 2) = 3 + -12 * z ^ 2
          ring_nf
        · ring_nf
      · exact mul_ne_zero (by norm_num) hden
    have h := (((hasDerivAt_id y).const_mul (4:ℝ)).add hrat).sub
      ((hasDerivAt_log_half_add hy1 hy.1).sub (hasDerivAt_log_half_sub hy1))
    rw [hf]
    convert h using 1
    · funext z; simp only [Pi.add_apply, Pi.sub_apply, id_eq]
    · have h1 : (1 / 2 - y) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by linarith))
      have h2 : (1 / 2 + y) ≠ 0 := ne_of_gt (by linarith [hy.1])
      have h1' : (1 - 2 * y) ≠ 0 := ne_of_gt (by linarith)
      have h2' : (1 + 2 * y) ≠ 0 := ne_of_gt (by linarith [hy.1])
      have ha : (1 + y * 2) ≠ 0 := by intro h; apply h2'; linarith [h]
      have hb : (1 - y * 2) ≠ 0 := by intro h; apply h1'; linarith [h]
      have hc : (1 - y ^ 2 * 8 + y ^ 4 * 16) ≠ 0 := by
        have hcc : (1 - y ^ 2 * 8 + y ^ 4 * 16) = (1 - 4 * y ^ 2) ^ 2 := by ring_nf
        rw [hcc]; exact pow_ne_zero 2 hden
      field_simp [hden, h1, h2, h1', h2', ha, hb, hc]
      ring_nf
      field_simp [hc]
      ring_nf
  have hpos : ∀ y ∈ Set.Icc 0 x, 0 ≤ 128 * y ^ 4 / (3 * (1 - 4 * y ^ 2) ^ 2) := by
    intro y hy
    positivity
  have hle := le_of_hasDerivAt_nonneg hx0 hd hpos (Set.right_mem_Icc.mpr hx0)
  simp [hf] at hle
  linarith

/-- Sub-lemma A: `G p (1/2) ≥ 0` for `p = 1/2 - x`, `0 ≤ x < 1/2`. -/
private lemma Gfun_half_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 2) :
    0 ≤ Gfun (1 / 2 - x) (1 / 2) := by
  set f : ℝ → ℝ := fun x =>
    1 / 2 * Real.log (1 / 2) - (1 / 4 - 2 * x / 7) * Real.log (1 / 2 - x)
      - (1 / 4 + 2 * x / 7) * Real.log (1 / 2 + x) + x ^ 2 / 7 with hf
  have hfeq : ∀ y : ℝ, f y = Gfun (1 / 2 - y) (1 / 2) := by
    intro y
    rw [hf]
    unfold Gfun Bterm aOf
    ring_nf
  have hd : ∀ y ∈ Set.Icc 0 x,
      HasDerivAt f ((2 / 7) * (Real.log (1 / 2 - y) - Real.log (1 / 2 + y))
        + 8 * y / 7 + 24 * y ^ 3 / (7 * (1 - 4 * y ^ 2))) y := by
    intro y hy
    have hy1 : y < 1 / 2 := lt_of_le_of_lt hy.2 hx
    have hden : (1 - 4 * y ^ 2) ≠ 0 := by
      have h1 : 4 * y ^ 2 < 1 := by nlinarith [hy.1, hy1]
      exact ne_of_gt (by linarith)
    have hlin1 : HasDerivAt (fun y => (1 / 4 : ℝ) - 2 * y / 7) (-2 / 7) y := by
      convert ((hasDerivAt_id y).const_mul (2 / 7)).const_sub (1 / 4) using 1
      · funext z; simp only [id_eq]; ring_nf
      · ring
    have hlin2 : HasDerivAt (fun y => (1 / 4 : ℝ) + 2 * y / 7) (2 / 7) y := by
      convert ((hasDerivAt_id y).const_mul (2 / 7)).const_add (1 / 4) using 1
      · funext z; simp only [id_eq]; ring_nf
      · ring
    have h := (((hasDerivAt_const y (1 / 2 * Real.log (1 / 2))).sub
        (hlin1.mul (hasDerivAt_log_half_sub hy1))).sub
        (hlin2.mul (hasDerivAt_log_half_add hy1 hy.1))).add
        ((hasDerivAt_pow 2 y).div_const 7)
    rw [hf]
    convert h using 1
    have h1 : (1 / 2 - y) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by linarith))
    have h2 : (1 / 2 + y) ≠ 0 := ne_of_gt (by linarith [hy.1])
    have h1' : (1 - 2 * y) ≠ 0 := ne_of_gt (by linarith)
    have h2' : (1 + 2 * y) ≠ 0 := ne_of_gt (by linarith [hy.1])
    have hd : (1 - y ^ 2 * 4) ≠ 0 := by
      intro h; apply hden; linarith [h]
    field_simp [hden, h1, h2, h1', h2', hd]
    ring_nf
  have hpos : ∀ y ∈ Set.Icc 0 x,
      0 ≤ (2 / 7) * (Real.log (1 / 2 - y) - Real.log (1 / 2 + y))
        + 8 * y / 7 + 24 * y ^ 3 / (7 * (1 - 4 * y ^ 2)) := by
    intro y hy
    have hy1 : y < 1 / 2 := lt_of_le_of_lt hy.2 hx
    have hlog := log_half_sub_le hy.1 hy1
    have hden : (0:ℝ) < 1 - 4 * y ^ 2 := by nlinarith [hy.1, hy1]
    have key : (2 / 7) * (Real.log (1 / 2 + y) - Real.log (1 / 2 - y))
        ≤ 8 * y / 7 + 32 * y ^ 3 / (21 * (1 - 4 * y ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 2 / 7)
      convert this using 1
      field_simp
      ring_nf
    have heq : (2 / 7) * (Real.log (1 / 2 - y) - Real.log (1 / 2 + y))
          + 8 * y / 7 + 24 * y ^ 3 / (7 * (1 - 4 * y ^ 2))
        = (8 * y / 7 + 32 * y ^ 3 / (21 * (1 - 4 * y ^ 2))
            - (2 / 7) * (Real.log (1 / 2 + y) - Real.log (1 / 2 - y)))
          + 40 * y ^ 3 / (21 * (1 - 4 * y ^ 2)) := by
      field_simp
      ring_nf
    rw [heq]
    have hy0 : 0 ≤ y := hy.1
    apply add_nonneg (sub_nonneg.mpr key)
    apply div_nonneg (by positivity)
    exact mul_nonneg (by norm_num) hden.le
  have hle := le_of_hasDerivAt_nonneg hx0 hd hpos (Set.right_mem_Icc.mpr hx0)
  rw [hfeq x] at hle
  have hf0 : f 0 = 0 := by simp [hf]; ring_nf
  rw [hf0] at hle
  exact hle

/-- Sub-lemma B: `Gderiv p (1/2) ≥ 0` for `p = 1/2 - x`, `0 ≤ x < 1/2`.
    Via `GB' = ktilde`, `ktilde' = 16x(8x^2+1)/(7(1-4x^2)^2) ≥ 0`,
    `GB 0 = ktilde 0 = 0`. -/
private lemma Gderiv_half_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 2) :
    0 ≤ Gderiv (1 / 2 - x) (1 / 2) := by
  set ktilde : ℝ → ℝ := fun y =>
    -(8 / 7) * Real.log (1 / 2)
      + (4 / 7) * (Real.log (1 / 2 - y) + Real.log (1 / 2 + y))
      + (24 / 7) * y ^ 2 / (1 - 4 * y ^ 2) with hk
  set GB : ℝ → ℝ := fun y =>
    (-(8 / 7) * y) * Real.log (1 / 2)
      - (1 / 2 - 4 * y / 7) * Real.log (1 / 2 - y)
      + (1 / 2 + 4 * y / 7) * Real.log (1 / 2 + y) - 2 * y with hGB
  have hGB_eq : ∀ y : ℝ, GB y = Gderiv (1 / 2 - y) (1 / 2) := by
    intro y
    rw [hGB]
    unfold Gderiv aOf
    ring_nf
  -- ktilde ≥ 0
  have hk_nonneg : ∀ y ∈ Set.Icc 0 x, 0 ≤ ktilde y := by
    have hd : ∀ y ∈ Set.Icc 0 x,
        HasDerivAt ktilde (16 * y * (8 * y ^ 2 + 1) / (7 * (1 - 4 * y ^ 2) ^ 2)) y := by
      intro y hy
      have hy1 : y < 1 / 2 := lt_of_le_of_lt hy.2 hx
      have hden : (1 - 4 * y ^ 2) ≠ 0 := by
        have h1 : 4 * y ^ 2 < 1 := by nlinarith [hy.1, hy1]
        exact ne_of_gt (by linarith)
      have hrat : HasDerivAt (fun y => (24 / 7) * y ^ 2 / (1 - 4 * y ^ 2))
          ((((24 / 7) * (2 * y)) * (1 - 4 * y ^ 2) - (24 / 7) * y ^ 2 * (-8 * y))
            / (1 - 4 * y ^ 2) ^ 2) y := by
        refine HasDerivAt.div (c := fun y => (24 / 7) * y ^ 2)
          (d := fun y => 1 - 4 * y ^ 2)
          (c' := (24 / 7) * (2 * y)) (d' := -8 * y) ?_ ?_ hden
        · convert (hasDerivAt_pow 2 y).const_mul (24 / 7 : ℝ) using 1
          ring_nf
        · convert ((hasDerivAt_pow 2 y).const_mul (-4:ℝ)).const_add (1:ℝ) using 1
          · funext z
            show (1:ℝ) - 4 * z ^ 2 = 1 + -4 * z ^ 2
            ring_nf
          · ring_nf
      have h := ((hasDerivAt_const y (-(8 / 7) * Real.log (1 / 2))).add
          (((hasDerivAt_log_half_sub hy1).add
            (hasDerivAt_log_half_add hy1 hy.1)).const_mul (4 / 7 : ℝ))).add hrat
      rw [hk]
      convert h using 1
      have h1 : (1 / 2 - y) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by linarith))
      have h2 : (1 / 2 + y) ≠ 0 := ne_of_gt (by linarith [hy.1])
      have h1' : (1 - 2 * y) ≠ 0 := ne_of_gt (by linarith)
      have h2' : (1 + 2 * y) ≠ 0 := ne_of_gt (by linarith [hy.1])
      have ha : (1 + y * 2) ≠ 0 := by intro h; apply h2'; linarith [h]
      have hb : (1 - y * 2) ≠ 0 := by intro h; apply h1'; linarith [h]
      have hc : (1 - y ^ 2 * 8 + y ^ 4 * 16) ≠ 0 := by
        have hcc : (1 - y ^ 2 * 8 + y ^ 4 * 16) = (1 - 4 * y ^ 2) ^ 2 := by ring_nf
        rw [hcc]; exact pow_ne_zero 2 hden
      have hd' : (1 - y ^ 2 * 4) ≠ 0 := by
        intro h; apply hden; linarith [h]
      field_simp [hden, h1, h2, h1', h2', ha, hb, hc, hd']
      ring_nf
    have hpos : ∀ y ∈ Set.Icc 0 x,
        0 ≤ 16 * y * (8 * y ^ 2 + 1) / (7 * (1 - 4 * y ^ 2) ^ 2) := by
      intro y hy
      have hy0 : 0 ≤ y := hy.1
      positivity
    intro y hy
    have hle := le_of_hasDerivAt_nonneg hy.1
      (fun z hz => hd z ⟨hz.1, le_trans hz.2 hy.2⟩)
      (fun z hz => hpos z ⟨hz.1, le_trans hz.2 hy.2⟩)
      (Set.right_mem_Icc.mpr hy.1)
    have hk0 : ktilde 0 = 0 := by simp [hk]; ring_nf
    rw [hk0] at hle
    exact hle
  -- GB ≥ 0
  have hd : ∀ y ∈ Set.Icc 0 x, HasDerivAt GB (ktilde y) y := by
    intro y hy
    have hy1 : y < 1 / 2 := lt_of_le_of_lt hy.2 hx
    have hlin1 : HasDerivAt (fun y => (1 / 2 : ℝ) - 4 * y / 7) (-4 / 7) y := by
      convert ((hasDerivAt_id y).const_mul (4 / 7)).const_sub (1 / 2) using 1
      · funext z; simp only [id_eq]; ring_nf
      · ring_nf
    have hlin2 : HasDerivAt (fun y => (1 / 2 : ℝ) + 4 * y / 7) (4 / 7) y := by
      convert ((hasDerivAt_id y).const_mul (4 / 7)).const_add (1 / 2) using 1
      · funext z; simp only [id_eq]; ring_nf
      · ring_nf
    have ht1 := ((hasDerivAt_id y).const_mul (-(8 / 7 : ℝ))).mul_const
      (Real.log (1 / 2))
    have ht2 := hlin1.mul (hasDerivAt_log_half_sub hy1)
    have ht3 := hlin2.mul (hasDerivAt_log_half_add hy1 hy.1)
    have ht4 := (hasDerivAt_id y).const_mul (2 : ℝ)
    have h := ((ht1.sub ht2).add ht3).sub ht4
    have hden : (1 - 4 * y ^ 2) ≠ 0 := by
      have h1 : 4 * y ^ 2 < 1 := by nlinarith [hy.1, hy1]
      exact ne_of_gt (by linarith)
    have h1 : (1 / 2 - y) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by linarith))
    have h2 : (1 / 2 + y) ≠ 0 := ne_of_gt (by linarith [hy.1])
    have h1' : (1 - 2 * y) ≠ 0 := ne_of_gt (by linarith)
    have h2' : (1 + 2 * y) ≠ 0 := ne_of_gt (by linarith [hy.1])
    have hd' : (1 - y ^ 2 * 4) ≠ 0 := by
      intro h; apply hden; linarith [h]
    rw [hGB, hk]
    convert h using 1
    · funext z
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]
    · field_simp [hden, h1, h2, h1', h2', hd']
      ring_nf
  have hle := le_of_hasDerivAt_nonneg hx0 hd hk_nonneg (Set.right_mem_Icc.mpr hx0)
  rw [hGB_eq x] at hle
  have hGB0 : GB 0 = 0 := by simp [hGB]
  rw [hGB0] at hle
  exact hle

/-- `G p ·` is continuous everywhere (the `x log x` form). -/
private lemma Gfun_continuous (p : ℝ) : Continuous (Gfun p) := by
  show Continuous fun q => aOf p * Bterm q p
    + (1 - aOf p) * Bterm (1 - q) (1 - p) - (q - p) ^ 2
  unfold Bterm
  fun_prop

private lemma Gfun_self (p : ℝ) : Gfun p p = 0 := by
  unfold Gfun Bterm
  ring_nf

private lemma Gderiv_self (p : ℝ) : Gderiv p p = 0 := by
  unfold Gderiv
  ring_nf

/-- Derivative of `G p ·` at interior points. -/
private lemma hasDerivAt_Gfun {p q : ℝ} (hq0 : q ≠ 0) (hq1 : (1 - q) ≠ 0) :
    HasDerivAt (Gfun p) (Gderiv p q) q := by
  have ht1 : HasDerivAt (fun q => Bterm q p) (Real.log q - Real.log p) q := by
    show HasDerivAt (fun q => q * Real.log q - q * Real.log p - q + p) _ q
    have h := (((hasDerivAt_mul_log hq0).sub
      ((hasDerivAt_id q).mul_const (Real.log p))).sub (hasDerivAt_id q)).add_const p
    convert h using 1
    · funext z
      simp only [Pi.sub_apply, id_eq]
    · ring_nf
  have ht2 : HasDerivAt (fun q => Bterm (1 - q) (1 - p))
      (-(Real.log (1 - q) - Real.log (1 - p))) q := by
    show HasDerivAt (fun q => (1 - q) * Real.log (1 - q)
      - (1 - q) * Real.log (1 - p) - (1 - q) + (1 - p)) _ q
    have hsub : HasDerivAt (fun q => (1:ℝ) - q) (-1) q := by
      convert (hasDerivAt_id q).const_sub (1:ℝ) using 1
      funext z
      simp only [id_eq]
    have hmul : HasDerivAt (fun q => (1 - q) * Real.log (1 - q))
        (-(Real.log (1 - q) + 1)) q := by
      have h := (hasDerivAt_mul_log hq1).comp q hsub
      convert h using 1
      · funext z
        simp only [Function.comp_apply]
      · ring_nf
    have h := ((hmul.sub (hsub.mul_const (Real.log (1 - p)))).sub hsub).add_const (1 - p)
    convert h using 1
    ring_nf
  have h := ((ht1.const_mul (aOf p)).add
    (ht2.const_mul (1 - aOf p))).sub
    (((hasDerivAt_id q).sub_const p).pow 2)
  show HasDerivAt (fun q => aOf p * Bterm q p
    + (1 - aOf p) * Bterm (1 - q) (1 - p) - (q - p) ^ 2) (Gderiv p q) q
  convert h using 1
  · funext z
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
  · unfold Gderiv
    simp only [id_eq]
    ring_nf

/-- Derivative of `Gderiv p ·` at interior points. -/
private lemma hasDerivAt_Gderiv {p q : ℝ} (hq0 : q ≠ 0) (hq1 : (1 - q) ≠ 0) :
    HasDerivAt (Gderiv p) (Gderiv2 p q) q := by
  have hlog1 : HasDerivAt (fun q => Real.log (1 - q)) (-(1 / (1 - q))) q := by
    have hsub : HasDerivAt (fun q => (1:ℝ) - q) (-1) q := by
      convert (hasDerivAt_id q).const_sub (1:ℝ) using 1
      funext z
      simp only [id_eq]
    have h := (Real.hasDerivAt_log hq1).comp q hsub
    convert h using 1
    · funext z
      simp only [Function.comp_apply]
    · field_simp [hq1]
  have ht1 := ((Real.hasDerivAt_log hq0).sub_const (Real.log p)).const_mul (aOf p)
  have ht2 := ((hlog1.sub_const (Real.log (1 - p))).const_mul (1 - aOf p))
  have ht3 := ((hasDerivAt_id q).sub_const p).const_mul (2 : ℝ)
  have h := (ht1.sub ht2).sub ht3
  show HasDerivAt (fun q => aOf p * (Real.log q - Real.log p)
    - (1 - aOf p) * (Real.log (1 - q) - Real.log (1 - p)) - 2 * (q - p))
    (Gderiv2 p q) q
  convert h using 1
  · funext z
    simp only [Pi.sub_apply, id_eq]
  · unfold Gderiv2
    field_simp [hq0, hq1]
    ring_nf

/-- Sign identity for the second derivative. -/
private lemma Gderiv2_eq {p q : ℝ} (hq0 : q ≠ 0) (hq1 : (1 - q) ≠ 0) :
    Gderiv2 p q = 2 * (q - aOf p) * (q - 1 / 2) / (q * (1 - q)) := by
  unfold Gderiv2
  field_simp [hq0, hq1]
  ring_nf

/-- Convexity of `G p ·` on an interval where `G'' ≥ 0` on the interior. -/
private lemma convexOn_Gfun {p u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (hsign : ∀ q ∈ Set.Ioo u v, 0 ≤ Gderiv2 p q) :
    ConvexOn ℝ (Set.Icc u v) (Gfun p) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc u v)
    (Gfun_continuous p).continuousOn
  · intro q hq
    rw [interior_Icc] at hq
    exact (hasDerivAt_Gfun (ne_of_gt (by linarith [hq.1]))
      (ne_of_gt (by linarith [hq.2]))).hasDerivWithinAt
  · intro q hq
    rw [interior_Icc] at hq
    exact (hasDerivAt_Gderiv (ne_of_gt (by linarith [hq.1]))
      (ne_of_gt (by linarith [hq.2]))).hasDerivWithinAt
  · intro q hq
    rw [interior_Icc] at hq
    exact hsign q hq

/-- Concavity of `G p ·` on an interval where `G'' ≤ 0` on the interior. -/
private lemma concaveOn_Gfun {p u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (hsign : ∀ q ∈ Set.Ioo u v, Gderiv2 p q ≤ 0) :
    ConcaveOn ℝ (Set.Icc u v) (Gfun p) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc u v)
    (Gfun_continuous p).continuousOn
  · intro q hq
    rw [interior_Icc] at hq
    exact (hasDerivAt_Gfun (ne_of_gt (by linarith [hq.1]))
      (ne_of_gt (by linarith [hq.2]))).hasDerivWithinAt
  · intro q hq
    rw [interior_Icc] at hq
    exact (hasDerivAt_Gderiv (ne_of_gt (by linarith [hq.1]))
      (ne_of_gt (by linarith [hq.2]))).hasDerivWithinAt
  · intro q hq
    rw [interior_Icc] at hq
    exact hsign q hq

/-- Core case `p ≤ 1/2`: then `p ≤ aOf p ≤ 1/2`, and `G p q ≥ 0` for `q ∈ [0,1]`
    by convexity on `[0,a]`, concavity on `[a,1/2]`, convexity on `[1/2,1]`. -/
private lemma Gfun_nonneg_of_le_half {p q : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ Gfun p q := by
  set a := aOf p with ha
  have ha_eq : a = 3 / 14 + 4 * p / 7 := rfl
  have hpa : p ≤ a := by rw [ha_eq]; linarith
  have ha_half : a ≤ 1 / 2 := by rw [ha_eq]; linarith
  have ha0 : 0 < a := by linarith
  have hderiv_p : HasDerivAt (Gfun p) (Gderiv p p) p :=
    hasDerivAt_Gfun (ne_of_gt hp0) (ne_of_gt (by linarith))
  -- sign of G'' on each piece
  have hsign_left : ∀ r ∈ Set.Ioo 0 a, 0 ≤ Gderiv2 p r := by
    intro r hr
    rw [Gderiv2_eq (ne_of_gt hr.1) (ne_of_gt (by linarith [hr.2, ha_half]))]
    apply div_nonneg _ (mul_nonneg hr.1.le (by linarith [hr.2, ha_half]))
    have hprod : 0 ≤ (r - a) * (r - 1 / 2) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith [hr.2]) (by linarith [hr.2, ha_half])
    nlinarith [hprod]
  have hsign_mid : ∀ r ∈ Set.Ioo a (1 / 2), Gderiv2 p r ≤ 0 := by
    intro r hr
    rw [Gderiv2_eq (ne_of_gt (by linarith [hr.1, ha0]))
      (ne_of_gt (by linarith [hr.2]))]
    apply div_nonpos_of_nonpos_of_nonneg _ (mul_nonneg (by linarith [hr.1, ha0])
      (by linarith [hr.2]))
    have hprod : (r - a) * (r - 1 / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hr.1]) (by linarith [hr.2])
    nlinarith [hprod]
  have hsign_right : ∀ r ∈ Set.Ioo (1 / 2) 1, 0 ≤ Gderiv2 p r := by
    intro r hr
    rw [Gderiv2_eq (ne_of_gt (by linarith [hr.1])) (ne_of_gt (by linarith [hr.2]))]
    apply div_nonneg _ (mul_nonneg (by linarith [hr.1]) (by linarith [hr.2]))
    have hprod : 0 ≤ (r - a) * (r - 1 / 2) :=
      mul_nonneg (by linarith [hr.1, ha_half]) (by linarith [hr.1])
    nlinarith [hprod]
  -- endpoint values at a and 1/2
  have hG_half : 0 ≤ Gfun p (1 / 2) := by
    have h := Gfun_half_nonneg (x := 1 / 2 - p) (by linarith) (by linarith)
    rwa [show (1 / 2 - (1 / 2 - p)) = p by ring_nf] at h
  have hG_a : 0 ≤ Gfun p a := by
    rcases eq_or_lt_of_le hpa with hpa_eq | hpa'
    · rw [← hpa_eq, Gfun_self]
    · have hconv := convexOn_Gfun (p := p) (u := 0) (v := a)
        le_rfl (by linarith [ha_half]) hsign_left
      have hslope := hconv.le_slope_of_hasDerivAt
        (show p ∈ Set.Icc 0 a from ⟨hp0.le, hpa⟩)
        (show a ∈ Set.Icc 0 a from ⟨ha0.le, le_rfl⟩) hpa' hderiv_p
      rw [Gderiv_self, slope_def_field, Gfun_self] at hslope
      have hpos : (0:ℝ) < a - p := by linarith
      have := (div_nonneg_iff).mp (by simpa using hslope)
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  by_cases hqa : q ≤ a
  · -- q ∈ [0, a]: tangent at p
    rcases lt_trichotomy q p with hqp | rfl | hpq
    · have hconv := convexOn_Gfun (p := p) (u := 0) (v := a)
        le_rfl (by linarith [ha_half]) hsign_left
      have hslope := hconv.slope_le_of_hasDerivAt
        (show q ∈ Set.Icc 0 a from ⟨hq0, hqa⟩)
        (show p ∈ Set.Icc 0 a from ⟨hp0.le, hpa⟩) hqp hderiv_p
      rw [Gderiv_self, slope_def_field, Gfun_self] at hslope
      have hpos : (0:ℝ) < p - q := by linarith
      have hdiv : (0 - Gfun p q) / (p - q) ≤ 0 := by simpa using hslope
      have := (div_nonpos_iff).mp hdiv
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    · rw [Gfun_self]
    · have hconv := convexOn_Gfun (p := p) (u := 0) (v := a)
        le_rfl (by linarith [ha_half]) hsign_left
      have hslope := hconv.le_slope_of_hasDerivAt
        (show p ∈ Set.Icc 0 a from ⟨hp0.le, hpa⟩)
        (show q ∈ Set.Icc 0 a from ⟨hq0, hqa⟩) hpq hderiv_p
      rw [Gderiv_self, slope_def_field, Gfun_self] at hslope
      have hpos : (0:ℝ) < q - p := by linarith
      have hdiv : (0:ℝ) ≤ (Gfun p q - 0) / (q - p) := by simpa using hslope
      have := (div_nonneg_iff).mp hdiv
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  · push Not at hqa
    by_cases hqhalf : q ≤ 1 / 2
    · -- q ∈ [a, 1/2]: concavity, endpoints a and 1/2
      have ha_half' : a < 1 / 2 := lt_of_lt_of_le hqa hqhalf
      have hconc := concaveOn_Gfun (p := p) (u := a) (v := 1 / 2)
        ha0.le (by norm_num) hsign_mid
      set w1 := (1 / 2 - q) / (1 / 2 - a) with hw1
      set w2 := (q - a) / (1 / 2 - a) with hw2
      have hden : (0:ℝ) < 1 / 2 - a := by linarith
      have hw1nn : 0 ≤ w1 := div_nonneg (by linarith) hden.le
      have hw2nn : 0 ≤ w2 := div_nonneg (by linarith) hden.le
      have hne1 : (1 / 2 - a) ≠ 0 := ne_of_gt hden
      have hne2 : (1 - a * 2) ≠ 0 := by
        intro h; apply hne1; linarith [h]
      have hne3 : (1 - 2 * a) ≠ 0 := by
        intro h; apply hne1; linarith [h]
      have hwsum : w1 + w2 = 1 := by
        rw [hw1, hw2]
        field_simp [hne1, hne2, hne3]
        ring_nf
      have hcomb : w1 • a + w2 • (1 / 2 : ℝ) = q := by
        rw [hw1, hw2]
        simp only [smul_eq_mul]
        field_simp [hne1, hne2, hne3]
        ring_nf
      have h := hconc.2 (show a ∈ Set.Icc a (1 / 2) from ⟨le_rfl, ha_half⟩)
        (show (1 / 2 : ℝ) ∈ Set.Icc a (1 / 2) from ⟨ha_half, le_rfl⟩)
        hw1nn hw2nn hwsum
      rw [hcomb] at h
      simp only [smul_eq_mul] at h
      have hnn : 0 ≤ w1 * Gfun p a + w2 * Gfun p (1 / 2) :=
        add_nonneg (mul_nonneg hw1nn hG_a) (mul_nonneg hw2nn hG_half)
      linarith
    · -- q ∈ [1/2, 1]: convexity, tangent at 1/2
      push Not at hqhalf
      have hconv := convexOn_Gfun (p := p) (u := 1 / 2) (v := 1)
        (by norm_num) le_rfl hsign_right
      have hderiv_half : HasDerivAt (Gfun p) (Gderiv p (1 / 2)) (1 / 2) :=
        hasDerivAt_Gfun (by norm_num) (by norm_num)
      have hslope := hconv.le_slope_of_hasDerivAt
        (show (1 / 2 : ℝ) ∈ Set.Icc (1 / 2) 1 from ⟨le_rfl, by norm_num⟩)
        (show q ∈ Set.Icc (1 / 2) 1 from ⟨hqhalf.le, hq1⟩) hqhalf hderiv_half
      rw [slope_def_field] at hslope
      have hGderiv_half : 0 ≤ Gderiv p (1 / 2) := by
        have h := Gderiv_half_nonneg (x := 1 / 2 - p) (by linarith) (by linarith)
        rwa [show (1 / 2 - (1 / 2 - p)) = p by ring_nf] at h
      have hpos : (0:ℝ) < q - 1 / 2 := by linarith
      have hmul := (le_div_iff₀ hpos).mp hslope
      have hnn : 0 ≤ Gderiv p (1 / 2) * (q - 1 / 2) :=
        mul_nonneg hGderiv_half hpos.le
      linarith

/-- Full range: symmetry `p ↦ 1-p`, `q ↦ 1-q` reduces to the core case. -/
private lemma Gfun_nonneg {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ Gfun p q := by
  by_cases hp : p ≤ 1 / 2
  · exact Gfun_nonneg_of_le_half hp0 hp hq0 hq1
  · push Not at hp
    have h := Gfun_nonneg_of_le_half (p := 1 - p) (q := 1 - q)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hsymm : Gfun (1 - p) (1 - q) = Gfun p q := by
      unfold Gfun Bterm aOf
      ring_nf
    rwa [hsymm] at h

/-- `Bterm` in the original `x log (x/r) - x + r` form, for `r > 0`. -/
private lemma Bterm_eq {x r : ℝ} (hr : 0 < r) :
    Bterm x r = x * Real.log (x / r) - x + r := by
  by_cases hx : x = 0
  · simp [Bterm, hx]
  · unfold Bterm
    rw [Real.log_div hx (ne_of_gt hr)]
    ring_nf

/-- Claim 1 of the 2026-12-07 codex attempt, `b = 4/7` case, original form:
    for `p ∈ (0,1)`, `q ∈ [0,1]`, `a = 3/14 + (4/7) p`,
    `(q-p)^2 ≤ a * B(q,p) + (1-a) * B(1-q,1-p)` with
    `B(x,r) = x * log (x/r) - x + r`. -/
theorem claim1_b47 {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (q - p) ^ 2 ≤ (3 / 14 + 4 * p / 7) * (q * Real.log (q / p) - q + p)
      + (1 - (3 / 14 + 4 * p / 7))
        * ((1 - q) * Real.log ((1 - q) / (1 - p)) - (1 - q) + (1 - p)) := by
  have h := Gfun_nonneg hp0 hp1 hq0 hq1
  unfold Gfun aOf at h
  rw [Bterm_eq hp0, Bterm_eq (by linarith : (0:ℝ) < 1 - p)] at h
  linarith


open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``claim1_b47] do
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

end InfoTheory.PaperProofs.EssentialMIFourToThree
