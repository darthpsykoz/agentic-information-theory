import InfoTheory.PaperProofs.HolderKlRadiusThresholdSupport.OrderOne
import Mathlib.Analysis.Calculus.Taylor

/-!
# Signed Taylor mass bound for one-dimensional Hölder densities

Keeping the Taylor polynomial in the integrated remainder bound gives a signed
constraint on the derivatives at each point, including points where the density
is positive. This is the starting point for regularity estimates near the
critical radius.
-/

open MeasureTheory Set
open scoped BigOperators

namespace InfoTheory.Solutions.NonparametricHolderKlRiskLogGap

open InfoTheory.PaperProofs.HolderKlRadiusThreshold

private theorem continuous_taylor_eval (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    Continuous (taylorWithinEval f k (Icc 0 1) x) := by
  change Continuous (fun y => taylorWithinEval f k (Icc 0 1) x y)
  simp_rw [taylor_within_apply, smul_eq_mul]
  fun_prop

/-- The sharp Hölder Taylor remainder after subtracting the polynomial of
degree `k`, with derivatives taken within the closed unit interval. -/
theorem taylor_remainder_holder {α L : ℝ} (hα : 0 < α) {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc 0 1))
    (hH : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin k f (Icc 0 1) u - iteratedDerivWithin k f (Icc 0 1) v| ≤
        L * |u - v| ^ α)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |f y - taylorWithinEval f k (Icc 0 1) x y| ≤
      L / risingFrom α k * |y - x| ^ (α + k) := by
  induction k generalizing f y with
  | zero =>
    simpa [risingFrom] using hH y hy x hx
  | succ k ih =>
    have hR := risingFrom_pos hα k
    have hαk : 0 ≤ α + (k : ℝ) := by positivity
    have hf' : ContDiffOn ℝ k (derivWithin f (Icc 0 1)) (Icc 0 1) :=
      hf.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_cast)
    have hH' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        |iteratedDerivWithin k (derivWithin f (Icc 0 1)) (Icc 0 1) u -
          iteratedDerivWithin k (derivWithin f (Icc 0 1)) (Icc 0 1) v| ≤
          L * |u - v| ^ α := by
      simpa only [iteratedDerivWithin_succ'] using hH
    have h := abs_le_of_deriv_le (h := fun t => f t - taylorWithinEval f (k + 1) (Icc 0 1) x t)
      (h' := fun t => derivWithin f (Icc 0 1) t -
        taylorWithinEval (derivWithin f (Icc 0 1)) k (Icc 0 1) x t)
      (K := L / risingFrom α k) hαk hx
      (hf.continuousOn.sub (continuous_taylor_eval f (k + 1) x).continuousOn)
      (fun t ht => by
        have hd := hasDerivAt_iteratedDerivWithin hf (j := 0) (by omega) ht
        simp only [iteratedDerivWithin_zero, zero_add, iteratedDerivWithin_one] at hd
        exact hd.sub (hasDerivAt_taylorWithinEval_succ f k))
      (fun t ht => ih hf' hH' (Ioo_subset_Icc_self ht)) (by simp) y hy
    refine h.trans (le_of_eq ?_)
    rw [show α + (↑(k + 1) : ℝ) = α + (k : ℝ) + 1 by push_cast; ring]
    have hprod : risingFrom α (k + 1) = risingFrom α k * (α + (k : ℝ) + 1) :=
      Finset.prod_range_succ _ k
    rw [hprod]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- The coefficient multiplying the j-th derivative in the Taylor
polynomial integrated over the unit interval. -/
noncomputable def taylorMassWeight (j : ℕ) (x : ℝ) : ℝ :=
  ((1 - x) ^ (j + 1) - (-x) ^ (j + 1)) / (Nat.factorial (j + 1) : ℝ)

private theorem integral_taylor_eval (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    (∫ y in (0 : ℝ)..1, taylorWithinEval f k (Icc 0 1) x y) =
      ∑ j ∈ Finset.range (k + 1), taylorMassWeight j x * iteratedDerivWithin j f (Icc 0 1) x := by
  simp_rw [taylor_within_apply, smul_eq_mul]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun z : ℝ => z ^ j), integral_pow]
    unfold taylorMassWeight
    rw [zero_sub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro j _
    exact (show Continuous (fun y => ((Nat.factorial j : ℝ)⁻¹ * (y - x) ^ j) *
      iteratedDerivWithin j f (Icc 0 1) x) by fun_prop).intervalIntegrable _ _

/-- Integrating the sharp Taylor bound retains the signed derivative sum at
every center, including centers where the density is positive. -/
theorem signed_taylor_mass {α L : ℝ} (hα : 0 < α) {k : ℕ} {f : ℝ → ℝ}
    (hf : IsHolderProfile k α L f) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    1 ≤ (∑ j ∈ Finset.range (k + 1),
      taylorMassWeight j x * iteratedDerivWithin j f (Icc 0 1) x) +
      L / ((α + k + 1) * risingFrom α k) * boundaryMass (α + k + 1) x := by
  have hβ : 0 < α + (k : ℝ) := by positivity
  have hcont : Continuous fun y : ℝ => |y - x| ^ (α + (k : ℝ)) :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const (fun _ => Or.inr hβ.le)
  have hpoly := (continuous_taylor_eval f k x).intervalIntegrable (μ := volume) 0 1
  have hrem : IntervalIntegrable (fun y : ℝ => L / risingFrom α k * |y - x| ^ (α + (k : ℝ)))
      volume 0 1 :=
    (continuous_const.mul hcont).intervalIntegrable _ _
  have hle := intervalIntegral.integral_mono_on zero_le_one
    (hf.contDiff.continuousOn.intervalIntegrable_of_Icc zero_le_one) (hpoly.add hrem) (fun y hy => by
      have h := (le_abs_self _).trans (taylor_remainder_holder hα hf.contDiff hf.holder hx hy)
      linarith)
  rw [hf.integral, intervalIntegral.integral_add hpoly hrem, integral_taylor_eval,
    intervalIntegral.integral_const_mul, integral_abs_sub_rpow hβ hx] at hle
  unfold boundaryMass
  convert hle using 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- At radius at most `(1 + s)` times the critical radius, the signed jet
controls the distance to the nearer endpoint up to the additive loss `s`. -/
theorem signed_taylor_mass_near_critical {α L s : ℝ} (hα : 0 < α) (hs : 0 ≤ s)
    {k : ℕ} {f : ℝ → ℝ} (hf : IsHolderProfile k α L f)
    (hL : L ≤ (1 + s) * ((α + k + 1) * risingFrom α k))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (1 - (1 / 2 : ℝ) ^ (α + k)) * min x (1 - x) - s ≤
      ∑ j ∈ Finset.range (k + 1), taylorMassWeight j x * iteratedDerivWithin j f (Icc 0 1) x := by
  have hβ : 0 < α + (k : ℝ) := by positivity
  have hR := risingFrom_pos hα k
  have hgap := le_one_sub_boundaryMass (q := α + k + 1) (by linarith) hx
  rw [add_sub_cancel_right] at hgap
  have hc : 0 ≤ 1 - (1 / 2 : ℝ) ^ (α + k) :=
    sub_nonneg.mpr (Real.rpow_le_one (by norm_num) (by norm_num) hβ.le)
  have hM1 : boundaryMass (α + k + 1) x ≤ 1 := by
    have := mul_nonneg hc (le_min hx.1 (sub_nonneg.mpr hx.2))
    linarith
  have hratio : L / ((α + k + 1) * risingFrom α k) ≤ 1 + s :=
    (div_le_iff₀ (by positivity)).2 hL
  have hmass := signed_taylor_mass hα hf hx
  have hrad := mul_le_mul_of_nonneg_right hratio (boundaryMass_nonneg (q := α + k + 1) hx)
  have hexcess := mul_le_mul_of_nonneg_left hM1 hs
  linarith [show (1 + s) * boundaryMass (α + k + 1) x =
    boundaryMass (α + k + 1) x + s * boundaryMass (α + k + 1) x by ring]

/-- Each integrated Taylor weight has magnitude at most one on `[0,1]`. -/
theorem abs_taylorMassWeight_le_one (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |taylorMassWeight j x| ≤ 1 := by
  have hx' : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hs : 1 ≤ j + 1 := by omega
  have ha := pow_le_pow_of_le_one hx' (by linarith [hx.1]) hs
  have hb := pow_le_pow_of_le_one hx.1 hx.2 hs
  rw [pow_one] at ha hb
  have hden : (1 : ℝ) ≤ (Nat.factorial (j + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (j + 1)
  rw [taylorMassWeight, abs_div, abs_of_pos (by linarith : 0 < (Nat.factorial (j + 1) : ℝ)),
    div_le_iff₀ (by linarith), one_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (pow_nonneg hx' _), abs_pow, abs_neg, abs_of_nonneg hx.1]
  linarith

/-- Some derivative is large whenever the distance to the nearer endpoint
makes the signed lower bound positive. The bound also applies when that
lower bound is nonpositive. -/
theorem exists_large_derivative_near_critical {α L s : ℝ} (hα : 0 < α) (hs : 0 ≤ s)
    {k : ℕ} {f : ℝ → ℝ} (hf : IsHolderProfile k α L f)
    (hL : L ≤ (1 + s) * ((α + k + 1) * risingFrom α k))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ j ≤ k, ((1 - (1 / 2 : ℝ) ^ (α + k)) * min x (1 - x) - s) / (k + 1) ≤
      |iteratedDerivWithin j f (Icc 0 1) x| := by
  let D := fun j => iteratedDerivWithin j f (Icc 0 1) x
  let B := (1 - (1 / 2 : ℝ) ^ (α + k)) * min x (1 - x) - s
  change ∃ j ≤ k, B / (k + 1) ≤ |D j|
  by_contra! h
  have hsum : (∑ j ∈ Finset.range (k + 1), taylorMassWeight j x * D j) <
      ∑ _j ∈ Finset.range (k + 1), B / ((k : ℝ) + 1) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ ?_
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc
      _ ≤ |taylorMassWeight j x * D j| := le_abs_self _
      _ ≤ |D j| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_taylorMassWeight_le_one j hx)
      _ < _ := h j hjk
  have heq : (∑ _j ∈ Finset.range (k + 1), B / ((k : ℝ) + 1)) = B := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [heq] at hsum
  exact hsum.not_ge (signed_taylor_mass_near_critical hα hs hf hL hx)

/-- On a short interval where some derivative has magnitude at least `threshold`
at every point, a single order has magnitude at least `threshold / 2` throughout.
Only the derivatives below the top order need a Lipschitz bound. -/
theorem exists_uniform_large_derivative_on_short_interval {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc 0 1)) {a b M threshold : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hthreshold : 0 ≤ threshold) (hshort : M * (b - a) ≤ threshold / 2)
    (hM : ∀ j < k, ∀ x ∈ Ioo a b, |iteratedDerivWithin (j + 1) f (Icc 0 1) x| ≤ M)
    (hlarge : ∀ x ∈ Icc a b, ∃ j ≤ k, threshold ≤ |iteratedDerivWithin j f (Icc 0 1) x|) :
    ∃ j ≤ k, ∀ x ∈ Icc a b, threshold / 2 ≤ |iteratedDerivWithin j f (Icc 0 1) x| := by
  by_cases h : ∃ j < k, ∃ y ∈ Icc a b, threshold ≤ |iteratedDerivWithin j f (Icc 0 1) y|
  · obtain ⟨j, hj, y, hy, hjy⟩ := h
    let D := iteratedDerivWithin j f (Icc 0 1)
    have hc := hf.continuousOn_iteratedDerivWithin (m := j) (by exact_mod_cast hj.le)
      (uniqueDiffOn_Icc zero_lt_one)
    have key {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u < v) :
        |D v - D u| ≤ threshold / 2 := by
      obtain ⟨z, hz, hzEq⟩ := exists_hasDerivAt_eq_slope D
        (iteratedDerivWithin (j + 1) f (Icc 0 1)) huv
        (hc.mono (Icc_subset_Icc (ha.trans hu.1) (hv.2.trans hb)))
        (fun t ht => hasDerivAt_iteratedDerivWithin hf hj
          ⟨lt_of_le_of_lt (ha.trans hu.1) ht.1, lt_of_lt_of_le ht.2 (hv.2.trans hb)⟩)
      have hzM := hM j hj z ⟨lt_of_le_of_lt hu.1 hz.1, lt_of_lt_of_le hz.2 hv.2⟩
      have hM0 := (abs_nonneg _).trans hzM
      rw [hzEq, abs_div, abs_of_pos (sub_pos.mpr huv), div_le_iff₀ (sub_pos.mpr huv)] at hzM
      exact hzM.trans ((mul_le_mul_of_nonneg_left (by linarith [hu.1, hv.2]) hM0).trans hshort)
    refine ⟨j, hj.le, fun x hx => ?_⟩
    have hdiff : |D y - D x| ≤ threshold / 2 := by
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact key hx hy hxy
      · simp; linarith
      · rw [abs_sub_comm]
        exact key hy hx hyx
    have htriangle : |D y| ≤ |D y - D x| + |D x| := by
      calc
        |D y| = |(D y - D x) + D x| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
    change threshold ≤ |D y| at hjy
    change threshold / 2 ≤ |D x|
    linarith
  · refine ⟨k, le_rfl, fun x hx => ?_⟩
    obtain ⟨j, hj, hJ⟩ := hlarge x hx
    have hjk : j = k := (hj.lt_or_eq.resolve_left fun hj' => h ⟨j, hj', x, hx, hJ⟩)
    rw [hjk] at hJ
    linarith

run_cmd do
  for result in #[``continuous_taylor_eval, ``taylor_remainder_holder, ``taylorMassWeight,
      ``integral_taylor_eval, ``signed_taylor_mass, ``signed_taylor_mass_near_critical,
      ``abs_taylorMassWeight_le_one, ``exists_large_derivative_near_critical,
      ``exists_uniform_large_derivative_on_short_interval] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.NonparametricHolderKlRiskLogGap
