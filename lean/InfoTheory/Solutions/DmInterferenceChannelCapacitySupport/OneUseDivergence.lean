import InfoTheory.Core.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Scalar divergence comparison for the rotating Z-interference channel

The even log function gives the relative entropy (in nats) of a symmetric
pair of output probabilities. Its quadratic and quartic bounds imply
the one-use comparison of the two output-divergence formulas.
-/

open Set InfoTheory
open scoped BigOperators

namespace InfoTheory.Solutions.DmInterferenceChannelCapacitySupport

/-- The even part of the relative-entropy integrand at density (1+x). -/
noncomputable def symmetricLogTerm (x : ℝ) : ℝ :=
  ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) / 2

private noncomputable def logSlope (x : ℝ) : ℝ :=
  (Real.log (1 + x) - Real.log (1 - x)) / 2

private theorem hasDerivAt_symmetricLogTerm {x : ℝ} (h : |x| < 1) :
    HasDerivAt symmetricLogTerm (logSlope x) x := by
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  have ha : 1 + x ≠ 0 := by linarith
  have hb : 1 - x ≠ 0 := by linarith
  have hp : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
  have hm : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
  convert ((hp.mul (hp.log ha)).add (hm.mul (hm.log hb))).div_const 2 using 1
  · funext t
    simp [symmetricLogTerm, Pi.add_apply, Pi.mul_apply, div_eq_mul_inv]
  · unfold logSlope
    field_simp [ha, hb]
    ring

private theorem hasDerivAt_logSlope {x : ℝ} (h : |x| < 1) :
    HasDerivAt logSlope (1 / (1 - x ^ 2)) x := by
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  have ha : 1 + x ≠ 0 := by linarith
  have hb : 1 - x ≠ 0 := by linarith
  have hp : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
  have hm : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
  have hsq : 1 - x ^ 2 ≠ 0 := by
    rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring]
    exact mul_ne_zero ha hb
  convert ((hp.log ha).sub (hm.log hb)).div_const 2 using 1
  · funext t
    simp [logSlope, Pi.sub_apply, div_eq_mul_inv]
  · field_simp [ha, hb, hsq]
    ring

private theorem nonneg_of_secondDerivative {a : ℝ} (ha : 0 ≤ a)
    {f f' f'' : ℝ → ℝ} (h0 : f 0 = 0) (h0' : f' 0 = 0)
    (hf : ∀ t ∈ Icc 0 a, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc 0 a, HasDerivAt f' (f'' t) t)
    (h : ∀ t ∈ Icc 0 a, 0 ≤ f'' t) :
    0 ≤ f a := by
  have mono_of_derivative {g g' : ℝ → ℝ}
      (hg : ∀ t ∈ Icc 0 a, HasDerivAt g (g' t) t)
      (hgn : ∀ t ∈ Icc 0 a, 0 ≤ g' t) : MonotoneOn g (Icc 0 a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hg t (interior_subset ht)).deriv]
    exact hgn t (interior_subset ht)
  have hzero : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha⟩
  have hmono' := mono_of_derivative hf' h
  have hn' : ∀ t ∈ Icc 0 a, 0 ≤ f' t := fun t ht => by
    simpa only [h0'] using hmono' hzero ht ht.1
  simpa only [h0] using (mono_of_derivative hf hn') hzero ⟨ha, le_rfl⟩ ha

private theorem symmetricLogTerm_nonneg_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    x ^ 2 / 2 + x ^ 4 / 12 ≤ symmetricLogTerm x ∧
    symmetricLogTerm x ≤ x ^ 2 / 2 + x ^ 4 / (12 * (1 - x ^ 2)) := by
  let polynomial := fun (c t : ℝ) => t ^ 2 / 2 + c * t ^ 4 / 12
  let slope := fun (c t : ℝ) => t + c * t ^ 3 / 3
  have hp (c t : ℝ) : HasDerivAt (polynomial c) (slope c t) t := by
    convert (((hasDerivAt_id t).pow 2).div_const 2).add
      ((((hasDerivAt_id t).pow 4).const_mul c).div_const 12) using 1
    · funext u
      simp [polynomial, Pi.add_apply, div_eq_mul_inv]
    · simp [slope]
      ring
  have hq (c t : ℝ) : HasDerivAt (slope c) (1 + c * t ^ 2) t := by
    convert (hasDerivAt_id t).add
      ((((hasDerivAt_id t).pow 3).const_mul c).div_const 3) using 1
    · funext u
      simp [slope, Pi.add_apply, div_eq_mul_inv]
    · simp
      ring
  have hX : 0 < 1 - x ^ 2 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < 1 + x by linarith)]
  have hT (t : ℝ) (ht : t ∈ Icc 0 x) : |t| < 1 := by
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans_lt h1
  have hpos (t : ℝ) (ht : t ∈ Icc 0 x) : 0 < 1 - t ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ x + t by linarith [ht.1])]
  have hl : 0 ≤ symmetricLogTerm x - polynomial 1 x := by
    apply nonneg_of_secondDerivative h0 (f' := fun t => logSlope t - slope 1 t)
      (f'' := fun t => 1 / (1 - t ^ 2) - (1 + 1 * t ^ 2))
    · simp [symmetricLogTerm, polynomial]
    · simp [logSlope, slope]
    · exact fun t ht => (hasDerivAt_symmetricLogTerm (hT t ht)).sub (hp _ t)
    · exact fun t ht => (hasDerivAt_logSlope (hT t ht)).sub (hq _ t)
    · intro t ht
      apply sub_nonneg.mpr
      rw [le_div_iff₀ (hpos t ht)]
      nlinarith [sq_nonneg (t ^ 2)]
  let c := (1 - x ^ 2)⁻¹
  have hu : 0 ≤ polynomial c x - symmetricLogTerm x := by
    apply nonneg_of_secondDerivative h0 (f' := fun t => slope c t - logSlope t)
      (f'' := fun t => 1 + c * t ^ 2 - 1 / (1 - t ^ 2))
    · simp [symmetricLogTerm, polynomial]
    · simp [logSlope, slope]
    · exact fun t ht => (hp _ t).sub (hasDerivAt_symmetricLogTerm (hT t ht))
    · exact fun t ht => (hq _ t).sub (hasDerivAt_logSlope (hT t ht))
    · intro t ht
      have hinv : (1 - t ^ 2)⁻¹ ≤ c := by
        apply inv_anti₀ hX
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ x + t by linarith [ht.1])]
      have hsplit : 1 / (1 - t ^ 2) = 1 + (1 - t ^ 2)⁻¹ * t ^ 2 := by
        field_simp [(hpos t ht).ne']
        ring
      rw [hsplit]
      exact sub_nonneg.mpr (add_le_add_right (mul_le_mul_of_nonneg_right hinv (sq_nonneg t)) 1)
  constructor
  · simpa only [polynomial, one_mul] using sub_nonneg.mp hl
  · simpa only [polynomial, c, div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
      using sub_nonneg.mp hu

/-- The exact quadratic term with two-sided quartic remainder bounds. -/
theorem symmetricLogTerm_bounds {x : ℝ} (h : |x| < 1) :
    x ^ 2 / 2 + x ^ 4 / 12 ≤ symmetricLogTerm x ∧
    symmetricLogTerm x ≤ x ^ 2 / 2 + x ^ 4 / (12 * (1 - x ^ 2)) := by
  have heven (t : ℝ) : symmetricLogTerm (-t) = symmetricLogTerm t := by
    unfold symmetricLogTerm
    rw [show 1 + -t = 1 - t by ring, sub_neg_eq_add, add_comm]
  have h' := symmetricLogTerm_nonneg_bounds (abs_nonneg x) h
  rcases le_total 0 x with hx | hx
  · rwa [abs_of_nonneg hx] at h'
  · have hs : (-x) ^ 2 = x ^ 2 := by ring
    have hq : (-x) ^ 4 = x ^ 4 := by ring
    rwa [abs_of_nonpos hx, hs, hq, heven] at h'

private theorem symmetricLogTerm_le_of_sq_le_half {x : ℝ}
    (hx : |x| < 1) (hx₂ : x ^ 2 ≤ 1 / 2) :
    symmetricLogTerm x ≤ x ^ 2 / 2 + x ^ 4 / 6 := by
  refine (symmetricLogTerm_bounds hx).2.trans (add_le_add_right ?_ _)
  apply div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

/-- The quartic remainder for the erased output dominates the remainder for the rotated output.
    The variables are the signed density offsets on the two coordinate axes. -/
theorem oneUseDivergence_formula_gap {x y u v : ℝ}
    (hx : |x| < 1) (hy : |y| < 1) (hu : |u| < 1) (hv : |v| < 1)
    (hu₂ : u ^ 2 ≤ 1 / 2) (hv₂ : v ^ 2 ≤ 1 / 2)
    (hn : u ^ 2 + v ^ 2 ≤ (x ^ 2 + y ^ 2) / 4) :
    (x ^ 2 + y ^ 2) / 16 - (u ^ 2 + v ^ 2) / 4 ≤
      (symmetricLogTerm x + symmetricLogTerm y) / 8 -
        (symmetricLogTerm u + symmetricLogTerm v) / 2 := by
  have hB : (x ^ 2 + y ^ 2) / 16 + (x ^ 2 + y ^ 2) ^ 2 / 192 ≤
      (symmetricLogTerm x + symmetricLogTerm y) / 8 := by
    nlinarith [(symmetricLogTerm_bounds hx).1, (symmetricLogTerm_bounds hy).1,
      sq_nonneg (x ^ 2 - y ^ 2)]
  have hA : (symmetricLogTerm u + symmetricLogTerm v) / 2 ≤
      (u ^ 2 + v ^ 2) / 4 + (x ^ 2 + y ^ 2) ^ 2 / 192 := by
    have hn' := pow_le_pow_left₀ (add_nonneg (sq_nonneg u) (sq_nonneg v)) hn 2
    nlinarith [symmetricLogTerm_le_of_sq_le_half hu hu₂,
      symmetricLogTerm_le_of_sq_le_half hv hv₂, mul_nonneg (sq_nonneg u) (sq_nonneg v)]
  linarith

private def axisOffset (x y : ℝ) (i : Bool × Bool) : ℝ :=
  if i.1 then (if i.2 then y else -y) else (if i.2 then x else -x)

private theorem abs_axisOffset_lt_one {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1)
    (i : Bool × Bool) : |axisOffset x y i| < 1 := by
  rcases i with ⟨a, b⟩
  cases a <;> cases b <;> simpa [axisOffset] using (by first | exact hx | exact hy)

private theorem axisOffset_pos {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1)
    (i : Bool × Bool) : 0 < 1 + axisOffset x y i := by
  linarith [(abs_lt.mp (abs_axisOffset_lt_one hx hy i)).1]

/-- Law on the four signed coordinate axes, with density `1 ± x` or `1 ± y`
    relative to the uniform law. -/
noncomputable def axisLaw (x y : ℝ) (hx : |x| < 1) (hy : |y| < 1) : ProbDist (Bool × Bool) where
  pmf := fun i => (1 + axisOffset x y i) / 4
  nonneg := fun i => div_nonneg (axisOffset_pos hx hy i).le (by norm_num)
  sum_one := by
    simp [Fintype.sum_prod_type, axisOffset]
    ring

/-- The observed symbol is erased with probability three quarters. -/
noncomputable def erasedAxisLaw (x y : ℝ) (hx : |x| < 1) (hy : |y| < 1) :
    ProbDist (Option (Bool × Bool)) where
  pmf
    | none => 3 / 4
    | some i => (axisLaw x y hx hy).pmf i / 4
  nonneg := fun i => by
    cases i with
    | none => norm_num
    | some b => exact div_nonneg ((axisLaw x y hx hy).nonneg b) (by norm_num)
  sum_one := by
    rw [Fintype.sum_option]
    change 3 / 4 + (∑ i, (axisLaw x y hx hy).pmf i / 4) = 1
    rw [← Finset.sum_div, (axisLaw x y hx hy).sum_one]
    norm_num

theorem axisLaw_pos {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) (i : Bool × Bool) :
    0 < (axisLaw x y hx hy).pmf i :=
  div_pos (axisOffset_pos hx hy i) (by norm_num)

theorem erasedAxisLaw_pos {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1)
    (i : Option (Bool × Bool)) : 0 < (erasedAxisLaw x y hx hy).pmf i := by
  cases i with
  | none => norm_num [erasedAxisLaw]
  | some b => exact div_pos (axisLaw_pos hx hy b) (by norm_num)

private theorem axisLaw_kl_term (x y : ℝ) (hx : |x| < 1) (hy : |y| < 1)
    (i : Bool × Bool) :
    (if (axisLaw x y hx hy).pmf i ≤ 0 then 0 else
      (axisLaw x y hx hy).pmf i * log2
        ((axisLaw x y hx hy).pmf i /
          (axisLaw 0 0 (by norm_num) (by norm_num)).pmf i)) =
      (1 + axisOffset x y i) / 4 * (Real.log (1 + axisOffset x y i) / Real.log 2) := by
  have hzero : axisOffset 0 0 i = 0 := by simp [axisOffset, ite_self]
  have hpos : 0 < (1 + axisOffset x y i) / 4 := div_pos (axisOffset_pos hx hy i) (by norm_num)
  change (if (1 + axisOffset x y i) / 4 ≤ 0 then 0 else _ ) = _
  rw [ite_eq_right (not_le.mpr hpos)]
  simp only [axisLaw, hzero, add_zero, log2]
  ring_nf

/-- Divergence of the four-point law from the uniform reference, in nats. -/
theorem axisLaw_kl_nats (x y : ℝ) (hx : |x| < 1) (hy : |y| < 1) :
    klDivergence (axisLaw x y hx hy) (axisLaw 0 0 (by norm_num) (by norm_num)) *
        Real.log 2 =
      (symmetricLogTerm x + symmetricLogTerm y) / 2 := by
  unfold klDivergence
  simp_rw [axisLaw_kl_term]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, axisOffset, Bool.false_eq_true,
    ↓reduceIte, symmetricLogTerm]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  ring_nf

/-- Erasure dilutes divergence from the matching reference by a factor of four. -/
theorem erasedAxisLaw_kl_nats (x y : ℝ) (hx : |x| < 1) (hy : |y| < 1) :
    klDivergence (erasedAxisLaw x y hx hy) (erasedAxisLaw 0 0 (by norm_num) (by norm_num)) *
        Real.log 2 =
      (symmetricLogTerm x + symmetricLogTerm y) / 8 := by
  have hnone : (3 / 4 : ℝ) * log2 ((3 / 4) / (3 / 4)) = 0 := by norm_num [log2]
  have hterm (i : Bool × Bool) :
      (if (erasedAxisLaw x y hx hy).pmf (some i) ≤ 0 then 0 else
        (erasedAxisLaw x y hx hy).pmf (some i) * log2
          ((erasedAxisLaw x y hx hy).pmf (some i) /
            (erasedAxisLaw 0 0 (by norm_num) (by norm_num)).pmf (some i))) =
      (if (axisLaw x y hx hy).pmf i ≤ 0 then 0 else
        (axisLaw x y hx hy).pmf i * log2
          ((axisLaw x y hx hy).pmf i /
            (axisLaw 0 0 (by norm_num) (by norm_num)).pmf i)) / 4 := by
    rw [ite_eq_right (not_le.mpr (erasedAxisLaw_pos hx hy (some i))),
      ite_eq_right (not_le.mpr (axisLaw_pos hx hy i))]
    dsimp only [erasedAxisLaw]
    rw [div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0)]
    ring
  have hkl : klDivergence (erasedAxisLaw x y hx hy)
        (erasedAxisLaw 0 0 (by norm_num) (by norm_num)) =
      klDivergence (axisLaw x y hx hy) (axisLaw 0 0 (by norm_num) (by norm_num)) / 4 := by
    unfold klDivergence
    rw [Fintype.sum_option]
    simp_rw [hterm]
    simp only [erasedAxisLaw, show ¬ (3 / 4 : ℝ) ≤ 0 by norm_num,
      ↓reduceIte, hnone, zero_add, Finset.sum_div]
  rw [hkl, div_mul_eq_mul_div, axisLaw_kl_nats]
  ring

/-- One-use divergence gap for the two output laws, after conversion from bits to nats.
    In the rotating channel, the erased offsets are (2dm) and the four-output
    offsets are (d
ho Rm), so their squared norms obey the displayed relation. -/
theorem oneUseDivergence_gap {x y u v ρ : ℝ}
    (hx : |x| < 1) (hy : |y| < 1) (hu : |u| < 1) (hv : |v| < 1)
    (hu₂ : u ^ 2 ≤ 1 / 2) (hv₂ : v ^ 2 ≤ 1 / 2)
    (hρ : ρ ^ 2 ≤ 1) (hrot : u ^ 2 + v ^ 2 = ρ ^ 2 * (x ^ 2 + y ^ 2) / 4) :
    (1 - ρ ^ 2) * (x ^ 2 + y ^ 2) / 16 ≤
      (klDivergence (erasedAxisLaw x y hx hy) (erasedAxisLaw 0 0 (by norm_num) (by norm_num)) -
        klDivergence (axisLaw u v hu hv) (axisLaw 0 0 (by norm_num) (by norm_num))) *
          Real.log 2 := by
  have hn : u ^ 2 + v ^ 2 ≤ (x ^ 2 + y ^ 2) / 4 := by
    rw [hrot]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (add_nonneg (sq_nonneg x) (sq_nonneg y)) hρ) (by norm_num)
  rw [sub_mul (klDivergence _ _) (klDivergence _ _) (Real.log 2),
    erasedAxisLaw_kl_nats, axisLaw_kl_nats]
  linarith [oneUseDivergence_formula_gap hx hy hu hv hu₂ hv₂ hn]

run_cmd do
  for result in #[``symmetricLogTerm, ``symmetricLogTerm_bounds, ``oneUseDivergence_formula_gap,
      ``axisLaw, ``erasedAxisLaw, ``axisLaw_pos, ``erasedAxisLaw_pos,
      ``axisLaw_kl_nats, ``erasedAxisLaw_kl_nats,
      ``oneUseDivergence_gap] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DmInterferenceChannelCapacitySupport
