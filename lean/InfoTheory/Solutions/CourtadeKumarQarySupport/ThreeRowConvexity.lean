import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace InfoTheory.Solutions.CourtadeKumarQarySupport

open scoped BigOperators Topology
open Set

private theorem logSlopeComparison {x d e A B t : ℝ}
    (hx : 0 ≤ x) (hd : 0 < d) (he : 0 < e) (hB : 0 < B) (hAB : B ≤ A)
    (ht : 0 < t) (harea : d * (A - B) ≤ t * (x + B)) :
    0 < (Real.log (x + d + A + t) - Real.log (x + A)) / d -
          (Real.log (x + d + e + A + t) - Real.log (x + d + A + t)) / e -
        ((Real.log (x + d + B) - Real.log (x + B)) / d -
          (Real.log (x + d + e + B + t) - Real.log (x + d + B)) / e) := by
  have hA : 0 < A := hB.trans_le hAB
  have hxA : 0 < x + A := by positivity
  have hxB : 0 < x + B := by positivity
  have hyA : 0 < x + d + A + t := by positivity
  have hyB : 0 < x + d + B := by positivity
  have hzA : 0 < x + d + e + A + t := by positivity
  have hzB : 0 < x + d + e + B + t := by positivity
  have hfirst : (x + d + B) / (x + B) ≤ (x + d + A + t) / (x + A) := by
    apply (div_le_div_iff₀ hxB hxA).2
    nlinarith only [harea]
  have hsecond : (x + d + e + A + t) / (x + d + A + t) <
      (x + d + e + B + t) / (x + d + B) := by
    have hgap : 0 < (A - B + t) * e := mul_pos (by linarith) he
    have hjump : 0 < t * (x + d + A + t) := mul_pos ht hyA
    apply (div_lt_div_iff₀ hyA hyB).2
    nlinarith only [hgap, hjump]
  have hfirstLog := Real.strictMonoOn_log.monotoneOn
    (show (x + d + B) / (x + B) ∈ Ioi (0 : ℝ) from div_pos hyB hxB)
    (show (x + d + A + t) / (x + A) ∈ Ioi (0 : ℝ) from div_pos hyA hxA) hfirst
  have hsecondLog := Real.strictMonoOn_log
    (show (x + d + e + A + t) / (x + d + A + t) ∈ Ioi (0 : ℝ) from div_pos hzA hyA)
    (show (x + d + e + B + t) / (x + d + B) ∈ Ioi (0 : ℝ) from div_pos hzB hyB) hsecond
  rw [Real.log_div hyB.ne' hxB.ne', Real.log_div hyA.ne' hxA.ne'] at hfirstLog
  rw [Real.log_div hzA.ne' hyA.ne', Real.log_div hzB.ne' hyB.ne'] at hsecondLog
  linarith only [div_le_div_of_nonneg_right hfirstLog hd.le,
    div_lt_div_of_pos_right hsecondLog he]

/-- The mixed logarithmic term from varying three consecutive staircase row weights is
strictly positive. The two strip offsets are U + D and V + D. The mean bounds
the middle row contribution (x + d) * (U - V). -/
theorem threeRow_logSlope_pos {x d e D U V t p : ℝ}
    (hx : 0 ≤ x) (hd : 0 < d) (he : 0 < e) (hD : 0 < D)
    (hV : 0 ≤ V) (hVU : V ≤ U) (ht : 0 < t)
    (hmean : (x + d) * (U - V) ≤ p) (hoffset : p ≤ t * D) :
    0 < (Real.log (x + d + (U + D) + t) - Real.log (x + (U + D))) / d -
          (Real.log (x + d + e + (U + D) + t) -
            Real.log (x + d + (U + D) + t)) / e -
        ((Real.log (x + d + (V + D)) - Real.log (x + (V + D))) / d -
          (Real.log (x + d + e + (V + D) + t) -
            Real.log (x + d + (V + D))) / e) := by
  apply logSlopeComparison hx hd he (by positivity) (by linarith) ht
  have hmiddle : 0 ≤ x * (U - V) := mul_nonneg hx (sub_nonneg.mpr hVU)
  have hbottom : 0 ≤ t * (x + V) := by positivity
  nlinarith only [hmean, hoffset, hmiddle, hbottom]


private noncomputable def affineAt (a b u : ℝ) : ℝ := a + b * u

private theorem affineAt_hasDeriv (a b u : ℝ) :
    HasDerivAt (affineAt a b) b u := by
  convert ((hasDerivAt_id u).const_mul b).const_add a using 1
  · rfl
  · exact (mul_one b).symm

private noncomputable def weightedEntropy (w v a b u : ℝ) : ℝ :=
  affineAt w v u * (affineAt a b u * Real.log (affineAt a b u))

private noncomputable def weightedEntropySlope (w v a b u : ℝ) : ℝ :=
  v * (affineAt a b u * Real.log (affineAt a b u)) +
    b * (affineAt w v u * (Real.log (affineAt a b u) + 1))

private theorem weightedEntropy_hasDeriv {w v a b u : ℝ} (hu : 0 < affineAt a b u) :
    HasDerivAt (weightedEntropy w v a b) (weightedEntropySlope w v a b u) u := by
  have hφ := (Real.hasDerivAt_mul_log hu.ne').comp u (affineAt_hasDeriv a b u)
  convert (affineAt_hasDeriv w v u).mul hφ using 1
  · rfl
  · unfold weightedEntropySlope
    dsimp only [Function.comp_apply]
    ring

private theorem weightedEntropySlope_hasDeriv {w v a b u : ℝ} (hu : 0 < affineAt a b u) :
    HasDerivAt (weightedEntropySlope w v a b)
      (2 * b * v * (Real.log (affineAt a b u) + 1) +
        b ^ 2 * (affineAt w v u / affineAt a b u)) u := by
  have hφ := (Real.hasDerivAt_mul_log hu.ne').comp u (affineAt_hasDeriv a b u)
  have hlog := ((Real.hasDerivAt_log hu.ne').comp u (affineAt_hasDeriv a b u)).add_const 1
  have h := (hφ.const_mul v).add (((affineAt_hasDeriv w v u).mul hlog).const_mul b)
  convert h using 1
  · rfl
  · dsimp only [Function.comp_apply]
    ring

/-- Slopes of the weights at the three consecutive heights. -/
noncomputable def rowDirection (d e : ℝ) : Fin 3 → ℝ :=
  ![-(1 / d), 1 / d + 1 / e, -(1 / e)]

private noncomputable def leftBase (x d e t A : ℝ) : Fin 3 → ℝ :=
  ![x + A, x + d + A + t, x + d + e + A + t]

private noncomputable def rightBase (x d e t B : ℝ) : Fin 3 → ℝ :=
  ![x + B, x + d + B, x + d + e + B + t]

/-- Contribution of the three varying rows in the two strips of widths d and e.
The posteriors are divided by the common positive factor r(1-r). -/
noncomputable def threeRowCost (x d e t A B : ℝ) (w : Fin 3 → ℝ) (u : ℝ) : ℝ :=
  d * ∑ i, weightedEntropy (w i) (rowDirection d e i) (leftBase x d e t A i) (1 / d) u
  + e * ∑ i, weightedEntropy (w i) (rowDirection d e i) (rightBase x d e t B i) (-(1 / e)) u

/-- The two-strip contribution of the three varying rows is strictly convex along
their mass- and mean-preserving variation. A and B include the common offset D.
The middle weight at parameter u is (A + u/d) - (B - u/e). -/
theorem strictConvexOn_threeRowCost {C : Set ℝ} (hC : Convex ℝ C)
    {x d e t D A B p : ℝ} {w : Fin 3 → ℝ}
    (hx : 0 ≤ x) (hd : 0 < d) (he : 0 < e) (ht : 0 < t) (hD : 0 < D)
    (hoffset : p ≤ t * D) (hmiddle : w 1 = A - B)
    (htail : ∀ u ∈ C, D ≤ B - u / e)
    (hmean : ∀ u ∈ C, (x + d) * (A + u / d - (B - u / e)) ≤ p)
    (hweight : ∀ u ∈ C, ∀ i, 0 ≤ w i + rowDirection d e i * u) :
    StrictConvexOn ℝ C (threeRowCost x d e t A B w) := by
  let v := rowDirection d e
  let a := leftBase x d e t A
  let b := rightBase x d e t B
  let l : ℝ := 1 / d
  let r : ℝ := -(1 / e)
  have horder (u : ℝ) (hu : u ∈ C) : B - u / e ≤ A + u / d := by
    have h := hweight u hu 1
    change 0 ≤ w 1 + (1 / d + 1 / e) * u at h
    rw [hmiddle] at h
    linarith only [h, show (1 / d + 1 / e) * u = u / d + u / e by ring]
  have hl (u : ℝ) (hu : u ∈ C) (i : Fin 3) : 0 < affineAt (a i) l u := by
    have hA : 0 < A + u / d := hD.trans_le ((htail u hu).trans (horder u hu))
    rw [div_eq_mul_inv] at hA
    fin_cases i <;> simp [a, l, leftBase, affineAt, div_eq_mul_inv] <;> linarith
  have hr (u : ℝ) (hu : u ∈ C) (i : Fin 3) : 0 < affineAt (b i) r u := by
    have hB : 0 < B - u / e := hD.trans_le (htail u hu)
    rw [div_eq_mul_inv] at hB
    fin_cases i <;> simp [b, r, rightBase, affineAt, div_eq_mul_inv] <;> linarith
  have hderiv (u : ℝ) (hu : u ∈ C) :
      HasDerivAt (threeRowCost x d e t A B w)
        (d * ∑ i, weightedEntropySlope (w i) (v i) (a i) l u
         + e * ∑ i, weightedEntropySlope (w i) (v i) (b i) r u) u :=
    ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => weightedEntropy_hasDeriv (w := w i) (v := v i) (hl u hu i)).const_mul d).add
      ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => weightedEntropy_hasDeriv (w := w i) (v := v i) (hr u hu i)).const_mul e)
  let mixed (u : ℝ) := ∑ i, v i * (Real.log (affineAt (a i) l u) -
      Real.log (affineAt (b i) r u))
  let pure (base : Fin 3 → ℝ) (rate u : ℝ) :=
    ∑ i, affineAt (w i) (v i) u / affineAt (base i) rate u
  apply strictConvexOn_of_deriv2_pos hC
  · have hc (w v a b : ℝ) : Continuous (weightedEntropy w v a b) :=
      (by unfold affineAt; fun_prop : Continuous (affineAt w v)).mul
        (Real.continuous_mul_log.comp (by unfold affineAt; fun_prop))
    unfold threeRowCost
    exact (((continuous_finsetSum _ fun _ _ => hc _ _ _ _).const_mul d).add
      ((continuous_finsetSum _ fun _ _ => hc _ _ _ _).const_mul e)).continuousOn
  · intro u hu
    have huC := interior_subset hu
    have hsecond :=
      ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (weightedEntropySlope_hasDeriv
        (w := w i) (v := v i) (hl u huC i))).const_mul d).add
      ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (weightedEntropySlope_hasDeriv
        (w := w i) (v := v i) (hr u huC i))).const_mul e)
    have hEq : (fun j => d * ∑ i, weightedEntropySlope (w i) (v i) (a i) l j
        + e * ∑ i, weightedEntropySlope (w i) (v i) (b i) r j) =ᶠ[nhds u]
        deriv (threeRowCost x d e t A B w) := by
      filter_upwards [IsOpen.mem_nhds isOpen_interior hu] with j hj
      exact (hderiv j (interior_subset hj)).deriv.symm
    have hdl : d * l = 1 := by dsimp [l]; field_simp
    have her : e * r = -1 := by dsimp [r]; field_simp
    have hleft : 0 ≤ pure a l u :=
      Finset.sum_nonneg fun i _ => div_nonneg (hweight u huC i) (hl u huC i).le
    have hright : 0 ≤ pure b r u :=
      Finset.sum_nonneg fun i _ => div_nonneg (hweight u huC i) (hr u huC i).le
    have hmix : 0 < mixed u := by
      have h := threeRow_logSlope_pos hx hd he hD (sub_nonneg.mpr (htail u huC))
        (show B - u / e - D ≤ A + u / d - D by linarith only [horder u huC])
        ht (by convert hmean u huC using 2; ring) hoffset
      simp only [show B - u / e - D + D = B - u / e by ring,
        show A + u / d - D + D = A + u / d by ring] at h
      simp only [mixed, Fin.sum_univ_three, v, rowDirection, a, b, leftBase, rightBase,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, affineAt, l, r]
      convert h using 1; ring_nf
    have hvalue :
        d * ∑ i, (2 * l * v i * (Real.log (affineAt (a i) l u) + 1) +
          l ^ 2 * (affineAt (w i) (v i) u / affineAt (a i) l u)) +
        e * ∑ i, (2 * r * v i * (Real.log (affineAt (b i) r u) + 1) +
          r ^ 2 * (affineAt (w i) (v i) u / affineAt (b i) r u)) =
        2 * mixed u + d * l ^ 2 * pure a l u + e * r ^ 2 * pure b r u := by
      simp only [mixed, pure, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      let left := ∑ i, v i * (Real.log (affineAt (a i) l u) + 1)
      let right := ∑ i, v i * (Real.log (affineAt (b i) r u) + 1)
      have hm : (∑ i, v i * (Real.log (affineAt (a i) l u) -
          Real.log (affineAt (b i) r u))) = left - right := by
        dsimp [left, right]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hm]
      change d * (2 * (l * left) + l ^ 2 * pure a l u) +
        e * (2 * (r * right) + r ^ 2 * pure b r u) =
        2 * (left - right) + d * (l ^ 2 * pure a l u) + e * (r ^ 2 * pure b r u)
      linear_combination (2 * left) * hdl + (2 * right) * her
    change 0 < deriv (deriv (threeRowCost x d e t A B w)) u
    rw [(hsecond.congr_of_eventuallyEq hEq.symm).deriv, hvalue]
    positivity

end InfoTheory.Solutions.CourtadeKumarQarySupport

run_cmd do
  for result in #[
      ``InfoTheory.Solutions.CourtadeKumarQarySupport.threeRow_logSlope_pos,
      ``InfoTheory.Solutions.CourtadeKumarQarySupport.strictConvexOn_threeRowCost] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
