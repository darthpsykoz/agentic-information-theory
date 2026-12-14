import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-! The scalar transport of the repetition odds transform. -/

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable def scalarRepetition (n : ℕ) (x : ℝ) : ℝ :=
  n * x / (1 + (n - 1 : ℝ) * x)

noncomputable def binaryCurvature (s u : ℝ) : ℝ :=
  s / (1 - (1-s)*u^2)

theorem binaryCurvature_deriv (s u : ℝ) (hs : 0 < s) (hs' : s < 1)
    (hu : 0 ≤ u) (hu' : u < 1) :
    HasDerivAt (binaryCurvature s)
      (2*u / (1-u^2) * binaryCurvature s u * (1 - binaryCurvature s u)) u := by
  have hu2 : u^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hu') (show 0 < 1+u by linarith)]
  have hd : 0 < 1-(1-s)*u^2 := by nlinarith [mul_nonneg hs.le (sq_nonneg u)]
  have hP : HasDerivAt (fun v : ℝ => v^2) (2*u) u := by
    simpa using hasDerivAt_pow 2 u
  have hD : HasDerivAt (fun v : ℝ => 1 - (1-s)*v^2) (0 - (1-s)*(2*u)) u :=
    (hasDerivAt_const _ _).sub (hP.const_mul (1-s))
  let d := 1 - (1-s)*u^2
  have hd0 : d ≠ 0 := hd.ne'
  have hOne : 1 - s/d = (1-s)*(1-u^2)/d := by
    apply (eq_div_iff hd0).mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hd0]
    dsimp [d]
    ring
  have he : (2*u / (1-u^2) * binaryCurvature s u * (1 - binaryCurvature s u)) =
      (0 * (1-(1-s)*u^2) - s * (0 - (1-s)*(2*u))) / (1-(1-s)*u^2)^2 := by
    change 2*u / (1-u^2) * (s/d) * (1 - s/d) = (0*d - s*(0-(1-s)*(2*u)))/d^2
    rw [hOne]
    field_simp [hd0, (sub_pos.mpr hu2).ne']
    ring
  rw [he]
  exact (hasDerivAt_const u s).div hD hd.ne'

theorem scalarRepetition_binaryCurvature (n : ℕ) (hn : 1 ≤ n) (s u : ℝ)
    (hs : 0 < s) (hs' : s < 1) (hu : 0 ≤ u) (hu' : u < 1) :
    scalarRepetition n (binaryCurvature s u) = binaryCurvature (scalarRepetition n s) u := by
  have hu2 : u^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hu') (show 0 < 1+u by linarith)]
  have hd : 0 < 1-(1-s)*u^2 := by nlinarith [mul_nonneg hs.le (sq_nonneg u)]
  have hn' : 0 ≤ (n - 1 : ℝ) := sub_nonneg.mpr (by exact_mod_cast hn)
  have hd' : 0 < 1 + (n - 1 : ℝ) * s := by positivity
  have hx : 1 - scalarRepetition n s = (1-s) / (1+(n-1 : ℝ)*s) := by
    unfold scalarRepetition
    field_simp
    ring
  let d := 1 - (1-s)*u^2
  let b := 1 + (n-1 : ℝ)*s
  let D := d + (n-1 : ℝ)*s
  have hd0 : d ≠ 0 := hd.ne'
  have hb0 : b ≠ 0 := hd'.ne'
  have hD : 0 < D := add_pos_of_pos_of_nonneg hd (mul_nonneg hn' hs.le)
  have hleft : 1 + (n-1 : ℝ)*(s/d) = D/d := by
    apply (eq_div_iff hd0).mpr
    rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hd0]
  have hright : 1 - ((1-s)/b)*u^2 = D/b := by
    dsimp [D, d, b]
    field_simp [hd'.ne']
    ring
  unfold scalarRepetition binaryCurvature
  change (n : ℝ)*(s/d) / (1+(n-1 : ℝ)*(s/d)) =
    ((n : ℝ)*s/b) / (1-(1 - (n : ℝ)*s/b)*u^2)
  have hx' : 1 - (n : ℝ)*s/b = (1-s)/b := hx
  rw [hleft, hx', hright]
  field_simp [hd0, hb0, hD.ne'] <;> simp [hd0, hb0]

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
