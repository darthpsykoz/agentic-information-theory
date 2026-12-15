import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RicianDensity
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Differentiation and recurrence for the Bessel series used in Theorem 4. -/
noncomputable section
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders
open Filter Set

def shiftTerm (k n : ℕ) (x : ℝ) :=
  x^n / ((n.factorial:ℝ) * (n+k).factorial)

def besselShift (k : ℕ) (x : ℝ) := ∑' n, shiftTerm k n x

theorem shift_zero : besselShift 0 = besselSeries := by
  funext x
  simp only [besselShift,besselSeries,shiftTerm,Nat.add_zero,sq]

theorem shift_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselShift k x :=
  tsum_nonneg fun _ => by unfold shiftTerm; positivity

theorem shift_majorant (k n : ℕ) {x y : ℝ} (hx : |x| ≤ y) :
    ‖shiftTerm k n x‖ ≤ y^n / n.factorial := by
  have hn : (1:ℝ) ≤ (n+k).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [shiftTerm,Real.norm_eq_abs,abs_div,abs_pow,abs_of_nonneg
    (show 0 ≤ (n.factorial:ℝ) * (n+k).factorial by positivity)]
  exact div_le_div₀ (pow_nonneg ((abs_nonneg _).trans hx) _) (pow_le_pow_left₀ (abs_nonneg x) hx _)
    (by positivity) (le_mul_of_one_le_right (by positivity) hn)

theorem shift_summable (k : ℕ) (x : ℝ) : Summable (fun n => shiftTerm k n x) :=
  .of_norm_bounded (Real.summable_pow_div_factorial |x|) (fun n => shift_majorant k n le_rfl)

theorem shift_term_deriv (k n : ℕ) (x : ℝ) :
    HasDerivAt (shiftTerm k (n+1)) (shiftTerm (k+1) n x) x := by
  unfold shiftTerm
  convert (hasDerivAt_pow (n+1) x).div_const
    ((((n+1).factorial:ℕ):ℝ) * ((n+1+k).factorial:ℝ)) using 1
  rw [show n+1+k=n+(k+1) by omega,Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
  field_simp

theorem shift_deriv (k : ℕ) (x : ℝ) : HasDerivAt (besselShift k) (besselShift (k+1) x) x := by
  let b := |x|+1
  have hx : x ∈ Ioo (-b) b := abs_lt.mp (lt_add_one _)
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun n => shiftTerm k (n+1)) (g' := fun n => shiftTerm (k+1) n)
    (Real.summable_pow_div_factorial b) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => shift_term_deriv k n y)
    (fun n y hy => shift_majorant _ _ (abs_lt.mpr hy).le)
    hx ((summable_nat_add_iff 1).mpr (shift_summable k x)) hx
  have he : besselShift k = fun y => shiftTerm k 0 0 + ∑' n, shiftTerm k (n+1) y := by
    funext y
    rw [besselShift,(shift_summable k y).tsum_eq_zero_add]
    simp only [shiftTerm,pow_zero]
  rw [he]
  exact h.const_add _

@[fun_prop] theorem shift_continuous (k : ℕ) : Continuous (besselShift k) :=
  continuous_iff_continuousAt.mpr fun x => (shift_deriv k x).continuousAt


theorem shift_recurrence (k : ℕ) (x : ℝ) :
    besselShift k x = ((k:ℝ)+1)*besselShift (k+1) x + x*besselShift (k+2) x := by
  have hz : shiftTerm k 0 x = ((k:ℝ)+1)*shiftTerm (k+1) 0 x := by
    simp only [shiftTerm,Nat.zero_add,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,pow_zero]
    field_simp
  have hs (n : ℕ) : shiftTerm k (n+1) x =
      ((k:ℝ)+1)*shiftTerm (k+1) (n+1) x + x*shiftTerm (k+2) n x := by
    simp only [shiftTerm, show n+1+k=n+k+1 by omega,show n+1+(k+1)=n+(k+2) by omega,
      show n+(k+2)=n+k+1+1 by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      pow_succ]
    field_simp
    ring
  unfold besselShift
  rw [(shift_summable k x).tsum_eq_zero_add,(shift_summable (k+1) x).tsum_eq_zero_add,
    hz,tsum_congr hs,
    (((summable_nat_add_iff 1).mpr (shift_summable (k+1) x)).mul_left ((k:ℝ)+1)).tsum_add
      ((shift_summable (k+2) x).mul_left x),tsum_mul_left,tsum_mul_left]
  ring


@[fun_prop] theorem shift_differentiable (k : ℕ) : Differentiable ℝ (besselShift k) :=
  fun x => (shift_deriv k x).differentiableAt


run_cmd do
  for result in #[``shift_zero, ``shift_nonneg, ``shift_majorant, ``shift_summable, ``shift_term_deriv, ``shift_deriv, ``shift_continuous, ``shift_recurrence, ``shift_differentiable] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
