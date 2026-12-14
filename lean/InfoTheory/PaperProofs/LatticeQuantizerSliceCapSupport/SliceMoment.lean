import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two-crossing slice moment comparison. -/
open MeasureTheory

namespace InfoTheory.PaperProofs.LatticeQuantizerSliceCap

/-- If two slice densities have equal mass and first moment, a negative,
positive, negative sign pattern for their difference gives the exact
second-moment comparison used in the slice proof. -/
theorem slice_secondMoment_of_two_crossings (μ : Measure ℝ)
    (f g : ℝ → ℝ) (a b : ℝ)
    (h₀ : Integrable (fun x => f x - g x) μ)
    (h₁ : Integrable (fun x => x * (f x - g x)) μ)
    (h₂ : Integrable (fun x => x^2 * (f x - g x)) μ)
    (hmass : (∫ x, f x - g x ∂μ) = 0)
    (hmean : (∫ x, x*(f x-g x) ∂μ) = 0)
    (hcross : ∀ᵐ x ∂μ, (x-a)*(x-b)*(f x-g x) ≤ 0) :
    (∫ x, x^2*(f x-g x) ∂μ) ≤ 0 := by
  have he : (fun x => (x-a)*(x-b)*(f x-g x)) =
      (fun x => x^2*(f x-g x)) - (fun x => (a+b)*(x*(f x-g x))) +
        (fun x => (a*b)*(f x-g x)) := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hh := integral_nonpos_of_ae hcross
  rw [he] at hh
  change (∫ x, (x^2*(f x-g x) - (a+b)*(x*(f x-g x))) + a*b*(f x-g x) ∂μ) ≤ 0 at hh
  have hadd := integral_add (h₂.sub (h₁.const_mul (a+b))) (h₀.const_mul (a*b))
  have hsub := integral_sub h₂ (h₁.const_mul (a+b))
  simp only [Pi.sub_apply] at hadd hsub
  rw [hadd, hsub, integral_const_mul, integral_const_mul, hmean, hmass] at hh
  linarith

end InfoTheory.PaperProofs.LatticeQuantizerSliceCap
