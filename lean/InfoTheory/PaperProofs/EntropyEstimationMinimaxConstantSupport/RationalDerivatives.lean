import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Appendix B. Simultaneous rational polynomial approximation of the derivatives
of a smooth function that vanishes near a rational left endpoint. -/

open Filter Polynomial Set
open scoped ContDiff Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private theorem exists_rat_primitive (q : ℚ[X]) : ∃ p : ℚ[X], derivative p = q := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    obtain ⟨p, hp⟩ := hq
    obtain ⟨s, hs⟩ := hr
    exact ⟨p + s, by rw [map_add, hp, hs]⟩
  | monomial n a =>
    refine ⟨monomial (n+1) (a / (n+1)), ?_⟩
    rw [derivative_monomial_succ, div_mul_cancel₀ _ (by positivity)]

private theorem exists_rat_primitive_at (q : ℚ[X]) (l : ℚ) :
    ∃ p : ℚ[X], (p.map (Rat.castHom ℝ)).eval (l : ℝ) = 0 ∧
      ∀ x : ℝ, HasDerivAt (fun t => (p.map (Rat.castHom ℝ)).eval t)
        ((q.map (Rat.castHom ℝ)).eval x) x := by
  obtain ⟨s, hs⟩ := exists_rat_primitive q
  let p := s - C (s.eval l)
  have hp : derivative p = q := by simp [p, hs]
  refine ⟨p, ?_, fun x => ?_⟩
  · change (p.map (Rat.castHom ℝ)).eval (Rat.castHom ℝ l) = 0
    rw [eval_map_apply]
    simp [p]
  · simpa only [derivative_map, hp] using (p.map (Rat.castHom ℝ)).hasDerivAt x

/-- Approximate all derivatives through order `k` by the corresponding derivatives
of a single rational polynomial. At each integration step the left endpoint value
is exactly zero and the mean value theorem costs at most the interval length. -/
theorem exists_rat_polynomial_iteratedDeriv_Icc
    {l u : ℚ} (hlu : l < u) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hl : f =ᶠ[𝓝 (l : ℝ)] fun _ => 0) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℚ[X], ∀ j ≤ k, ∀ x ∈ Icc (l : ℝ) (u : ℝ),
      |iteratedDeriv j (fun t => (p.map (Rat.castHom ℝ)).eval t) x - iteratedDeriv j f x| < ε := by
  induction k generalizing f ε with
  | zero =>
    obtain ⟨p, hp⟩ := exists_rat_polynomial_Icc (l := l) (u := u) f
      hf.continuous.continuousOn hε
    refine ⟨p, fun j hj => ?_⟩
    simpa only [Nat.eq_zero_of_le_zero hj, iteratedDeriv_zero] using hp
  | succ k ih =>
    have hu : (l : ℝ) < u := by exact_mod_cast hlu
    let D := (u : ℝ) - l + 1
    have hD : 1 < D := by unfold D; linarith
    have hD₀ : 0 < D := by linarith
    let δ := ε / D
    have hδ : 0 < δ := div_pos hε hD₀
    have hδε : δ * D = ε := div_mul_cancel₀ _ hD₀.ne'
    obtain ⟨hdf, hcf⟩ := contDiff_infty_iff_deriv.mp hf
    have hdl : deriv f =ᶠ[𝓝 (l : ℝ)] fun _ => 0 := by
      simpa only [deriv_const'] using hl.deriv
    obtain ⟨q, hq⟩ := ih (deriv f) hcf hdl hδ
    obtain ⟨p, hp₀, hp⟩ := exists_rat_primitive_at q l
    refine ⟨p, fun j hj x hx => ?_⟩
    cases j with
    | zero =>
      have hb (y : ℝ) (hy : y ∈ Ico (l : ℝ) (u : ℝ)) :
          ‖(q.map (Rat.castHom ℝ)).eval y - deriv f y‖ ≤ δ := by
        simpa only [Real.norm_eq_abs, iteratedDeriv_zero] using
          (hq 0 (Nat.zero_le _) y (Ico_subset_Icc_self hy)).le
      have hm := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := fun y => (p.map (Rat.castHom ℝ)).eval y - f y)
        (f' := fun y => (q.map (Rat.castHom ℝ)).eval y - deriv f y)
        (fun y _ => ((hp y).sub (hdf y).hasDerivAt).hasDerivWithinAt) hb x hx
      have hxD : x - l < D := by unfold D; linarith [hx.2]
      simpa only [Real.norm_eq_abs, hp₀, hl.eq_of_nhds, sub_zero, iteratedDeriv_zero] using
        hm.trans_lt ((mul_lt_mul_of_pos_left hxD hδ).trans_eq hδε)
    | succ j =>
      have he : deriv (fun t => (p.map (Rat.castHom ℝ)).eval t) =
          fun t => (q.map (Rat.castHom ℝ)).eval t := funext fun t => (hp t).deriv
      rw [iteratedDeriv_succ', iteratedDeriv_succ', he]
      exact (hq j (Nat.le_of_succ_le_succ hj) x hx).trans
        ((show δ < δ * D by simpa using mul_lt_mul_of_pos_left hD hδ).trans_eq hδε)

run_cmd do
  for declaration in #[``exists_rat_primitive, ``exists_rat_primitive_at,
      ``exists_rat_polynomial_iteratedDeriv_Icc] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
