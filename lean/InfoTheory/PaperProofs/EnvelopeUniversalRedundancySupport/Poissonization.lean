import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.CountFibers
import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.TiltedCounts
import Mathlib.Tactic

/-! Exact Poissonization identities for the count histogram of a finite word. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.EnvelopeUniversalRedundancy

/-- On any finitely occupied count vector, the product of the actual Poisson
singleton masses has one exponential factor involving the total intensity. -/
theorem poissonCountMass_hasProd (rates : ℕ → ℝ≥0)
    (hrates : Summable fun j => (rates j : ℝ))
    (A : Finset ℕ) (y : ℕ → ℕ) (hy : ∀ j ∉ A, y j = 0) :
    HasProd (fun j => (poissonMeasure (rates j)).real {y j})
      (Real.exp (-(∑' j, (rates j : ℝ))) *
        ∏ j ∈ A, (rates j : ℝ)^(y j) / ((y j).factorial : ℝ)) := by
  let g (j : ℕ) := (rates j : ℝ)^(y j) / ((y j).factorial : ℝ)
  have hg : HasProd g (∏ j ∈ A, g j) := by
    apply hasProd_prod_of_ne_finset_one (s := A)
    intro j hj
    simp [g, hy j hj]
  have he : HasProd (fun j => Real.exp (-(rates j : ℝ)))
      (Real.exp (-(∑' j, (rates j : ℝ)))) := by
    apply Real.hasProd_of_hasSum_log (fun _ => Real.exp_pos _)
    simpa only [Real.log_exp] using hrates.hasSum.neg
  have hpt : (fun j => (poissonMeasure (rates j)).real {y j}) =
      (fun j => Real.exp (-(rates j : ℝ)) * g j) := by
    funext j
    rw [poissonMeasure_real_singleton]
    exact mul_div_assoc _ _ _
  rw [hpt]
  exact he.mul hg

theorem poissonCountMass_product (rates : ℕ → ℝ≥0)
    (hrates : Summable fun j => (rates j : ℝ))
    (A : Finset ℕ) (y : ℕ → ℕ) (hy : ∀ j ∉ A, y j = 0) :
    (∏' j, (poissonMeasure (rates j)).real {y j}) =
      Real.exp (-(∑' j, (rates j : ℝ))) *
        ∏ j ∈ A, (rates j : ℝ)^(y j) / ((y j).factorial : ℝ) :=
  (poissonCountMass_hasProd rates hrates A y hy).tprod_eq

/-- Exact Poissonization on a histogram fibre: the product of the actual
Poisson singleton masses is its multinomial probability times the clock mass. -/
theorem poissonCountMass_eq_clock_mul_multinomial (p : ℕ → ℝ≥0)
    (hp : HasSum (fun j => (p j : ℝ)) 1) (t : ℝ≥0)
    (A : Finset ℕ) (y : ℕ → ℕ) (hy : ∀ j ∉ A, y j = 0) {n : ℕ}
    (hN : ∑ j ∈ A, y j = n) :
    (∏' j, (poissonMeasure (t*p j)).real {y j}) =
      (poissonMeasure t).real {n} *
        ((Nat.multinomial A y : ℝ) * ∏ j ∈ A, (p j : ℝ)^(y j)) := by
  let a (j : ℕ) := t*p j
  have hsum : HasSum (fun j => (a j : ℝ)) (t : ℝ) := by
    simpa only [a, NNReal.coe_mul, mul_one] using hp.mul_left (t : ℝ)
  rw [poissonCountMass_product a hsum.summable A y hy, hsum.tsum_eq,
    poissonMeasure_real_singleton]
  have hprod : (∏ j ∈ A, (a j : ℝ)^(y j) / ((y j).factorial : ℝ)) =
      (t : ℝ)^n * (∏ j ∈ A, (p j : ℝ)^(y j)) / (∏ j ∈ A, ((y j).factorial : ℝ)) := by
    simp_rw [a, NNReal.coe_mul, mul_pow]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hN]
  rw [hprod]
  have hfac : (∏ j ∈ A, ((y j).factorial : ℝ)) * (Nat.multinomial A y : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast (hN ▸ Nat.multinomial_spec A y)
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hd : (∏ j ∈ A, ((y j).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have hi : (∏ j ∈ A, ((y j).factorial : ℝ))⁻¹ =
      (Nat.multinomial A y : ℝ) / n.factorial := by
    apply (eq_div_iff hn).mpr
    rw [← hfac, inv_mul_cancel_left₀ hd]
  rw [div_eq_mul_inv ((t : ℝ)^n * _), hi]
  ring

private theorem hasProd_ofReal_nonneg {f : ℕ → ℝ} {x : ℝ}
    (hf : HasProd f x) (hn : ∀ j, 0 ≤ f j) : HasProd (fun j => ENNReal.ofReal (f j)) (ENNReal.ofReal x) := by
  have ht := (ENNReal.continuous_ofReal.tendsto x).comp hf
  change Filter.Tendsto (fun S : Finset ℕ => ∏ j ∈ S, ENNReal.ofReal (f j))
    (SummationFilter.unconditional ℕ).filter _
  convert ht using 1
  funext S
  exact (ENNReal.ofReal_prod_of_nonneg (fun j _ => hn j)).symm

/-- Under the actual tilted product measure, the count atom's mass times the
infinite Poisson Shtarkov normalizer is exactly the product of capped masses. -/
theorem tiltedCountMeasure_real_singleton_mul_normalizer (a : ℕ → ℝ≥0)
    (ha : Summable fun j => (a j : ℝ))
    (A : Finset ℕ) (y : ℕ → ℕ) (hy : ∀ j ∉ A, y j = 0) :
    (tiltedCountMeasure a).real {y} * (∏' j, (poissonShtarkovSum (a j)).toReal) =
      ∏' j, (cappedPoissonMass (a j) (y j)).toReal := by
  let rates (j : ℕ) := min (y j : ℝ≥0) (a j)
  have hr : Summable fun j => (rates j : ℝ) :=
    Summable.of_nonneg_of_le (fun j => (rates j).property)
      (fun j => by exact min_le_right _ _) ha
  obtain ⟨hprod, hpos⟩ := poissonShtarkovSum_product a ha
  let N := ∏' j, (poissonShtarkovSum (a j)).toReal
  let X := Real.exp (-(∑' j, (rates j : ℝ))) *
    ∏ j ∈ A, (rates j : ℝ)^(y j)/((y j).factorial : ℝ)
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hmass : HasProd (fun j => (cappedPoissonMass (a j) (y j)).toReal) X :=
    poissonCountMass_hasProd rates hr A y hy
  have hp : HasProd (fun j => ((tiltedPoissonLaw (a j)) (y j)).toReal) (X/N) := by
    have hpoint : (fun j => ((tiltedPoissonLaw (a j)) (y j)).toReal) =
        (fun j => (cappedPoissonMass (a j) (y j)).toReal / (poissonShtarkovSum (a j)).toReal) := by
      funext j
      rw [tiltedPoissonLaw_apply, ENNReal.toReal_div]
    rw [hpoint]
    exact hmass.div₀ hprod.hasProd hpos.ne'
  have hENN := (hasProd_ofReal_nonneg hp (fun _ => ENNReal.toReal_nonneg)).tprod_eq
  have hp₁ (j : ℕ) : (tiltedPoissonLaw (a j)) (y j) ≠ ∞ := (PMF.apply_ne_top _ _)
  simp only [ENNReal.ofReal_toReal (hp₁ _)] at hENN
  have hY : (tiltedCountMeasure a).real {y} = X/N := by
    rw [measureReal_def, tiltedCountMeasure_singleton]
    simp_rw [← tiltedPoissonLaw_apply]
    rw [hENN, ENNReal.toReal_ofReal (div_nonneg hX hpos.le)]
  change (tiltedCountMeasure a).real {y} * N = _
  rw [hY, div_mul_cancel₀ _ hpos.ne', hmass.tprod_eq]

open Lean in
run_cmd do
  for result in #[``poissonCountMass_hasProd, ``poissonCountMass_product, ``poissonCountMass_eq_clock_mul_multinomial,
      ``tiltedCountMeasure_real_singleton_mul_normalizer] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EnvelopeUniversalRedundancy
