import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinPolynomial
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.DistanceDual
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SignedRiesz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-! Distance duality on the actual polynomial approximation interval. -/

open MeasureTheory Polynomial Real Set
open scoped ENNReal ZeroAtInfty

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The approximation interval equipped with its Borel structure. -/
abbrev BernsteinInterval := ↥(Icc (0 : ℝ) 1)

local instance : CompactSpace BernsteinInterval := isCompact_iff_compactSpace.mp isCompact_Icc
local instance : Nonempty BernsteinInterval := ⟨⟨0,left_mem_Icc.mpr zero_le_one⟩⟩

private noncomputable def intervalC0 (f : ℝ → ℝ) (hf : Continuous f) : C₀(BernsteinInterval, ℝ) :=
  { toFun := fun x : BernsteinInterval => f (x : ℝ)
    continuous_toFun := hf.comp continuous_subtype_val
    zero_at_infty' := by simp }

/-- The actual entropy target as a continuous function on the compact interval. -/
noncomputable def bernsteinEntropyInterval : C₀(BernsteinInterval, ℝ) :=
  intervalC0 (fun x => x*Real.log x) Real.continuous_mul_log

private noncomputable def polynomialInterval : ℝ[X] →ₗ[ℝ] C₀(BernsteinInterval, ℝ) where
  toFun p := intervalC0 p.eval p.continuous
  map_add' p q := by
    ext x
    change (p+q).eval x.val = p.eval x.val+q.eval x.val
    simp
  map_smul' c p := by
    ext x
    change (c • p).eval x.val = c*p.eval x.val
    simp

private def polynomialDegreeSpace (d : ℕ) : Submodule ℝ ℝ[X] where
  carrier := {p | p.natDegree ≤ d}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    change (p+q).natDegree ≤ d
    simpa only [max_self] using natDegree_add_le_of_le hp hq
  smul_mem' c p hp := by
    change (c • p).natDegree ≤ d
    exact (natDegree_smul_le c p).trans hp

private noncomputable def polynomialIntervalSpace (d : ℕ) : Submodule ℝ C₀(BernsteinInterval, ℝ) :=
  (polynomialDegreeSpace d).map polynomialInterval

private theorem interval_norm_eq_poly_error (p : ℝ[X]) :
    ‖bernsteinEntropyInterval - polynomialInterval p‖ = bernsteinPolynomialError p := by
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (bernsteinPolynomialError_nonneg p)).2
    intro z
    change ‖z.val*Real.log z.val-p.eval z.val‖ ≤ _
    rw [Real.norm_eq_abs]
    exact bernsteinPolynomialError_bound p z.property
  · unfold bernsteinPolynomialError
    apply csSup_le ((nonempty_Icc.mpr zero_le_one).image _)
    rintro _ ⟨z,hz,rfl⟩
    have hh := BoundedContinuousFunction.norm_coe_le_norm
      (bernsteinEntropyInterval-polynomialInterval p).toBCF (⟨z,hz⟩ : BernsteinInterval)
    change ‖z*Real.log z-p.eval z‖ ≤ ‖bernsteinEntropyInterval-polynomialInterval p‖ at hh
    rw [Real.norm_eq_abs] at hh
    exact hh

private theorem bernstein_interval_distance_eq (d : ℕ) :
    sInf (range fun g : polynomialIntervalSpace d => ‖bernsteinEntropyInterval-g.val‖) =
      bernsteinBestPolynomialError d := by
  unfold bernsteinBestPolynomialError
  congr 1
  ext r
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨p,hp,he⟩ := g.property
    exact ⟨p,hp, (interval_norm_eq_poly_error p).symm.trans (by rw [he])⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨polynomialInterval p, p,hp,rfl⟩, interval_norm_eq_poly_error p⟩

/-- Actual finite-degree distance duality represented by positive measures of combined mass at most one. -/
theorem exists_bernsteinPolynomial_dual_pair (d : ℕ) :
    ∃ μ ν : Measure BernsteinInterval, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      μ univ + ν univ ≤ 1 ∧
      (∀ p : ℝ[X], p.natDegree ≤ d → (∫ x, p.eval x.val ∂μ) = ∫ x, p.eval x.val ∂ν) ∧
      (∫ x, x.val*Real.log x.val ∂μ) - (∫ x, x.val*Real.log x.val ∂ν) =
        bernsteinBestPolynomialError d := by
  obtain ⟨L,hzero,hb,hval⟩ := exists_supportingFunctional (normSeminorm ℝ C₀(BernsteinInterval,ℝ))
    (polynomialIntervalSpace d) bernsteinEntropyInterval
  have hc (f : C₀(BernsteinInterval,ℝ)) : ‖L f‖ ≤ 1*‖f‖ := by
    simpa only [Real.norm_eq_abs,one_mul,coe_normSeminorm] using hb f
  let L' := L.mkContinuous 1 hc
  have hnorm : ‖L'‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  obtain ⟨μ,ν,hμ,hν,hm,h⟩ := exists_riesz_pair_compact_mass L'
  refine ⟨μ,ν,hμ,hν,hm.trans (by simpa using ENNReal.ofReal_le_ofReal hnorm),?_,?_⟩
  · intro p hp
    have hz : L' (polynomialInterval p) = 0 := hzero _ ⟨p,hp,rfl⟩
    have hh := h (polynomialInterval p)
    rw [hz] at hh
    exact sub_eq_zero.mp hh.symm
  · change (∫ x, bernsteinEntropyInterval x ∂μ) - (∫ x, bernsteinEntropyInterval x ∂ν) = _
    rw [← h bernsteinEntropyInterval]
    change L bernsteinEntropyInterval = _
    simpa only [coe_normSeminorm, bernstein_interval_distance_eq] using hval

/-- The cosine modes of degree at most `d` are exactly annihilated under the arccos substitution. -/
theorem bernstein_dual_cosine_moment_zero {d : ℕ} (μ ν : Measure BernsteinInterval)
    (h : ∀ p : ℝ[X], p.natDegree ≤ d → (∫ x, p.eval x.val ∂μ) = ∫ x, p.eval x.val ∂ν)
    (k : ℤ) (hk : k.natAbs ≤ d) :
    (∫ x, cos (k*arccos (1-2*x.val)) ∂μ) =
      ∫ x, cos (k*arccos (1-2*x.val)) ∂ν := by
  let q : ℝ[X] := C 1-C 2*X
  let p := (Polynomial.Chebyshev.T ℝ k).comp q
  have hq : q.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hp : p.natDegree ≤ d := by
    apply natDegree_comp_le.trans
    rw [Polynomial.Chebyshev.natDegree_T]
    exact (Nat.mul_le_mul_left _ hq).trans (by simpa using hk)
  have he (x : BernsteinInterval) : p.eval x.val = cos (k*arccos (1-2*x.val)) := by
    have hx := x.property
    have hs : -1 ≤ 1-2*x.val := by linarith [hx.2]
    have ht : 1-2*x.val ≤ 1 := by linarith [hx.1]
    calc
      _ = (Polynomial.Chebyshev.T ℝ k).eval (1-2*x.val) := by simp [p,q]
      _ = (Polynomial.Chebyshev.T ℝ k).eval (cos (arccos (1-2*x.val))) :=
        congrArg (fun x => (Polynomial.Chebyshev.T ℝ k).eval x) (Real.cos_arccos hs ht).symm
      _ = _ := Polynomial.Chebyshev.T_real_cos _ _
  simpa only [he] using h p hp

run_cmd do
  for declaration in #[``bernsteinEntropyInterval, ``exists_bernsteinPolynomial_dual_pair,
      ``bernstein_dual_cosine_moment_zero] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
