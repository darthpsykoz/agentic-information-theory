import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianRatio

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def floorOutputMixture {n : ℕ} (p : Measure (Fin n → ℤ))
    [IsProbabilityMeasure p] : Measure (Fin n → ℝ) :=
  Measure.sum (fun k => p {k} • vectorGaussian (fun i => (k i : ℝ)) 1)

instance floorOutputMixture_probability {n : ℕ} (p : Measure (Fin n → ℤ))
    [IsProbabilityMeasure p] : IsProbabilityMeasure (floorOutputMixture p) := by
  constructor
  unfold floorOutputMixture
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have hp := congrArg (fun μ : Measure (Fin n → ℤ) => μ Set.univ) (Measure.sum_smul_dirac p)
  rw [Measure.sum_apply _ MeasurableSet.univ] at hp
  simpa only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] using hp

theorem vectorGaussian_le_floorOutputMixture {n : ℕ} (p : Measure (Fin n → ℤ))
    [IsProbabilityMeasure p] (a : Fin n → ℝ) (k : Fin n → ℤ) (hp : p {k} ≠ 0)
    (h : ∀ i, |a i - (k i : ℝ)| ≤ 1) :
    vectorGaussian a 1 ≤ (floorOutputMixture p).withDensity
      (fun y => ENNReal.ofReal (Real.exp (-Real.log (p {k}).toReal +
        ∑ i, (|y i - a i| + 1)))) := by
  let b : Fin n → ℝ := fun i => (k i : ℝ)
  let g : (Fin n → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp
    (-Real.log (p {k}).toReal + ∑ i, (|y i - a i| + 1)))
  have hg : Measurable g := by
    dsimp [g]
    fun_prop
  have htop : p {k} ≠ ∞ := measure_ne_top p _
  have hpos : 0 < (p {k}).toReal := ENNReal.toReal_pos hp htop
  have hw : ENNReal.ofReal ((p {k}).toReal) = p {k} := ENNReal.ofReal_toReal htop
  rw [vectorGaussian_eq_withDensity_ratio a b]
  calc
    _ ≤ (vectorGaussian b 1).withDensity (fun y => p {k} * g y) := by
      apply withDensity_mono
      filter_upwards with y
      have hlog := gaussianLogRatio_le a b y h
      have hexp : Real.exp (gaussianLogRatio a b y) ≤
          (p {k}).toReal * Real.exp (-Real.log (p {k}).toReal + ∑ i, (|y i - a i| + 1)) := by
        calc
          _ ≤ Real.exp (∑ i, (|y i - a i| + 1)) := Real.exp_le_exp.mpr hlog
          _ = _ := by rw [Real.exp_add, Real.exp_neg, Real.exp_log hpos]; field_simp
      calc
        _ ≤ ENNReal.ofReal ((p {k}).toReal * Real.exp (-Real.log (p {k}).toReal + ∑ i, (|y i - a i| + 1))) := ENNReal.ofReal_le_ofReal hexp
        _ = _ := by rw [ENNReal.ofReal_mul hpos.le, hw]
    _ = (p {k} • vectorGaussian b 1).withDensity g := by
      rw [withDensity_smul_measure, ← withDensity_smul _ hg]
      rfl
    _ ≤ (floorOutputMixture p).withDensity g := by
      unfold floorOutputMixture
      rw [withDensity_sum]
      exact Measure.le_sum (fun j => (p {j} • vectorGaussian (fun i => (j i : ℝ)) 1).withDensity g) k

open Lean in
run_cmd do
  for decl in #[``floorOutputMixture_probability, ``vectorGaussian_le_floorOutputMixture] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
