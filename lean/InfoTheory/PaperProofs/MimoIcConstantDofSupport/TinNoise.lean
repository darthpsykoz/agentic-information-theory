import InfoTheory.PaperProofs.MimoIcConstantDofSupport.OperationalCode

/-! One independent draw of all receivers' noise per channel use gives
the operational Gaussian error integral for the whole block. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

abbrev TinNoiseIndex (K N : ℕ) := Fin K × Fin N × Bool

/-- All real quadratures of all receivers' noises in one channel use. -/
noncomputable def tinNoiseLaw (K N : ℕ) : Measure (TinNoiseIndex K N → ℝ) :=
  Measure.pi (fun _ : TinNoiseIndex K N => gaussianReal 0 (1/2))

instance (K N : ℕ) : IsProbabilityMeasure (tinNoiseLaw K N) := by
  unfold tinNoiseLaw
  infer_instance

private theorem coherentGaussianDensity_pi {ι : Type*} [Fintype ι] (m : ι → ℝ) :
    Measure.pi (fun i => gaussianReal (m i) (1/2)) =
      volume.withDensity (fun x => ENNReal.ofReal (coherentGaussianDensity m x)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal (coherentGaussianDensity_integrable m).restrict
      (ae_of_all _ (coherentGaussianDensity_nonneg m)),
    coherentGaussianDensity_rectangle m s hs,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl fun i _ =>
    (gaussianReal_apply_eq_integral (m i) (by norm_num : (1/2 : ℝ≥0) ≠ 0) (s i)).symm

/-- Reordering the time and receiver indices and shifting each quadrature
gives independent Gaussians with the desired means. -/
theorem tinNoiseLaw_map_add {K N n : ℕ} (m : MimoRealOutputIndex K N n → ℝ) :
    (Measure.pi fun _ : Fin n => tinNoiseLaw K N).map
      (fun z (i : MimoRealOutputIndex K N n) => m i + z i.2.1 (i.1,i.2.2)) =
    Measure.pi (fun i => gaussianReal (m i) (1/2)) := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  let T := fun (z : Fin n → TinNoiseIndex K N → ℝ) (i : MimoRealOutputIndex K N n) =>
    m i + z i.2.1 (i.1,i.2.2)
  let B := fun i => (m i + ·) ⁻¹' s i
  have hp : T ⁻¹' (univ.pi s) =
      univ.pi (fun t : Fin n => univ.pi (fun a : TinNoiseIndex K N => B (a.1,t,a.2))) := by
    ext z
    simp only [mem_preimage, mem_univ_pi, T, B]
    constructor
    · exact fun h t a => h (a.1,t,a.2)
    · exact fun h i => h i.2.1 (i.1,i.2.2)
  have hb (i : MimoRealOutputIndex K N n) :
      gaussianReal 0 (1/2) (B i) = gaussianReal (m i) (1/2) (s i) := by
    unfold B
    rw [← Measure.map_apply (by fun_prop : Measurable (m i + ·)) (hs i),
      gaussianReal_map_const_add, zero_add]
  rw [Measure.map_apply (show Measurable T by unfold T; fun_prop) (MeasurableSet.univ_pi hs),
    hp, Measure.pi_pi]
  simp only [tinNoiseLaw, Measure.pi_pi, hb, Fintype.prod_prod_type]
  exact Finset.prod_comm

/-- The operational Gaussian integral over any measurable decoding region
is its probability under independent copies of the single-use noise. -/
theorem coherentGaussianDensity_setIntegral_eq_tinNoise {K N n : ℕ}
    (m : MimoRealOutputIndex K N n → ℝ) {A : Set (MimoRealOutputIndex K N n → ℝ)}
    (hA : MeasurableSet A) :
    (∫ y in A, coherentGaussianDensity m y) =
      (Measure.pi fun _ : Fin n => tinNoiseLaw K N).real
        ((fun z (i : MimoRealOutputIndex K N n) => m i + z i.2.1 (i.1,i.2.2)) ⁻¹' A) := by
  rw [measureReal_def, ← Measure.map_apply (by fun_prop) hA, tinNoiseLaw_map_add,
    coherentGaussianDensity_pi, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal (coherentGaussianDensity_integrable m).restrict
      (ae_of_all _ (coherentGaussianDensity_nonneg m)),
    ENNReal.toReal_ofReal (integral_nonneg (coherentGaussianDensity_nonneg m))]

open Lean in
run_cmd do
  for decl in #[``coherentGaussianDensity_pi, ``tinNoiseLaw_map_add,
      ``coherentGaussianDensity_setIntegral_eq_tinNoise] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
