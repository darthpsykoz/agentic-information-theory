import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothingAjn

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory BigOperators

variable {Γ : Type*} [MeasurableSpace Γ] {n : ℕ}

/-- Observation kernel with isotropic real-coordinate Gaussian variance v. -/
def gaussianShiftKernel (v : ℝ≥0) : Kernel (Fin n → ℝ) (Fin n → ℝ) :=
  (Kernel.id ×ₖ Kernel.const (Fin n → ℝ) (vectorGaussian (0 : Fin n → ℝ) v)).map
    (fun z => z.1+z.2)

theorem gaussianShiftKernel_apply (v : ℝ≥0) (x : Fin n → ℝ) :
    gaussianShiftKernel v x = vectorGaussian x v := by
  have hm : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1+z.2) := by fun_prop
  unfold gaussianShiftKernel
  rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hm (by fun_prop)]
  change (vectorGaussian (0 : Fin n → ℝ) v).map (fun z => x+z) = _
  unfold vectorGaussian
  change Measure.map (fun z : Fin n → ℝ => fun i => x i + z i) _ = _
  rw [Measure.pi_map_pi (f := fun i (z : ℝ) => x i+z)
    (fun i => (measurable_const.add measurable_id).aemeasurable)]
  have h (i : Fin n) : (gaussianReal 0 v).map (fun z => x i+z) = gaussianReal (x i) v := by
    simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := v) (x i)
  exact congrArg (fun f : Fin n → Measure ℝ => Measure.pi f) (funext h)

instance gaussianShiftKernel_markov (v : ℝ≥0) : IsMarkovKernel (gaussianShiftKernel (n := n) v) :=
  ⟨fun x => (gaussianShiftKernel_apply v x).symm ▸ inferInstance⟩

def varianceSmoothedJoint (R : Measure (Γ × (Fin n → ℝ))) (v : ℝ≥0) : Measure (Γ × (Fin n → ℝ)) :=
  (R.prod (vectorGaussian (0 : Fin n → ℝ) v)).map (fun z => (z.1.1,z.1.2+z.2))

def varianceSmoothedConditional (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) : Kernel Γ (Fin n → ℝ) := gaussianShiftKernel v ∘ₖ R.condKernel

instance varianceSmoothedConditional_markov (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) : IsMarkovKernel (varianceSmoothedConditional R v) := by unfold varianceSmoothedConditional; infer_instance

theorem varianceSmoothedJoint_eq_compProd (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) : varianceSmoothedJoint R v = R.fst ⊗ₘ varianceSmoothedConditional R v := by
  let f : ((Γ × (Fin n → ℝ)) × (Fin n → ℝ)) → Γ × (Fin n → ℝ) := fun z => (z.1.1,z.1.2+z.2)
  have hf : Measurable f := by unfold f; fun_prop
  have hobs (x : Fin n → ℝ) : gaussianShiftKernel v x =
      (vectorGaussian (0 : Fin n → ℝ) v).map (fun z => x+z) := by
    unfold gaussianShiftKernel
    rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  ext A hA
  rw [varianceSmoothedJoint, Measure.map_apply hf hA, Measure.prod_apply (hf hA), Measure.compProd_apply hA]
  conv_lhs => rw [← R.disintegrate R.condKernel]
  rw [Measure.lintegral_compProd]
  · apply lintegral_congr
    intro γ
    rw [show varianceSmoothedConditional R v γ (Prod.mk γ ⁻¹' A) =
      ∫⁻ x, gaussianShiftKernel v x (Prod.mk γ ⁻¹' A) ∂R.condKernel γ from
        Kernel.comp_apply' _ _ _ (measurable_prodMk_left hA)]
    apply lintegral_congr
    intro x
    rw [hobs, Measure.map_apply (by fun_prop) (measurable_prodMk_left hA)]
    rfl
  · exact measurable_measure_prodMk_left (ν := vectorGaussian (0 : Fin n → ℝ) v) (hf hA)

instance varianceSmoothedJoint_prob (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) : IsProbabilityMeasure (varianceSmoothedJoint R v) := by
  rw [varianceSmoothedJoint_eq_compProd]; infer_instance

theorem varianceSmoothedJoint_condKernel (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) : (varianceSmoothedJoint R v).condKernel =ᵐ[R.fst] varianceSmoothedConditional R v := by
  have h := ProbabilityTheory.condKernel_compProd R.fst (varianceSmoothedConditional R v)
  simpa only [← varianceSmoothedJoint_eq_compProd R v] using h

theorem varianceSmoothedConditional_apply (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (γ : Γ) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    varianceSmoothedConditional R v γ A = ∫⁻ x, vectorGaussian x v A ∂R.condKernel γ := by
  rw [varianceSmoothedConditional, Kernel.comp_apply' _ _ _ hA]
  simp_rw [gaussianShiftKernel_apply]

def varianceSmoothedDensity (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (γ : Γ) (y : Fin n → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (vectorGaussianPDF x v y) ∂R.condKernel γ

theorem varianceSmoothedDensity_measurable (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (γ : Γ) : Measurable (varianceSmoothedDensity R v γ) := by
  unfold varianceSmoothedDensity
  apply Measurable.lintegral_prod_right' (ν := R.condKernel γ)
    (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) => ENNReal.ofReal (vectorGaussianPDF p.2 v p.1))
  unfold vectorGaussianPDF
  fun_prop

theorem varianceSmoothedConditional_eq_withDensity (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (hv : v ≠ 0) (γ : Γ) :
    varianceSmoothedConditional R v γ = volume.withDensity (varianceSmoothedDensity R v γ) := by
  ext A hA
  rw [varianceSmoothedConditional_apply R v γ hA, withDensity_apply _ hA]
  have he (x : Fin n → ℝ) : vectorGaussian x v A =
      ∫⁻ y in A, ENNReal.ofReal (vectorGaussianPDF x v y) := by
    rw [vectorGaussian_eq_withDensity x hv, withDensity_apply _ hA]
  simp_rw [he, ← lintegral_indicator hA]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro y
    by_cases hy : y ∈ A <;> simp [hy, varianceSmoothedDensity]
  · have hm : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        A.indicator (fun y => ENNReal.ofReal (vectorGaussianPDF p.1 v y)) p.2) := by
      apply Measurable.indicator _ (measurable_snd hA)
      unfold vectorGaussianPDF
      fun_prop
    exact hm.aemeasurable

theorem vectorGaussianPDF_variance_le (v : ℝ≥0) (x y : Fin n → ℝ) :
    vectorGaussianPDF x v y ≤ ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹)^n := by
  unfold vectorGaussianPDF
  calc
    _ ≤ ∏ _i : Fin n, (Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹ := by
      apply Finset.prod_le_prod₀
      · intro i _; exact gaussianPDFReal_nonneg _ _ _
      · intro i _
        unfold gaussianPDFReal
        have he : Real.exp (-(y i - x i)^2 / (2*(v : ℝ))) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        exact (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (mul_one _)
    _ = _ := by simp

theorem varianceSmoothedDensity_le (R : Measure (Γ × (Fin n → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (γ : Γ) (y : Fin n → ℝ) :
    varianceSmoothedDensity R v γ y ≤ ENNReal.ofReal (((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹)^n) := by
  unfold varianceSmoothedDensity
  calc
    _ ≤ ∫⁻ _x, ENNReal.ofReal (((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹)^n) ∂R.condKernel γ :=
      lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (vectorGaussianPDF_variance_le v x y))
    _ = _ := by simp

open Lean in
run_cmd do
  for decl in #[``gaussianShiftKernel_apply, ``varianceSmoothedJoint_eq_compProd,
      ``varianceSmoothedJoint_prob, ``varianceSmoothedJoint_condKernel, ``varianceSmoothedConditional_apply,
      ``varianceSmoothedDensity_measurable, ``varianceSmoothedConditional_eq_withDensity,
      ``vectorGaussianPDF_variance_le, ``varianceSmoothedDensity_le] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
