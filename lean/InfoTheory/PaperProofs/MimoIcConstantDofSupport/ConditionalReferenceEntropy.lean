import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalReferenceKL

/-! Real conditional entropy in fixed-reference form. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal ProbabilityTheory

/-- Expected reference cost minus conditional relative entropy. If c is the
negative log reference density, this is the reference-entropy expression;
no identification with differential entropy is asserted here. -/
def conditionalReferenceEntropy {Γ X : Type*} [MeasurableSpace Γ] [MeasurableSpace X]
    (P : Measure (Γ × X)) (Q : Measure X) (c : X → ℝ) : ℝ :=
  (∫ x, c x ∂P.snd) - (conditionalReferenceKL P Q).toReal

/-- Conditioning on a finer variable cannot increase reference entropy,
provided the larger conditional KL cost is finite. -/
theorem conditionalReferenceEntropy_coarsen {Γ Δ X : Type*}
    [MeasurableSpace Γ] [MeasurableSpace Δ] [MeasurableSpace X]
    (P : Measure (Γ × X)) [IsProbabilityMeasure P] (Q : Measure X) [IsProbabilityMeasure Q]
    (c : X → ℝ) (f : Γ → Δ) (hf : Measurable f)
    (hfinite : conditionalReferenceKL P Q ≠ ⊤) :
    conditionalReferenceEntropy P Q c ≤ conditionalReferenceEntropy (P.map (Prod.map f id)) Q c := by
  have hmap : Measurable (Prod.map f id : Γ × X → Δ × X) := hf.prodMap measurable_id
  have hsnd : (P.map (Prod.map f id)).snd = P.snd := by
    rw [Measure.snd, Measure.map_map measurable_snd hmap]
    rfl
  have hd := conditionalReferenceKL_coarsen P Q f hf
  have hreal := ENNReal.toReal_mono hfinite hd
  simp only [conditionalReferenceEntropy,hsnd]
  linarith

/-- The pointwise conditional KL integrand is measurable for standard Borel
outputs. -/
theorem conditionalReferenceKL_kernel_measurable {Γ X : Type*}
    [MeasurableSpace Γ] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (P : Measure (Γ × X)) [IsProbabilityMeasure P] (Q : Measure X) [IsProbabilityMeasure Q] :
    Measurable (fun γ => klDiv (P.condKernel γ) Q) := by
  let W := P.condKernel
  let V : Kernel Γ X := Kernel.const Γ Q
  let F (z : Γ × X) := ENNReal.ofReal (klFun ((W.rnDeriv V z.1 z.2).toReal))
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (measurable_klFun.comp
    (ENNReal.measurable_toReal.comp (Kernel.measurable_rnDeriv W V)))
  have he (γ : Γ) : klDiv (W γ) (V γ) =
      if W γ ≪ V γ then ∫⁻ x, F (γ,x) ∂V γ else ⊤ := by
    rw [klDiv_eq_lintegral_klFun]
    split_ifs with h
    · apply lintegral_congr_ae
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := W) (η := V) (a := γ)] with x hx
      simp only [F,hx]
    · rfl
  change Measurable (fun γ => klDiv (W γ) (V γ))
  simp_rw [he]
  exact Measurable.ite (Kernel.measurableSet_absolutelyContinuous W V)
    (hF.lintegral_kernel_prod_right' (κ := V)) measurable_const

/-- Under finite total KL, the conditional KL terms have a finite real mean. -/
theorem conditionalReferenceKL_toReal_integral {Γ X : Type*}
    [MeasurableSpace Γ] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (P : Measure (Γ × X)) [IsProbabilityMeasure P] (Q : Measure X) [IsProbabilityMeasure Q]
    (hfinite : conditionalReferenceKL P Q ≠ ⊤) :
    Integrable (fun γ => (klDiv (P.condKernel γ) Q).toReal) P.fst ∧
      (conditionalReferenceKL P Q).toReal = ∫ γ, (klDiv (P.condKernel γ) Q).toReal ∂P.fst := by
  have hm := conditionalReferenceKL_kernel_measurable P Q
  have hi : (∫⁻ γ, klDiv (P.condKernel γ) Q ∂P.fst) ≠ ⊤ := by
    rw [← conditionalReferenceKL_eq_lintegral]
    exact hfinite
  have hpoint : ∀ᵐ γ ∂P.fst, klDiv (P.condKernel γ) Q < ⊤ := ae_lt_top hm hi
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hi, ?_⟩
  rw [conditionalReferenceKL_eq_lintegral, ← integral_toReal hm.aemeasurable hpoint]

/-- Real chain rule for additive reference costs. The joint conditional KL
is finite and the two individual cross costs are integrable. -/
theorem conditionalReferenceEntropy_pair_chain {Γ X Y : Type*}
    [MeasurableSpace Γ] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure (Γ × (X × Y))) [IsProbabilityMeasure P]
    (Qx : Measure X) (Qy : Measure Y) [IsProbabilityMeasure Qx] [IsProbabilityMeasure Qy]
    (cx : X → ℝ) (cy : Y → ℝ) (hcx : Measurable cx) (hcy : Measurable cy)
    (hix : Integrable (fun z : Γ × (X × Y) => cx z.2.1) P)
    (hiy : Integrable (fun z : Γ × (X × Y) => cy z.2.2) P)
    (hfinite : conditionalReferenceKL P (Qx.prod Qy) ≠ ⊤) :
    conditionalReferenceEntropy P (Qx.prod Qy) (fun z => cx z.1 + cy z.2) =
      conditionalReferenceEntropy (P.map (fun z => (z.1,z.2.1))) Qx cx +
      conditionalReferenceEntropy (P.map (MeasurableEquiv.prodAssoc.symm : Γ × (X × Y) ≃ᵐ (Γ × X) × Y)) Qy cy := by
  let E : Γ × (X × Y) ≃ᵐ (Γ × X) × Y := MeasurableEquiv.prodAssoc.symm
  let U := P.map (fun z => (z.1,z.2.1))
  let J := P.map E
  have hx : (∫ x, cx x ∂U.snd) = ∫ z, cx z.2.1 ∂P := by
    rw [show U = P.map (fun z => (z.1,z.2.1)) from rfl, Measure.snd,
      Measure.map_map measurable_snd (by fun_prop)]
    exact integral_map (by fun_prop) hcx.aestronglyMeasurable
  have hy : (∫ y, cy y ∂J.snd) = ∫ z, cy z.2.2 ∂P := by
    rw [show J = P.map E from rfl, Measure.snd, Measure.map_map measurable_snd E.measurable]
    exact integral_map (by fun_prop) hcy.aestronglyMeasurable
  have hcross : (∫ z, (cx z.1 + cy z.2) ∂P.snd) =
      (∫ x, cx x ∂U.snd) + ∫ y, cy y ∂J.snd := by
    calc
      _ = ∫ z : Γ × (X × Y), cx z.2.1 + cy z.2.2 ∂P := by
        exact integral_map measurable_snd.aemeasurable
          ((hcx.comp measurable_fst).add (hcy.comp measurable_snd)).aestronglyMeasurable
      _ = _ := by rw [integral_add hix hiy, hx, hy]
  have hkl := conditionalReferenceKL_pair_chain P Qx Qy
  change conditionalReferenceKL P (Qx.prod Qy) = conditionalReferenceKL U Qx + conditionalReferenceKL J Qy at hkl
  have hparts : conditionalReferenceKL U Qx ≠ ⊤ ∧ conditionalReferenceKL J Qy ≠ ⊤ := by
    apply ENNReal.add_ne_top.mp
    rw [← hkl]
    exact hfinite
  change (∫ z, (cx z.1 + cy z.2) ∂P.snd) - (conditionalReferenceKL P (Qx.prod Qy)).toReal =
    ((∫ x, cx x ∂U.snd) - (conditionalReferenceKL U Qx).toReal) +
      ((∫ y, cy y ∂J.snd) - (conditionalReferenceKL J Qy).toReal)
  rw [hcross,hkl, ENNReal.toReal_add hparts.1 hparts.2]
  ring

/-- The reference entropy is the mean of the pointwise conditional
reference-cost expression when the cross cost is integrable and KL finite. -/
theorem conditionalReferenceEntropy_eq_kernel_integral {Γ X : Type*}
    [MeasurableSpace Γ] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (P : Measure (Γ × X)) [IsProbabilityMeasure P] (Q : Measure X) [IsProbabilityMeasure Q]
    (c : X → ℝ) (hc : Measurable c) (hci : Integrable c P.snd)
    (hfinite : conditionalReferenceKL P Q ≠ ⊤) :
    conditionalReferenceEntropy P Q c =
      ∫ γ, ((∫ x, c x ∂P.condKernel γ) - (klDiv (P.condKernel γ) Q).toReal) ∂P.fst := by
  obtain ⟨hkint,hk⟩ := conditionalReferenceKL_toReal_integral P Q hfinite
  have hcP : Integrable (fun z : Γ × X => c z.2) P := by
    apply (integrable_map_measure hc.aestronglyMeasurable measurable_snd.aemeasurable).mp
    exact hci
  have hcprod : Integrable (fun z : Γ × X => c z.2) (P.fst ⊗ₘ P.condKernel) := by
    rwa [Measure.disintegrate]
  have hcmean : Integrable (fun γ => ∫ x, c x ∂P.condKernel γ) P.fst := by
    simpa [Measure.compProd] using hcprod.integral_compProd
  have hcEq : (∫ x, c x ∂P.snd) = ∫ γ, ∫ x, c x ∂P.condKernel γ ∂P.fst := by
    calc
      _ = ∫ z : Γ × X, c z.2 ∂P := integral_map measurable_snd.aemeasurable hc.aestronglyMeasurable
      _ = ∫ z : Γ × X, c z.2 ∂(P.fst ⊗ₘ P.condKernel) :=
        congrArg (fun μ : Measure (Γ × X) => ∫ z : Γ × X, c z.2 ∂μ)
          (P.disintegrate P.condKernel).symm
      _ = _ := Measure.integral_compProd hcprod

  rw [conditionalReferenceEntropy, hcEq, hk, integral_sub hcmean hkint]

open Lean in
run_cmd do
  for decl in #[``conditionalReferenceEntropy_coarsen, ``conditionalReferenceKL_kernel_measurable,
      ``conditionalReferenceKL_toReal_integral, ``conditionalReferenceEntropy_pair_chain, ``conditionalReferenceEntropy_eq_kernel_integral] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
