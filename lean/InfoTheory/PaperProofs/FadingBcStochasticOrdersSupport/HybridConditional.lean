import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.HybridTelescope

/-! Conditional law of the physical coordinate that changes in the
coherent fading broadcast telescope. -/

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The conditional information increment of a fixed deterministic
encoder symbol is the actual coherent mutual information of its
posterior input given the rest of the block. -/
theorem coherent_coordinate_conditional_information {A T : Type*}
    [MeasurableSpace A] [MeasurableSpace T] [StandardBorelSpace A] [Nonempty A]
    (ν : Measure A) [IsProbabilityMeasure ν] (R : Kernel A T) [IsMarkovKernel R]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (x : A → ℂ) (hx : Measurable x) :
    let W := (fadingReceiverKernel μ).comap x hx
    let J := (ν ⊗ₘ R) ⊗ₘ (W.comap Prod.fst measurable_fst)
    let ρ := J.map (MeasurableEquiv.prodAssoc : (A × T) × CoherentOutput ≃ᵐ A × (T × CoherentOutput))
    jointOutputConditionalInformation ρ = fadingConditionalInformation μ (R ∘ₘ ν) ((R†ν).map x) := by
  intro W J ρ
  let L : Kernel (A × T) CoherentOutput := W.comap Prod.fst (by fun_prop)
  let P := R†ν
  let νT := R ∘ₘ ν
  let S := W ∘ₖ P
  let E : (A × T) × CoherentOutput ≃ᵐ A × (T × CoherentOutput) := MeasurableEquiv.prodAssoc
  have hJ : J.fst = ν ⊗ₘ R := Measure.fst_compProd _ _
  have hρ' : ρ.map E.symm = J := by
    change (J.map E).map E.symm = J
    rw [Measure.map_map E.symm.measurable E.measurable]
    simp only [MeasurableEquiv.symm_comp_self, Measure.map_id]
  have hOut : ρ.snd = ((Kernel.id : Kernel T T) ∥ₖ W) ∘ₘ ((ν ⊗ₘ R).map Prod.swap) := by
    have hmap : ρ.snd = J.map (fun z => (z.1.2, z.2)) := by
      change (J.map E).snd = _
      rw [Measure.snd, Measure.map_map measurable_snd E.measurable]
      rfl
    rw [hmap]
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs]
    change (ν ⊗ₘ R ⊗ₘ L) ((fun z : (A × T) × CoherentOutput => (z.1.2, z.2)) ⁻¹' s) = _
    rw [Measure.compProd_apply ((by fun_prop : Measurable (fun z : (A × T) × CoherentOutput => (z.1.2, z.2))) hs),
      Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_map ((Kernel.id ∥ₖ W).measurable_coe hs) measurable_swap]
    apply lintegral_congr
    intro p
    rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.dirac_prod]
    change W p.1 (Prod.mk p.2 ⁻¹' s) = (W p.1).map (Prod.mk p.2) s
    rw [Measure.map_apply measurable_prodMk_left hs]
  have hOut' : ρ.snd = νT ⊗ₘ S := by
    rw [hOut, ← compProd_posterior_eq_map_swap, Measure.parallelComp_comp_compProd]
  have hT : ρ.snd.fst = νT := by rw [hOut', Measure.fst_compProd]
  have hl : J.condKernel =ᵐ[J.fst] L := by
    apply Kernel.ae_eq_of_compProd_eq
    rw [J.disintegrate J.condKernel, hJ]
  have hs : ρ.snd.condKernel =ᵐ[νT] S := by
    apply Kernel.ae_eq_of_compProd_eq
    rw [← hT, ρ.snd.disintegrate ρ.snd.condKernel, hT]
    exact hOut'
  have hT' : J.fst.map Prod.snd = νT := by
    rw [← Measure.snd, hJ, Measure.snd_compProd]
  have hs' : ∀ᵐ p ∂J.fst, ρ.snd.condKernel p.2 = S p.2 := by
    have h : ∀ᵐ t ∂J.fst.map Prod.snd, ρ.snd.condKernel t = S t := by rwa [hT']
    exact ae_of_ae_map (p := fun t => ρ.snd.condKernel t = S t) measurable_snd.aemeasurable h
  let g (p : T × A) := klDiv (W p.2) (S p.1)
  have hg : Measurable g :=
    measurable_coherentKernelKL (W.comap Prod.snd measurable_snd) (S.comap Prod.fst measurable_fst)
  calc
    jointOutputConditionalInformation ρ = ∫⁻ p, g p.swap ∂J.fst := by
      unfold jointOutputConditionalInformation
      simp only [show (MeasurableEquiv.prodAssoc.symm : A × (T × CoherentOutput) ≃ᵐ
        (A × T) × CoherentOutput) = E.symm from rfl, hρ']
      apply lintegral_congr_ae
      filter_upwards [hl, hs'] with p hp hsp
      rw [hp, hsp]
      rfl
    _ = ∫⁻ p, g p ∂(J.fst.map Prod.swap) :=
      (lintegral_map hg measurable_swap).symm
    _ = ∫⁻ t, ∫⁻ a, klDiv (W a) (S t) ∂P t ∂νT := by
      rw [hJ, ← compProd_posterior_eq_map_swap, Measure.lintegral_compProd hg]
    _ = _ := by
      unfold fadingConditionalInformation
      apply lintegral_congr
      intro t
      have hp : IsProbabilityMeasure ((P t).map x) :=
        (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
      have hrow : S t = fadingReceiverKernel μ ∘ₘ ((P t).map x) := by
        ext s hs
        rw [show S = W ∘ₖ P from rfl, Kernel.comp_apply' _ _ _ hs,
          Measure.bind_apply hs (Kernel.aemeasurable _),
          lintegral_map ((fadingReceiverKernel μ).measurable_coe hs) hx]
        rfl
      have hh := fading_relativeInformation_chain μ ((P t).map x) (S t)
      have hm : Measurable (fun y => klDiv (fadingReceiverKernel μ y) (S t)) :=
        measurable_coherentKernelKL (fadingReceiverKernel μ) (Kernel.const ℂ (S t))
      rw [← hrow, klDiv_self, zero_add, lintegral_map hm hx] at hh
      simpa only [Kernel.map_apply _ hx, W, Kernel.comap_apply, P] using hh

/-- The unchanged-coordinate kernel in two adjacent coherent hybrids. -/
noncomputable def fadingHybridRestKernel {A : Type*} [Countable A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {n : ℕ} (μ₁ μ₂ : Measure ℂ) (x : A → Fin (n+1) → ℂ)
    (i : Fin (n+1)) : Kernel A (Fin n → CoherentOutput) :=
  (fadingHybridKernel μ₁ μ₂ i.val x).map (fun y => (fadingHybridOutputSplit i y).1)

instance {A : Type*} [Countable A] [MeasurableSpace A] [DiscreteMeasurableSpace A] {n : ℕ}
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (x : A → Fin (n+1) → ℂ) (i : Fin (n+1)) :
    IsMarkovKernel (fadingHybridRestKernel μ₁ μ₂ x i) :=
  Kernel.IsMarkovKernel.map _ (measurable_fst.comp (fadingHybridOutputSplit i).measurable)

/-- The conditional laws in the two actual hybrid increments have the same
posterior input symbol given the unchanged observations. -/
theorem fadingHybrid_conditional_information {A : Type*} [Countable A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] [StandardBorelSpace A] [Nonempty A] {n : ℕ}
    (ν : Measure A) [IsProbabilityMeasure ν] (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (x : A → Fin (n+1) → ℂ) (i : Fin (n+1)) :
    let R := fadingHybridRestKernel μ₁ μ₂ x i
    let P := (R†ν).map (fun a => x a i)
    jointOutputConditionalInformation (fadingHybridSplitJoint ν μ₁ μ₂ x i (i.val+1)) =
        fadingConditionalInformation μ₁ (R ∘ₘ ν) P ∧
      jointOutputConditionalInformation (fadingHybridSplitJoint ν μ₁ μ₂ x i i.val) =
        fadingConditionalInformation μ₂ (R ∘ₘ ν) P := by
  intro R P
  let E := fadingHybridOutputSplit i
  have hx : Measurable (fun a => x a i) := measurable_of_countable _
  have hrest (a : A) : R a = ((fadingHybridBlockLaw μ₁ μ₂ i.val (x a)).map E).fst := by
    change ((fadingHybridKernel μ₁ μ₂ i.val x).map (Prod.fst ∘ E)) a = _
    rw [Kernel.map_apply _ (measurable_fst.comp E.measurable), Measure.fst,
      Measure.map_map measurable_fst E.measurable]
    rfl
  have hprod (k : ℕ) (μ : Measure ℂ) [IsProbabilityMeasure μ]
      (hK : ∀ a, (fadingHybridBlockLaw μ₁ μ₂ k (x a)).map E =
        (R a).prod (fadingReceiverKernel μ (x a i))) :
      jointOutputConditionalInformation (fadingHybridSplitJoint ν μ₁ μ₂ x i k) =
        fadingConditionalInformation μ (R ∘ₘ ν) P := by
    let W := (fadingReceiverKernel μ).comap (fun a => x a i) hx
    have hK' : (fadingHybridKernel μ₁ μ₂ k x).map E =
        R ⊗ₖ (W.comap Prod.fst measurable_fst) := by
      ext a s hs
      rw [Kernel.map_apply _ E.measurable, Kernel.compProd_apply hs]
      change (fadingHybridBlockLaw μ₁ μ₂ k (x a)).map E s = _
      rw [hK a, Measure.prod_apply hs]
      rfl
    have hJ : fadingHybridSplitJoint ν μ₁ μ₂ x i k =
        (ν ⊗ₘ R ⊗ₘ (W.comap Prod.fst measurable_fst)).map MeasurableEquiv.prodAssoc := by
      rw [Measure.compProd_assoc', ← hK']
      unfold fadingHybridSplitJoint
      rw [Measure.compProd_map E.measurable]
      rfl
    have hinvariance {S T' : Measure (A × ((Fin n → CoherentOutput) × CoherentOutput))}
        [IsProbabilityMeasure S] [IsProbabilityMeasure T'] (h : S = T') :
        jointOutputConditionalInformation S = jointOutputConditionalInformation T' := by
      subst T'
      rfl
    let he : MeasurableEquiv ((A × (Fin n → CoherentOutput)) × CoherentOutput)
        (A × ((Fin n → CoherentOutput) × CoherentOutput)) := MeasurableEquiv.prodAssoc
    let hprob : IsProbabilityMeasure ((ν ⊗ₘ R ⊗ₘ W.comap Prod.fst measurable_fst).map he) :=
      (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).mpr inferInstance
    exact (hinvariance hJ).trans (coherent_coordinate_conditional_information ν R μ _ hx)
  have hRows (a : A) :
      (fadingHybridBlockLaw μ₁ μ₂ (i.val+1) (x a)).map E =
        (R a).prod (fadingReceiverKernel μ₁ (x a i)) ∧
      (fadingHybridBlockLaw μ₁ μ₂ i.val (x a)).map E =
        (R a).prod (fadingReceiverKernel μ₂ (x a i)) := by
    obtain ⟨hl,hr⟩ := fadingHybridBlockLaw_split μ₁ μ₂ (x a) i
    change (fadingHybridBlockLaw μ₁ μ₂ i.val (x a)).map E = _ at hl
    change (fadingHybridBlockLaw μ₁ μ₂ (i.val+1) (x a)).map E = _ at hr
    rw [hrest a, hl, Measure.fst_prod]
    exact ⟨hr,rfl⟩
  exact ⟨hprod _ μ₁ (fun a => (hRows a).1), hprod _ μ₂ (fun a => (hRows a).2)⟩

/-- The more-capable comparison of the increments in the actual hybrid
experiment, with a shared conditional input distribution. -/
theorem fadingHybrid_conditional_information_le {A : Type*} [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] [StandardBorelSpace A] [Nonempty A] {n : ℕ}
    (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (ν : Measure A) [IsProbabilityMeasure ν] (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (hμ₂ : Integrable id (μ₂.map (fun h => ‖h‖^2)))
    (horder : ∀ a > 0, (∫ s, min s a ∂μ₂.map (fun h => ‖h‖^2)) ≤
      ∫ s, min s a ∂μ₁.map (fun h => ‖h‖^2))
    (x : A → Fin (n+1) → ℂ) (i : Fin (n+1)) :
    jointOutputConditionalInformation (fadingHybridSplitJoint ν μ₁ μ₂ x i i.val) ≤
      jointOutputConditionalInformation (fadingHybridSplitJoint ν μ₁ μ₂ x i (i.val+1)) := by
  let R := fadingHybridRestKernel μ₁ μ₂ x i
  let p (a : A) := x a i
  have hp : Measurable p := measurable_of_countable _
  let P := (R†ν).map p
  let hP : IsMarkovKernel P := Kernel.IsMarkovKernel.map (R†ν) hp
  have hM : P ∘ₘ (R ∘ₘ ν) = ν.map p := by
    unfold P
    rw [← Kernel.deterministic_comp_eq_map hp, ← Measure.comp_assoc, posterior_comp_self,
      Measure.deterministic_comp_eq_map hp]
  have hI : Integrable (fun z : ℂ => ‖z‖^2) (P ∘ₘ (R ∘ₘ ν)) := by
    rw [hM, integrable_map_measure (by fun_prop) hp.aemeasurable]
    exact Integrable.of_finite
  obtain ⟨h₁,h₂⟩ := fadingHybrid_conditional_information ν μ₁ μ₂ x i
  rw [h₁,h₂]
  exact fading_conditionalInformation_le hImmse μ₁ μ₂ hμ₁ hμ₂ horder
    (R ∘ₘ ν) P hI

/-- The deterministic finite-source block more-capable inequality obtained
by summing the actual conditional coordinate comparisons. -/
theorem fadingHybrid_block_moreCapable {A : Type*} [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] [StandardBorelSpace A] [Nonempty A] {n : ℕ}
    (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (ν : Measure A) [IsProbabilityMeasure ν] (hA : 0 < Fintype.card A)
    (hν : ∀ a : A, ν {a} = (Fintype.card A : ℝ≥0∞)⁻¹)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (hμ₂ : Integrable id (μ₂.map (fun h => ‖h‖^2)))
    (horder : ∀ a > 0, (∫ s, min s a ∂μ₂.map (fun h => ‖h‖^2)) ≤
      ∫ s, min s a ∂μ₁.map (fun h => ‖h‖^2))
    (x : A → Fin (n+1) → ℂ) :
    jointInformation (ν ⊗ₘ fadingHybridKernel μ₁ μ₂ 0 x) ≤
      jointInformation (ν ⊗ₘ fadingHybridKernel μ₁ μ₂ (n+1) x) := by
  have hfin (k : ℕ) := fadingHybrid_information_finite ν hA hν μ₁ μ₂ x k
  have hT := fadingHybrid_information_telescope ν μ₁ μ₂ x (fun k _ => hfin k)
  apply (ENNReal.toReal_le_toReal (hfin 0) (hfin _)).mp
  apply sub_nonneg.mp
  rw [hT]
  apply Finset.sum_nonneg
  intro i _
  have hnew : jointInformation (fadingHybridSplitJoint ν μ₁ μ₂ x i (i.val+1)) ≠ ⊤ := by
    unfold fadingHybridSplitJoint
    rw [jointInformation_map_snd_equiv]
    exact hfin _
  have hcond : jointOutputConditionalInformation (fadingHybridSplitJoint ν μ₁ μ₂ x i (i.val+1)) ≠ ⊤ :=
    ne_top_of_le_ne_top hnew (by rw [jointInformation_output_chain]; exact le_add_self)
  exact sub_nonneg.mpr (ENNReal.toReal_mono hcond
    (fadingHybrid_conditional_information_le hImmse ν μ₁ μ₂ hμ₁ hμ₂ horder x i))

open Lean in
run_cmd do
  for result in #[``coherent_coordinate_conditional_information,
      ``fadingHybrid_conditional_information, ``fadingHybrid_conditional_information_le,
      ``fadingHybrid_block_moreCapable] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
