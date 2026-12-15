import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FlashLimits

/-! Disintegration of coherent mutual information over the receiver's gain. -/

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {U : Type*} [MeasurableSpace U]

private instance : IsProbabilityMeasure circularNoise := by
  unfold circularNoise
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Conditional joint law of the auxiliary and the noisy output at a fixed gain. -/
noncomputable def fixedGainJointKernel (ρ : Measure (U × ℂ)) : Kernel ℂ (U × ℂ) :=
  ((Kernel.id : Kernel ℂ ℂ) ×ₖ Kernel.const ℂ (ρ.prod circularNoise)).map
    (fun p : ℂ × ((U × ℂ) × ℂ) => (p.2.1.1, p.1 * p.2.1.2 + p.2.2))

instance (ρ : Measure (U × ℂ)) [IsProbabilityMeasure ρ] :
    IsMarkovKernel (fixedGainJointKernel ρ) := by
  unfold fixedGainJointKernel
  apply Kernel.IsMarkovKernel.map
  fun_prop

theorem fixedGainJointKernel_apply (ρ : Measure (U × ℂ)) [IsProbabilityMeasure ρ] (h : ℂ) :
    fixedGainJointKernel ρ h =
      (ρ.prod circularNoise).map (fun p : (U × ℂ) × ℂ => (p.1.1, h * p.1.2 + p.2)) := by
  unfold fixedGainJointKernel
  rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map (by fun_prop) measurable_prodMk_left]
  rfl

private theorem fixedGainJointKernel_fst (ρ : Measure (U × ℂ)) [IsProbabilityMeasure ρ] (h : ℂ) :
    (fixedGainJointKernel ρ h).fst = ρ.fst := by
  rw [fixedGainJointKernel_apply, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
  change (ρ.prod circularNoise).map (Prod.fst ∘ Prod.fst) = ρ.fst
  rw [← Measure.map_map measurable_fst measurable_fst]
  change (ρ.prod circularNoise).fst.map Prod.fst = ρ.fst
  rw [Measure.fst_prod]
  rfl

/-- Move the receiver-side gain beside the noisy output. -/
def coherentRearrangement : (ℂ × (U × ℂ)) ≃ᵐ (U × (ℂ × ℂ)) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun p : ℂ × (U × ℂ) => (p.2.1, p.1, p.2.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : U × (ℂ × ℂ) => (p.2.1, p.1, p.2.2))
    fun_prop

private theorem map_fixedGainJointKernel (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (ρ : Measure (U × ℂ)) [IsProbabilityMeasure ρ] :
    ((Kernel.id : Kernel U U) ∥ₖ fadingReceiverKernel μ) ∘ₘ ρ =
      (μ ⊗ₘ fixedGainJointKernel ρ).map coherentRearrangement := by
  ext S hS
  rw [Measure.bind_apply hS (Kernel.aemeasurable _),
    Measure.map_apply coherentRearrangement.measurable hS,
    Measure.compProd_apply (coherentRearrangement.measurable hS)]
  let F : (U × ℂ) × ℂ → ℝ≥0∞ := fun q =>
    circularNoise ((fun z : ℂ => (q.1.1, q.2, q.2 * q.1.2 + z)) ⁻¹' S)
  let G : ((U × ℂ) × ℂ) × ℂ → U × (ℂ × ℂ) :=
    fun p => (p.1.1.1, p.1.2, p.1.2 * p.1.1.2 + p.2)
  have hG : Measurable G := by dsimp [G]; fun_prop
  have hF : Measurable F := measurable_measure_prodMk_left (hG hS)
  have hleft (q : U × ℂ) :
      (((Kernel.id : Kernel U U) ∥ₖ fadingReceiverKernel μ) q) S =
        ∫⁻ h, F (q, h) ∂μ := by
    rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_apply measurable_prodMk_left hS, fadingReceiverKernel_apply, fadingReceiverLaw,
      Measure.map_apply (by fun_prop) (measurable_prodMk_left hS),
      Measure.prod_apply ((by fun_prop : Measurable _) (measurable_prodMk_left hS))]
    rfl
  have hright (h : ℂ) :
      fixedGainJointKernel ρ h (Prod.mk h ⁻¹' (coherentRearrangement ⁻¹' S)) =
        ∫⁻ q, F (q, h) ∂ρ := by
    have ht : MeasurableSet (Prod.mk h ⁻¹' (coherentRearrangement ⁻¹' S)) :=
      measurable_prodMk_left (coherentRearrangement.measurable hS)
    rw [fixedGainJointKernel_apply, Measure.map_apply (by fun_prop) ht,
      Measure.prod_apply ((by fun_prop : Measurable _) ht)]
    rfl
  simp_rw [hleft, hright]
  exact lintegral_lintegral_swap hF.aemeasurable

private theorem coherentReference_map (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (ρ : Measure (U × ℂ)) [IsProbabilityMeasure ρ] :
    let κ := fixedGainJointKernel ρ
    let J := (μ ⊗ₘ κ).map coherentRearrangement
    J.fst.prod J.snd =
      (μ ⊗ₘ (Kernel.const ℂ ρ.fst ×ₖ κ.map Prod.snd)).map coherentRearrangement := by
  dsimp only
  have hfst : ((μ ⊗ₘ fixedGainJointKernel ρ).map coherentRearrangement).fst = ρ.fst := by
    have hm : (Prod.fst ∘ (coherentRearrangement : (ℂ × (U × ℂ)) → U × (ℂ × ℂ))) =
        Prod.fst ∘ Prod.snd := rfl
    rw [Measure.fst, Measure.map_map measurable_fst coherentRearrangement.measurable, hm,
      ← Measure.map_map measurable_fst measurable_snd]
    change ((μ ⊗ₘ fixedGainJointKernel ρ).snd).fst = _
    ext s hs
    rw [Measure.fst_apply hs, Measure.snd_compProd,
      Measure.bind_apply (measurable_fst hs) (Kernel.aemeasurable _)]
    simp_rw [← Measure.fst_apply hs, fixedGainJointKernel_fst, lintegral_const, measure_univ, mul_one]
  have hsnd : ((μ ⊗ₘ fixedGainJointKernel ρ).map coherentRearrangement).snd =
      μ ⊗ₘ ((fixedGainJointKernel ρ).map Prod.snd) := by
    rw [Measure.snd, Measure.map_map measurable_snd coherentRearrangement.measurable,
      Measure.compProd_map measurable_snd]
    rfl
  rw [hfst, hsnd]
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.map_apply coherentRearrangement.measurable (hs.prod ht),
    Measure.compProd_apply (coherentRearrangement.measurable (hs.prod ht))]
  have he (h : ℂ) : Prod.mk h ⁻¹' (coherentRearrangement ⁻¹' (s ×ˢ t)) =
      s ×ˢ (Prod.mk h ⁻¹' t) := rfl
  simp_rw [he, Kernel.prod_apply, Kernel.const_apply, Measure.prod_prod,
    lintegral_const_mul' _ _ (measure_ne_top ρ.fst s), ← Measure.compProd_apply ht]

/-- The coherent mutual information is the mean of the fixed-gain joint
mutual information in the extended nonnegative reals. -/
theorem fadingAuxiliaryInformation_eq_lintegral (μ : Measure ℂ) [IsProbabilityMeasure μ]
    [MeasurableSpace.CountableOrCountablyGenerated ℂ (U × ℂ)]
    (ρ : Measure (U × ℂ)) [IsProbabilityMeasure ρ] :
    fadingAuxiliaryInformation μ ρ = ∫⁻ h, jointInformation (fixedGainJointKernel ρ h) ∂μ := by
  let : IsMarkovKernel ((fixedGainJointKernel ρ).map Prod.snd) :=
    Kernel.IsMarkovKernel.map _ measurable_snd
  rw [fadingAuxiliaryInformation, map_fixedGainJointKernel, jointInformation,
    coherentReference_map, flash_klDiv_map_equiv, GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral]
  apply lintegral_congr
  intro h
  rw [jointInformation, fixedGainJointKernel_fst, Kernel.prod_apply, Kernel.const_apply,
    Kernel.map_apply _ measurable_snd]
  rfl

/-- A measurable bijection of the receiver output preserves mutual information. -/
theorem jointInformation_map_snd_equiv {Y Z : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z]
    (ρ : Measure (U × Y)) [IsFiniteMeasure ρ] (e : Y ≃ᵐ Z) :
    jointInformation (ρ.map ((MeasurableEquiv.refl U).prodCongr e)) = jointInformation ρ := by
  let E := (MeasurableEquiv.refl U).prodCongr e
  have hfst : (ρ.map E).fst = ρ.fst := by
    rw [Measure.fst, Measure.map_map measurable_fst E.measurable]
    rfl
  have hsnd : (ρ.map E).snd = ρ.snd.map e := by
    rw [Measure.snd, Measure.map_map measurable_snd E.measurable,
      Measure.snd, Measure.map_map e.measurable measurable_snd]
    rfl
  have hprod := Measure.map_prod_map ρ.fst ρ.snd (measurable_id : Measurable (id : U → U)) e.measurable
  rw [Measure.map_id] at hprod
  change jointInformation (ρ.map E) = _
  rw [jointInformation, jointInformation, hfst, hsnd, hprod]
  exact flash_klDiv_map_equiv _ _ E

/-- The flash input paired with itself as the auxiliary in the more-capable
comparison. -/
noncomputable def flashInputJoint (a Δ : ℝ) : Measure (ℂ × ℂ) :=
  (flashBinaryLaw (Real.exp (-a * Δ^2))).map (fun b => (flashSymbol Δ b, flashSymbol Δ b))

theorem flashInputJoint_probability (a Δ : ℝ) (hε : Real.exp (-a * Δ^2) ≤ 1) :
    IsProbabilityMeasure (flashInputJoint a Δ) := by
  unfold flashInputJoint
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    (flashBinaryLaw_probability _ (Real.exp_nonneg _) hε)

private theorem phase_exists (h : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ u * (‖h‖ : ℂ) = h := by
  by_cases hz : h = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  have hn : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hc : (‖h‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  refine ⟨h / (‖h‖ : ℂ), ?_, div_mul_cancel₀ h hc⟩
  rw [Complex.norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg h), div_self hn]

/-- A fixed-gain circular Gaussian channel depends on the complex gain only
through its modulus, for any Borel joint law of the auxiliary and input. -/
theorem fixedGainJointInformation_eq_modulus (ρ : Measure (U × ℂ)) [IsProbabilityMeasure ρ]
    (h : ℂ) :
    jointInformation (fixedGainJointKernel ρ h) =
      jointInformation (fixedGainJointKernel ρ (‖h‖ : ℂ)) := by
  obtain ⟨u, hu, hphase⟩ := phase_exists h
  have hune : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  let e := MeasurableEquiv.mulLeft₀ u hune
  let E := (MeasurableEquiv.refl U).prodCongr e
  have hm : fixedGainJointKernel ρ h = (fixedGainJointKernel ρ (‖h‖ : ℂ)).map E := by
    have hrotate := Measure.map_prod_map ρ circularNoise
      (measurable_id : Measurable (id : U × ℂ → U × ℂ)) e.measurable
    rw [Measure.map_id, show circularNoise.map e = circularNoise from circularNoise_map_unit u hu]
      at hrotate
    rw [fixedGainJointKernel_apply, fixedGainJointKernel_apply,
      Measure.map_map E.measurable (by fun_prop)]
    nth_rw 1 [hrotate]
    rw [Measure.map_map (by fun_prop) (measurable_id.prodMap e.measurable)]
    congr 1
    funext p
    change (p.1.1, h * p.1.2 + u * p.2) =
      (p.1.1, u * ((‖h‖ : ℂ) * p.1.2 + p.2))
    rw [mul_add, ← mul_assoc, hphase]
  rw [hm]
  exact jointInformation_map_snd_equiv _ e

/-- Fixed complex gains reduce to the real nonnegative amplitude by a
measurable rotation of the observed output. -/
theorem fixedGain_flash_jointInformation (a Δ : ℝ) (h : ℂ)
    (hε : Real.exp (-a * Δ^2) ≤ 1) :
    jointInformation (fixedGainJointKernel (flashInputJoint a Δ) h) =
      jointInformation (flashCircularJoint a Δ (‖h‖ ^ 2)) := by
  let : IsProbabilityMeasure (flashInputJoint a Δ) := flashInputJoint_probability a Δ hε
  let μ := flashBinaryLaw (Real.exp (-a * Δ^2))
  let : IsProbabilityMeasure μ := flashBinaryLaw_probability _ (Real.exp_nonneg _) hε
  obtain ⟨u, hu, hphase⟩ := phase_exists h
  have hune : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  let e := MeasurableEquiv.mulLeft₀ u hune
  let E := (MeasurableEquiv.refl ℂ).prodCongr e
  let J := flashCircularJoint a Δ (‖h‖ ^ 2)
  have hJ : IsProbabilityMeasure J := by
    rw [show J = flashCircularJoint a Δ (‖h‖ ^ 2) from rfl, flashCircularJoint_eq_map]
    have hsig : Measurable (flashSymbol Δ) := measurable_of_countable _
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
      (inferInstanceAs (IsProbabilityMeasure (μ.prod circularNoise)))
  have hm : fixedGainJointKernel (flashInputJoint a Δ) h = J.map E := by
    let g : Bool → ℂ × ℂ := fun b => (flashSymbol Δ b, flashSymbol Δ b)
    have hg : Measurable g := measurable_of_countable _
    have hprod := Measure.map_prod_map μ circularNoise hg (measurable_id : Measurable (id : ℂ → ℂ))
    rw [Measure.map_id] at hprod
    have hrotate := Measure.map_prod_map μ circularNoise (measurable_id : Measurable (id : Bool → Bool))
      e.measurable
    have he : circularNoise.map e = circularNoise := circularNoise_map_unit u hu
    rw [Measure.map_id, he] at hrotate
    rw [fixedGainJointKernel_apply, show flashInputJoint a Δ = μ.map g from rfl, hprod,
      Measure.map_map (by fun_prop) (hg.prodMap measurable_id)]
    rw [show J = flashCircularJoint a Δ (‖h‖ ^ 2) from rfl, flashCircularJoint_eq_map]
    have hsig : Measurable (flashSymbol Δ) := measurable_of_countable _
    rw [Measure.map_map E.measurable (by fun_prop)]
    nth_rw 1 [hrotate]
    rw [Measure.map_map (by fun_prop) (measurable_id.prodMap e.measurable)]
    congr 1
    funext p
    change (flashSymbol Δ p.1, h * flashSymbol Δ p.1 + u * p.2) =
      (flashSymbol Δ p.1, u * ((Real.sqrt (‖h‖ ^ 2) : ℂ) * flashSymbol Δ p.1 + p.2))
    rw [Real.sqrt_sq (norm_nonneg h), mul_add, ← mul_assoc, hphase]
  rw [hm]
  exact jointInformation_map_snd_equiv J e

theorem fadingFlash_normalized_eq_integral (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (a Δ : ℝ) (hΔ : 1 ≤ Δ) (hε : Real.exp (-a * Δ^2) ≤ 1 / 2) :
    fadingAuxiliaryInformation μ (flashInputJoint a Δ) ≠ ∞ ∧
    (fadingAuxiliaryInformation μ (flashInputJoint a Δ)).toReal /
        (Δ^2 * Real.exp (-a * Δ^2)) =
      ∫ s, normalizedFlash a Δ s ∂μ.map (fun h => ‖h‖ ^ 2) := by
  let p := Δ^2 * Real.exp (-a * Δ^2)
  have hΔ0 : 0 < Δ := zero_lt_one.trans_le hΔ
  have hε1 : Real.exp (-a * Δ^2) < 1 := hε.trans_lt (by norm_num)
  let : IsProbabilityMeasure (flashInputJoint a Δ) := flashInputJoint_probability a Δ hε1.le
  let F : ℂ → ℝ≥0∞ := fun h => jointInformation (fixedGainJointKernel (flashInputJoint a Δ) h)
  let G : ℂ → ℝ := fun h => normalizedFlash a Δ (‖h‖ ^ 2)
  have hn h : F h ≠ ∞ := by
    dsimp [F]
    rw [fixedGain_flash_jointInformation a Δ h hε1.le]
    exact flashCircularInformation_ne_top a Δ _ hΔ0 hε1
  have ht h : (F h).toReal = flashGaussianLogIntegrals a Δ (‖h‖ ^ 2) := by
    dsimp [F]
    rw [fixedGain_flash_jointInformation a Δ h hε1.le,
      flashCircularInformation_eq_real a Δ _ hΔ0 hε1.le,
      flashGaussian_realInformation_eq a Δ _ (sq_nonneg _) hε]
  have hp0 : 0 < p := mul_pos (sq_pos_of_ne_zero hΔ0.ne') (Real.exp_pos _)
  have hp : p ≠ 0 := hp0.ne'
  have hg : Measurable G := (measurable_normalizedFlash a Δ).comp (by fun_prop)
  have he : F = fun h => ENNReal.ofReal (G h * p) := by
    funext h
    rw [show G h * p = (F h).toReal by dsimp [G, normalizedFlash]; rw [div_mul_cancel₀ _ hp, ht],
      ENNReal.ofReal_toReal (hn h)]
  have hf : Measurable F := by
    rw [he]
    exact ENNReal.measurable_ofReal.comp (hg.mul_const p)
  have hfbound : (∫⁻ h, F h ∂μ) ≤ ∫⁻ _h, ENNReal.ofReal ((a + 1) * p) ∂μ := by
    apply lintegral_mono
    rw [he]
    intro h
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (flashGaussianLogIntegrals_uniform a Δ (‖h‖ ^ 2) hΔ (sq_nonneg _) hε).2 hp0.le)
  have hfin : (∫⁻ h, F h ∂μ) < ∞ := lt_of_le_of_lt hfbound (by simp)
  refine ⟨?_, ?_⟩
  · rw [fadingAuxiliaryInformation_eq_lintegral]
    exact hfin.ne
  rw [fadingAuxiliaryInformation_eq_lintegral, ← integral_toReal hf.aemeasurable
      (.of_forall fun h => lt_top_iff_ne_top.mpr (hn h)),
    integral_map_of_stronglyMeasurable (by fun_prop) (measurable_normalizedFlash a Δ).stronglyMeasurable,
    ← integral_div]
  exact integral_congr_ae (.of_forall fun h => by
    change (F h).toReal / p = G h
    rw [ht]
    rfl)

private theorem flashInputJoint_fst (a Δ : ℝ) :
    (flashInputJoint a Δ).fst = (flashBinaryLaw (Real.exp (-a * Δ^2))).map (flashSymbol Δ) := by
  rw [flashInputJoint, Measure.fst, Measure.map_map measurable_fst (measurable_of_countable _)]
  rfl

private theorem flashInputJoint_eq_map_diagonal (a Δ : ℝ) :
    flashInputJoint a Δ = (flashInputJoint a Δ).fst.map (fun x => (x, x)) := by
  rw [flashInputJoint_fst, Measure.map_map (by fun_prop) (measurable_of_countable _)]
  rfl

private theorem flashInputJoint_power (a Δ : ℝ) :
    (∫ x, ‖x‖ ^ 2 ∂(flashInputJoint a Δ).fst) = Δ^2 * Real.exp (-a * Δ^2) := by
  have he : (flashInputJoint a Δ).fst = (flashCircularJoint a Δ 0).fst := by
    rw [flashInputJoint_fst, flashCircularJoint_fst, flashBinaryLaw,
      Measure.map_add _ _ (measurable_of_countable _),
      Measure.map_smul _ (measurable_of_countable _).aemeasurable,
      Measure.map_smul _ (measurable_of_countable _).aemeasurable,
      Measure.map_dirac' (measurable_of_countable _), Measure.map_dirac' (measurable_of_countable _)]
    rfl
  rw [he, flashCircularJoint_input_power]

/-- Theorem 2(b) → (c), in the paper's equivalent integrated-truncation
form. More-capable comparison at one positive power cap suffices. -/
theorem truncation_order_of_fading_moreCapable (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (P : ℝ) (hP : 0 < P)
    (hcmp : ∀ (ν : Measure ℂ) [IsProbabilityMeasure ν],
      Integrable (fun x => ‖x‖ ^ 2) ν → (∫ x, ‖x‖ ^ 2 ∂ν) ≤ P →
      fadingAuxiliaryInformation μ₂ (ν.map (fun x => (x, x))) ≤
        fadingAuxiliaryInformation μ₁ (ν.map (fun x => (x, x)))) (a : ℝ) (ha : 0 < a) :
    (∫ s, min s a ∂μ₂.map (fun h => ‖h‖ ^ 2)) ≤
      ∫ s, min s a ∂μ₁.map (fun h => ‖h‖ ^ 2) := by
  have hm : Measurable (fun h : ℂ => ‖h‖ ^ 2) := by fun_prop
  have hint (μ : Measure ℂ) [IsProbabilityMeasure μ] :
      Filter.Tendsto (fun Δ => ∫ s, normalizedFlash a Δ s ∂μ.map (fun h => ‖h‖ ^ 2))
        Filter.atTop (nhds (∫ s, min s a ∂μ.map (fun h => ‖h‖ ^ 2))) := by
    let : IsProbabilityMeasure (μ.map (fun h => ‖h‖ ^ 2)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    exact integral_normalizedFlash_tendsto _ ((ae_map_iff hm.aemeasurable
      measurableSet_Ici).mpr (.of_forall fun h => sq_nonneg ‖h‖)) a ha
  refine le_of_tendsto_of_tendsto (hint μ₂) (hint μ₁) ?_
  filter_upwards [flash_eventually a ha, (flashInputPower_tendsto a ha).eventually_lt_const hP] with Δ hΔ hpow
  let R := flashInputJoint a Δ
  let : IsProbabilityMeasure R := flashInputJoint_probability a Δ (hΔ.2.trans (by norm_num))
  have hdiag : R = R.fst.map (fun x => (x, x)) := flashInputJoint_eq_map_diagonal a Δ
  have hI : Integrable (fun x => ‖x‖ ^ 2) R.fst := by
    rw [show R.fst = (flashInputJoint a Δ).fst from rfl, flashInputJoint_fst, flashBinaryLaw,
      Measure.map_add _ _ (measurable_of_countable _),
      Measure.map_smul _ (measurable_of_countable _).aemeasurable,
      Measure.map_smul _ (measurable_of_countable _).aemeasurable,
      Measure.map_dirac' (measurable_of_countable _), Measure.map_dirac' (measurable_of_countable _)]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have h := hcmp R.fst hI (by rw [show R = flashInputJoint a Δ from rfl, flashInputJoint_power]; exact hpow.le)
  rw [← hdiag] at h
  have h₂ := fadingFlash_normalized_eq_integral μ₂ a Δ hΔ.1 hΔ.2
  have h₁ := fadingFlash_normalized_eq_integral μ₁ a Δ hΔ.1 hΔ.2
  rw [← h₂.2, ← h₁.2]
  exact div_le_div_of_nonneg_right ((ENNReal.toReal_le_toReal h₂.1 h₁.1).mpr h)
    (mul_nonneg (sq_nonneg Δ) (Real.exp_nonneg _))

end InfoTheory.PaperProofs.FadingBcStochasticOrders
