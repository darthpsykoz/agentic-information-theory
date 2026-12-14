import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianSemigroup
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! Finite-block Gaussian degradation with arbitrary message/input laws. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

variable {M : Type*} [MeasurableSpace M] {n : ℕ}

/-- Mutual information in nats, defined on the joint message/observation law. -/
def blockMutualInformation (μ : Measure (M × (Fin n → ℝ))) : ℝ≥0∞ :=
  klDiv μ (μ.fst.prod μ.snd)

/-- Add an independent centered Gaussian with coordinate variance `t` to
the second coordinate of a message/input law. -/
def noisyMessageLaw (μ : Measure (M × (Fin n → ℝ))) (t : ℝ) :
    Measure (M × (Fin n → ℝ)) :=
  (μ.prod (RdpFisherWassersteinLaw.heatNoise n t)).map (fun p => (p.1.1, p.1.2 + p.2))

instance (μ : Measure (M × (Fin n → ℝ))) [IsProbabilityMeasure μ] (t : ℝ) :
    IsProbabilityMeasure (noisyMessageLaw μ t) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private theorem fst_noisyMessageLaw (μ : Measure (M × (Fin n → ℝ))) (t : ℝ) :
    (noisyMessageLaw μ t).fst = μ.fst := by
  change (noisyMessageLaw μ t).map Prod.fst = μ.map Prod.fst
  rw [noisyMessageLaw, Measure.map_map measurable_fst (by fun_prop)]
  change (μ.prod (RdpFisherWassersteinLaw.heatNoise n t)).map (Prod.fst ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod]
  simp

private theorem snd_noisyMessageLaw (μ : Measure (M × (Fin n → ℝ)))
    [IsProbabilityMeasure μ] (t : ℝ) :
    (noisyMessageLaw μ t).snd = RdpFisherWassersteinLaw.forwardGaussianLaw μ.snd t := by
  change (noisyMessageLaw μ t).map Prod.snd = _
  rw [noisyMessageLaw, RdpFisherWassersteinLaw.forwardGaussianLaw_eq_conv,
    Measure.map_map measurable_snd (by fun_prop), Measure.conv]
  change _ = ((μ.map Prod.snd).prod (RdpFisherWassersteinLaw.heatNoise n t)).map _
  rw [← Measure.map_id (μ := RdpFisherWassersteinLaw.heatNoise n t),
    Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Measure.map_id]
  rfl

private theorem noisyMessageLaw_prod (π : Measure M) (ν : Measure (Fin n → ℝ))
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν] (t : ℝ) :
    noisyMessageLaw (π.prod ν) t = π.prod (RdpFisherWassersteinLaw.forwardGaussianLaw ν t) := by
  let η := RdpFisherWassersteinLaw.heatNoise n t
  let add : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun p => p.1 + p.2
  have hadd : Measurable add := by fun_prop
  rw [RdpFisherWassersteinLaw.forwardGaussianLaw_eq_conv, Measure.conv]
  change ((π.prod ν).prod η).map (fun p => (p.1.1, p.1.2 + p.2)) =
      π.prod ((ν.prod η).map add)
  have hπ : (π.map id).prod ((ν.prod η).map add) = π.prod ((ν.prod η).map add) := by
    rw [Measure.map_id]
  rw [← hπ, Measure.map_prod_map _ _ measurable_id hadd, ← Measure.prodAssoc_prod,
    Measure.map_map (measurable_id.prodMap hadd) (MeasurableEquiv.measurable _)]
  rfl

/-- The Gaussian garbling at the level of the joint message/output law.
Adding independent noise of variance `t` to the existing observation of
variance `s` gives exactly the joint law at variance `s+t`. -/
theorem noisyMessageLaw_semigroup (μ : Measure (M × (Fin n → ℝ)))
    [IsProbabilityMeasure μ] {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    noisyMessageLaw (noisyMessageLaw μ s) t = noisyMessageLaw μ (s + t) := by
  let ηs := RdpFisherWassersteinLaw.heatNoise n s
  let ηt := RdpFisherWassersteinLaw.heatNoise n t
  let Obs : (M × (Fin n → ℝ)) × (Fin n → ℝ) → M × (Fin n → ℝ) :=
    fun p => (p.1.1, p.1.2 + p.2)
  let add : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun p => p.1 + p.2
  have hObs : Measurable Obs := by fun_prop
  have hadd : Measurable add := by fun_prop
  have hη : (ηs.prod ηt).map add = RdpFisherWassersteinLaw.heatNoise n (s + t) :=
    RdpFisherWassersteinLaw.heatNoise_conv hs ht
  change (((μ.prod ηs).map Obs).prod ηt).map Obs = _
  have ht' : ηt.map id = ηt := Measure.map_id
  rw [← ht', Measure.map_prod_map _ _ hObs measurable_id,
    Measure.map_map hObs (hObs.prodMap measurable_id)]
  change (((μ.prod ηs).prod ηt).map (Obs ∘ Prod.map Obs id)) =
    (μ.prod (RdpFisherWassersteinLaw.heatNoise n (s + t))).map Obs
  rw [← hη]
  have hμ : μ.map id = μ := Measure.map_id
  rw [← hμ, Measure.map_prod_map _ _ measurable_id hadd,
    ← Measure.prodAssoc_prod, Measure.map_map hObs (measurable_id.prodMap hadd),
    Measure.map_map (hObs.comp (measurable_id.prodMap hadd)) (MeasurableEquiv.measurable _)]
  simp only [Measure.map_id]
  congr 1
  funext p
  change (p.1.1.1, p.1.1.2 + p.1.2 + p.2) = (p.1.1.1, p.1.1.2 + (p.1.2 + p.2))
  rw [add_assoc]

/-- Adding independent Gaussian noise cannot increase the information
about the original message. -/
theorem blockMutualInformation_noisy_le (μ : Measure (M × (Fin n → ℝ)))
    [IsProbabilityMeasure μ] (t : ℝ) :
    blockMutualInformation (noisyMessageLaw μ t) ≤ blockMutualInformation μ := by
  let ν := μ.fst.prod μ.snd
  let η := RdpFisherWassersteinLaw.heatNoise n t
  have hν : (noisyMessageLaw μ t).fst.prod (noisyMessageLaw μ t).snd =
      noisyMessageLaw ν t := by
    rw [fst_noisyMessageLaw, snd_noisyMessageLaw, noisyMessageLaw_prod]
  unfold blockMutualInformation
  rw [hν]
  unfold noisyMessageLaw
  calc
    _ ≤ klDiv (μ.prod η) (ν.prod η) := klDiv_map_le _ _ (by fun_prop)
    _ = klDiv μ ν := by
      rw [← Measure.compProd_const, ← Measure.compProd_const]
      exact klDiv_compProd_left μ ν (Kernel.const _ η)

/-- If Eve has variance `B ≤ A`, every encoder gives at least as much
message information to Eve as to Bob. No independence between the
message and transmitted signal, or input moment assumptions, are needed. -/
theorem messageInformation_le_of_noise_order (μ : Measure (M × (Fin n → ℝ)))
    [IsProbabilityMeasure μ] {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) :
    blockMutualInformation (noisyMessageLaw μ A) ≤
      blockMutualInformation (noisyMessageLaw μ B) := by
  have h := blockMutualInformation_noisy_le (noisyMessageLaw μ B) (A - B)
  rwa [noisyMessageLaw_semigroup μ hB (sub_nonneg.mpr hBA),
    add_comm B, sub_add_cancel] at h

private theorem finiteMessage_domination [Fintype M] [MeasurableSingletonClass M]
    (μ : Measure (M × (Fin n → ℝ))) [IsProbabilityMeasure μ] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ μ ≤ c • (μ.fst.prod μ.snd) := by
  classical
  let inverseMass (m : M) : ℝ≥0∞ := if μ.fst {m} = 0 then 0 else (μ.fst {m})⁻¹
  let c : ℝ≥0∞ := 1 + ∑ m : M, inverseMass m
  have hc : c ≠ ∞ := by
    apply ENNReal.add_ne_top.mpr
    refine ⟨by simp, ENNReal.sum_ne_top.mpr fun m _ => ?_⟩
    dsimp [inverseMass]
    split_ifs with hm
    · simp
    · exact ENNReal.inv_ne_top.mpr hm
  refine ⟨c, by simp [c], hc, Measure.le_iff.mpr fun A hA => ?_⟩
  let sectionAt (m : M) : Set (Fin n → ℝ) := Prod.mk m ⁻¹' A
  let fiber (m : M) : Set (M × (Fin n → ℝ)) := {m} ×ˢ sectionAt m
  have hpartition : A = ⋃ m, fiber m := by
    ext p
    rcases p with ⟨m, x⟩
    simp [fiber, sectionAt]
  have hle (m : M) : μ (fiber m) ≤ c * (μ.snd (sectionAt m) * μ.fst {m}) := by
    by_cases hm : μ.fst {m} = 0
    · have hz : μ (fiber m) ≤ μ.fst {m} := by
        rw [Measure.fst_apply (measurableSet_singleton m)]
        exact measure_mono (fun _ hp => hp.1)
      simpa [hm] using hz
    · have hν : μ (fiber m) ≤ μ.snd (sectionAt m) := by
        rw [Measure.snd_apply (measurable_prodMk_left hA)]
        exact measure_mono (fun _ hp => hp.2)
      have hcm : (μ.fst {m})⁻¹ ≤ c := by
        have := Finset.single_le_sum (f := inverseMass) (fun _ _ => zero_le)
          (Finset.mem_univ m)
        exact (show (μ.fst {m})⁻¹ ≤ ∑ i : M, inverseMass i by simpa [inverseMass, hm] using this).trans
          (le_add_left (le_refl _))
      calc
        _ ≤ μ.snd (sectionAt m) := hν
        _ = (μ.fst {m})⁻¹ * (μ.snd (sectionAt m) * μ.fst {m}) := by
          rw [mul_comm (μ.snd (sectionAt m)), ← mul_assoc,
            ENNReal.inv_mul_cancel hm (measure_ne_top _ _), one_mul]
        _ ≤ _ := by gcongr
  have hsum : μ (A) ≤ ∑ m : M, μ (fiber m) := by
    rw [hpartition]
    simpa only [tsum_fintype] using (measure_iUnion_le (μ := μ) fiber)
  rw [smul_apply, Measure.prod_apply hA, lintegral_fintype, smul_eq_mul, Finset.mul_sum]
  exact hsum.trans (Finset.sum_le_sum fun m _ => hle m)

/-- Mutual information is finite for every probability law on a finite
message alphabet and an arbitrary block observation. -/
theorem blockMutualInformation_ne_top [Fintype M] [MeasurableSingletonClass M]
    (μ : Measure (M × (Fin n → ℝ))) [IsProbabilityMeasure μ] :
    blockMutualInformation μ ≠ ∞ := by
  obtain ⟨c, hc0, hc, hdom⟩ := finiteMessage_domination μ
  let ν := μ.fst.prod μ.snd
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hdom
  have hscaled : c⁻¹ • μ ≤ ν := by
    apply Measure.le_iff'.mpr
    intro S
    have h : c⁻¹ * μ S ≤ c⁻¹ * (c * ν S) := by
      have hS := Measure.le_iff'.mp hdom S
      rw [smul_apply, smul_eq_mul] at hS
      gcongr
    simpa only [smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul]
      using h
  have hd := Measure.rnDeriv_le_one_of_le hscaled
  have heq := Measure.rnDeriv_smul_left_of_ne_top μ ν
    (show c⁻¹ ≠ ∞ by simp [hc0])
  have hbound : ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ c := by
    filter_upwards [hd, heq] with x hx he
    rw [he] at hx
    have hh : c * (c⁻¹ * μ.rnDeriv ν x) ≤ c * 1 := by
      change c⁻¹ * μ.rnDeriv ν x ≤ 1 at hx
      gcongr
    rwa [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc, one_mul, mul_one] at hh
  obtain ⟨K, hK⟩ := (isCompact_Icc.image continuous_klFun).bddAbove
  unfold blockMutualInformation
  refine klDiv_ne_top hac ((integrable_klFun_rnDeriv_iff hac).mp ?_)
  refine (integrable_const K).mono' (measurable_klFun.comp
    (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv μ ν))).aestronglyMeasurable ?_
  filter_upwards [hbound] with x hx
  have hmem : (μ.rnDeriv ν x).toReal ∈ Set.Icc 0 c.toReal :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono hc hx⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg)]
  exact hK ⟨_, hmem, rfl⟩

/-- The nonpositive normalized real mutual-information difference in the
Eve-at-least-as-good branch of the finite-block converse. -/
theorem normalized_messageInformation_difference_nonpos
    [Fintype M] [MeasurableSingletonClass M]
    (μ : Measure (M × (Fin n → ℝ))) [IsProbabilityMeasure μ]
    {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) :
    ((blockMutualInformation (noisyMessageLaw μ A)).toReal -
      (blockMutualInformation (noisyMessageLaw μ B)).toReal) / n ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg n)
  exact sub_nonpos.mpr (ENNReal.toReal_mono (blockMutualInformation_ne_top _)
    (messageInformation_le_of_noise_order μ hB hBA))

/-- The actual additive observation of a signal by fresh Gaussian noise
has the message/output law used in the finite-block converse. -/
theorem noisyMessageLaw_eq_map {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m : Ω → M} {T N : Ω → Fin n → ℝ}
    (hm : Measurable m) (hT : Measurable T) (hN : Measurable N)
    (hInd : (fun ω => (m ω, T ω)) ⟂ᵢ[P] N) {t : ℝ}
    (hLaw : P.map N = RdpFisherWassersteinLaw.heatNoise n t) :
    noisyMessageLaw (P.map (fun ω => (m ω, T ω))) t =
      P.map (fun ω => (m ω, T ω + N ω)) := by
  rw [noisyMessageLaw, ← hLaw, ← hInd.map_prod_eq_prod_map_map
    (hm.prodMk hT).aemeasurable hN.aemeasurable, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The same finite-block bound for the actual Bob and Eve random
variables, each driven by independent Gaussian receiver noise. -/
theorem normalized_outputInformation_difference_nonpos
    [Fintype M] [MeasurableSingletonClass M] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {m : Ω → M} {T NY NZ : Ω → Fin n → ℝ}
    (hm : Measurable m) (hT : Measurable T) (hNY : Measurable NY) (hNZ : Measurable NZ)
    (hY : (fun ω => (m ω, T ω)) ⟂ᵢ[P] NY) (hZ : (fun ω => (m ω, T ω)) ⟂ᵢ[P] NZ)
    {A B : ℝ} (hAY : P.map NY = RdpFisherWassersteinLaw.heatNoise n A)
    (hBZ : P.map NZ = RdpFisherWassersteinLaw.heatNoise n B) (hB : 0 ≤ B) (hBA : B ≤ A) :
    ((blockMutualInformation (P.map (fun ω => (m ω, T ω + NY ω)))).toReal -
      (blockMutualInformation (P.map (fun ω => (m ω, T ω + NZ ω)))).toReal) / n ≤ 0 := by
  rw [← noisyMessageLaw_eq_map P hm hT hNY hY hAY, ← noisyMessageLaw_eq_map P hm hT hNZ hZ hBZ]
  have : IsProbabilityMeasure (P.map (fun ω => (m ω, T ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hm.prodMk hT).aemeasurable).mpr inferInstance
  exact normalized_messageInformation_difference_nonpos _ hB hBA

/-- The zero-power channel reveals no message information at either
receiver. The input is zero almost surely by its power constraint. -/
theorem messageInformation_eq_zero_of_zero_power {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {m : Ω → M} {X S : Ω → Fin n → ℝ}
    (hm : Measurable m) (hS : Measurable S) (hInd : m ⟂ᵢ[P] S)
    (hInt : Integrable (fun ω => ∑ i, X ω i ^ 2) P)
    (hPower : (∫ ω, ∑ i, X ω i ^ 2 ∂P) / n ≤ 0) (hn : 0 < n) (t : ℝ) :
    blockMutualInformation (noisyMessageLaw (P.map (fun ω => (m ω, X ω + S ω))) t) = 0 := by
  have hnonneg (ω : Ω) : 0 ≤ ∑ i, X ω i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hzero : (∫ ω, ∑ i, X ω i ^ 2 ∂P) = 0 :=
    le_antisymm (by simpa using (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp hPower)
      (integral_nonneg hnonneg)
  have hae := (integral_eq_zero_iff_of_nonneg hnonneg hInt).mp hzero
  have hmap : P.map (fun ω => (m ω, X ω + S ω)) = (P.map m).prod (P.map S) := by
    rw [← hInd.map_prod_eq_prod_map_map hm.aemeasurable hS.aemeasurable]
    apply Measure.map_congr
    filter_upwards [hae] with ω hω
    change (∑ i, X ω i ^ 2) = 0 at hω
    have hX0 : X ω = 0 := by
      funext i
      have hi : X ω i ^ 2 ≤ 0 := by
        have h := Finset.single_le_sum (f := fun j => X ω j ^ 2) (fun j _ => sq_nonneg (X ω j))
          (Finset.mem_univ i)
        simpa only [hω] using h
      change X ω i = 0
      nlinarith
    rw [hX0, zero_add]
  have : IsProbabilityMeasure (P.map m) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map S) := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (RdpFisherWassersteinLaw.forwardGaussianLaw (P.map S) t) := by
    rw [RdpFisherWassersteinLaw.forwardGaussianLaw_eq_conv]
    infer_instance
  rw [hmap, noisyMessageLaw_prod, blockMutualInformation, Measure.fst_prod,
    Measure.snd_prod, klDiv_self]

end
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
