import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Degradation
import InfoTheory.Known.Entropy

/-! The finite-message Fano and equivocation step for the actual real-vector observations. -/

open MeasureTheory ProbabilityTheory InformationTheory InfoTheory InfoTheory.Bridge
open scoped ENNReal

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private def finiteMeasureDist {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (ν : Measure A) [IsProbabilityMeasure ν] : ProbDist A where
  pmf a := ν.real {a}
  nonneg _ := ENNReal.toReal_nonneg
  sum_one := by rw [sum_measureReal_singleton]; simp

private theorem toMeasure_finiteMeasureDist {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (ν : Measure A) [IsProbabilityMeasure ν] :
    toMeasure (finiteMeasureDist ν) = ν := by
  apply Measure.ext_of_singleton
  intro a
  rw [toMeasure_singleton]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

private theorem finiteProdLaw_toMeasure {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    (P : ProbDist A) (Q : ProbDist B) : toMeasure (P.prod Q) = (toMeasure P).prod (toMeasure Q) := by
  apply Measure.ext_of_singleton
  rintro ⟨a, b⟩
  rw [toMeasure_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    toMeasure_singleton, toMeasure_singleton]
  exact ENNReal.ofReal_mul (P.nonneg a)

private theorem finiteLaw_fst_toMeasure {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    (P : ProbDist (A × B)) : toMeasure P.fst = (toMeasure P).fst := by
  classical
  apply Measure.ext_of_singleton
  intro a
  rw [toMeasure_singleton, Measure.fst_apply (measurableSet_singleton a)]
  change ENNReal.ofReal (∑ b, P.pmf (a, b)) = _
  rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => P.nonneg (a, b))]
  simp_rw [← toMeasure_singleton]
  rw [← measure_biUnion_finset]
  · congr 1
    ext ⟨a', b⟩
    simp [Prod.ext_iff, Set.preimage, eq_comm]
  · intro b _ b' _ hne
    exact Set.disjoint_singleton.mpr (fun h => hne (congrArg Prod.snd h))
  · exact fun _ _ => measurableSet_singleton _

private theorem finiteLaw_snd_toMeasure {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    (P : ProbDist (A × B)) : toMeasure P.snd = (toMeasure P).snd := by
  classical
  apply Measure.ext_of_singleton
  intro b
  rw [toMeasure_singleton, Measure.snd_apply (measurableSet_singleton b)]
  change ENNReal.ofReal (∑ a, P.pmf (a, b)) = _
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => P.nonneg (a, b))]
  simp_rw [← toMeasure_singleton]
  rw [← measure_biUnion_finset]
  · congr 1
    ext ⟨a, b'⟩
    simp [Prod.ext_iff, Set.preimage, eq_comm]
  · intro a _ a' _ hne
    exact Set.disjoint_singleton.mpr (fun h => hne (congrArg Prod.fst h))
  · exact fun _ _ => measurableSet_singleton _

variable {M : Type*} [Fintype M] [Nonempty M] [MeasurableSpace M] [MeasurableSingletonClass M]
  {n : ℕ}

private theorem uniformMessage_domination (μ : Measure (M × (Fin n → ℝ))) [IsProbabilityMeasure μ]
    (hu : μ.fst = toMeasure (ProbDist.uniform (α := M))) :
    μ ≤ (Fintype.card M : ℝ≥0∞) • (μ.fst.prod μ.snd) := by
  classical
  let K : ℝ≥0∞ := Fintype.card M
  have hK : K ≠ 0 := by simp [K, Fintype.card_ne_zero]
  have hKtop : K ≠ ⊤ := by simp [K]
  have hmass (m : M) : μ.fst {m} = K⁻¹ := by
    rw [hu, toMeasure_singleton]
    change ENNReal.ofReal (1 / (Fintype.card M : ℝ)) = K⁻¹
    rw [one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos)]
    simp [K]
  apply Measure.le_iff.mpr
  intro D hD
  let sectionAt (m : M) : Set (Fin n → ℝ) := Prod.mk m ⁻¹' D
  let fiber (m : M) : Set (M × (Fin n → ℝ)) := {m} ×ˢ sectionAt m
  have hpartition : D = ⋃ m, fiber m := by
    ext ⟨m, x⟩
    simp [fiber, sectionAt]
  have hle (m : M) : μ (fiber m) ≤ K * (μ.snd (sectionAt m) * μ.fst {m}) := by
    rw [hmass, mul_comm (μ.snd (sectionAt m)), ← mul_assoc, ENNReal.mul_inv_cancel hK hKtop, one_mul,
      Measure.snd_apply (measurable_prodMk_left hD)]
    exact measure_mono (fun _ hp => hp.2)
  have hsum : μ D ≤ ∑ m : M, μ (fiber m) := by
    rw [hpartition]
    simpa only [tsum_fintype] using (measure_iUnion_le (μ := μ) fiber)
  rw [smul_apply, Measure.prod_apply hD, lintegral_fintype, smul_eq_mul, Finset.mul_sum]
  exact hsum.trans (Finset.sum_le_sum fun m _ => hle m)

/-- The actual event probability that the decoder of a real observation errs. -/
def blockError (μ : Measure (M × (Fin n → ℝ))) (decode : (Fin n → ℝ) → M) : ℝ :=
  μ.real {p | decode p.2 ≠ p.1}

/-- Message mutual information with the actual block output, in bits. -/
def blockInformationBits (μ : Measure (M × (Fin n → ℝ))) : ℝ :=
  (blockMutualInformation μ).toReal / Real.log 2

/-- Discrete message entropy conditioned on the actual observation, in bits.
The KL term is finite by `blockMutualInformation_ne_top`. -/
def blockEquivocation (μ : Measure (M × (Fin n → ℝ))) [IsProbabilityMeasure μ] : ℝ :=
  shannonEntropy (finiteMeasureDist μ.fst) - blockInformationBits μ

/-- With a uniform finite message, its actual real-observation equivocation
is nonnegative. The joint law is dominated by the product law times the
message count. -/
theorem blockEquivocation_nonneg_of_uniform (μ : Measure (M × (Fin n → ℝ)))
    [IsProbabilityMeasure μ] (hu : μ.fst = toMeasure (ProbDist.uniform (α := M))) :
    0 ≤ blockEquivocation μ := by
  let K : ℝ≥0∞ := Fintype.card M
  let ν := μ.fst.prod μ.snd
  have hK : K ≠ 0 := by simp [K, Fintype.card_ne_zero]
  have hKtop : K ≠ ⊤ := by simp [K]
  have hdom : μ ≤ K • ν := uniformMessage_domination μ hu
  have hscaled : K⁻¹ • μ ≤ ν := by
    apply Measure.le_iff'.mpr
    intro D
    have h := Measure.le_iff'.mp hdom D
    rw [smul_apply, smul_eq_mul] at h
    have h' : K⁻¹ * μ D ≤ K⁻¹ * (K * ν D) := by gcongr
    simpa only [smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hK hKtop, one_mul] using h'
  have hac := Measure.absolutelyContinuous_of_le_smul hdom
  have hr := Measure.rnDeriv_le_one_of_le hscaled
  have heq := Measure.rnDeriv_smul_left_of_ne_top μ ν (show K⁻¹ ≠ ⊤ by simp [hK])
  have hbound : ∀ᵐ x ∂μ, μ.rnDeriv ν x ≤ K := hac.ae_le <| by
    filter_upwards [hr, heq] with x hx he
    rw [he] at hx
    change K⁻¹ * μ.rnDeriv ν x ≤ 1 at hx
    have hh : K * (K⁻¹ * μ.rnDeriv ν x) ≤ K * 1 := by gcongr
    simpa only [← mul_assoc, ENNReal.mul_inv_cancel hK hKtop, one_mul, mul_one] using hh
  have hpos : ∀ᵐ x ∂μ, 0 < μ.rnDeriv ν x := Measure.rnDeriv_pos hac
  have hInt : Integrable (llr μ ν) μ :=
    (klDiv_ne_top_iff.mp (blockMutualInformation_ne_top μ)).2
  have hL : ∀ᵐ x ∂μ, llr μ ν x ≤ Real.log K.toReal := by
    filter_upwards [hbound, hpos] with x hx hp
    exact Real.log_le_log (ENNReal.toReal_pos hp.ne' (ne_top_of_le_ne_top hKtop hx))
      (ENNReal.toReal_mono hKtop hx)
  have hcap : (blockMutualInformation μ).toReal ≤ Real.log (Fintype.card M : ℝ) := by
    change (klDiv μ ν).toReal ≤ _
    rw [toReal_klDiv_of_measure_eq hac (by simp)]
    simpa [K] using (integral_mono_ae hInt (integrable_const (Real.log K.toReal)) hL)
  have hu' : finiteMeasureDist μ.fst = ProbDist.uniform := by
    apply (toMeasure_eq_iff _ _).mp
    rwa [toMeasure_finiteMeasureDist]
  rw [blockEquivocation, hu', Known.shannonEntropy_uniform, sub_nonneg, blockInformationBits, log2]
  exact div_le_div_of_nonneg_right hcap (Real.log_nonneg (by norm_num))

omit [Nonempty M] in
private theorem decodedError_eq (μ : Measure (M × (Fin n → ℝ))) [IsProbabilityMeasure μ]
    (decode : (Fin n → ℝ) → M) (hd : Measurable decode) :
    letI : IsProbabilityMeasure (μ.map (fun p => (p.1, decode p.2))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk (hd.comp measurable_snd)).aemeasurable).mpr inferInstance
    estErrorProb (finiteMeasureDist (μ.map (fun p => (p.1, decode p.2)))) id = blockError μ decode := by
  classical
  have hν : IsProbabilityMeasure (μ.map (fun p : M × (Fin n → ℝ) => (p.1, decode p.2))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk (hd.comp measurable_snd)).aemeasurable).mpr inferInstance
  let D := Finset.univ.filter (fun p : M × M => p.2 ≠ p.1)
  have hD : (D : Set (M × M)) = {p | p.2 ≠ p.1} := by ext; simp [D]
  have hg : Measurable (fun p : M × (Fin n → ℝ) => (p.1, decode p.2)) :=
    measurable_fst.prodMk (hd.comp measurable_snd)
  change (∑ p : M × M, if p.2 ≠ p.1 then (μ.map _).real {p} else 0) = _
  rw [← Finset.sum_filter, sum_measureReal_singleton, hD, measureReal_def,
    Measure.map_apply hg MeasurableSet.of_discrete]
  rfl

omit [Nonempty M] in
private theorem finiteDecodedInformation_le (μ : Measure (M × (Fin n → ℝ))) [IsProbabilityMeasure μ]
    (decode : (Fin n → ℝ) → M) (hd : Measurable decode) :
    letI : IsProbabilityMeasure (μ.map (fun p => (p.1, decode p.2))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk (hd.comp measurable_snd)).aemeasurable).mpr inferInstance
    mutualInfo (finiteMeasureDist (μ.map (fun p => (p.1, decode p.2)))) ≤ blockInformationBits μ := by
  have hν : IsProbabilityMeasure (μ.map (fun p : M × (Fin n → ℝ) => (p.1, decode p.2))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk (hd.comp measurable_snd)).aemeasurable).mpr inferInstance
  let g := Prod.map (id : M → M) decode
  have hg : Measurable g := measurable_id.prodMap hd
  let ν := μ.map g
  let P := finiteMeasureDist ν
  have hP : toMeasure P = ν := toMeasure_finiteMeasureDist ν
  have hf : ν.fst = μ.fst := by
    simp only [ν, Measure.fst, Measure.map_map measurable_fst hg]
    rfl
  have hs : ν.snd = μ.snd.map decode := by
    simp only [ν, Measure.snd, Measure.map_map measurable_snd hg,
      Measure.map_map hd measurable_snd]
    rfl
  have hdpi := klDiv_map_le μ (μ.fst.prod μ.snd) hg
  change klDiv ν ((μ.fst.prod μ.snd).map g) ≤ blockMutualInformation μ at hdpi
  rw [← Measure.map_prod_map _ _ measurable_id hd, Measure.map_id, ← hf, ← hs,
    ← hP, ← finiteLaw_fst_toMeasure, ← finiteLaw_snd_toMeasure, ← finiteProdLaw_toMeasure] at hdpi
  have hreal := ENNReal.toReal_mono (blockMutualInformation_ne_top μ) hdpi
  rw [← klDivergence_eq_toReal_klDiv P _ (absCont_prod_marginals P),
    ← mutualInfo_eq_klDivergence] at hreal
  change mutualInfo P ≤ (blockMutualInformation μ).toReal / Real.log 2
  rw [le_div_iff₀ (Real.log_pos (by norm_num)), mul_comm]
  exact hreal

/-- Fano's conditional entropy inequality for an arbitrary measurable decoder
of the real-vector observation, with the actual message-observation law. -/
theorem blockEquivocation_le_fano (μ : Measure (M × (Fin n → ℝ))) [IsProbabilityMeasure μ]
    (decode : (Fin n → ℝ) → M) (hd : Measurable decode) :
    blockEquivocation μ ≤ 1 + blockError μ decode * log2 (Fintype.card M : ℝ) := by
  let g (p : M × (Fin n → ℝ)) := (p.1, decode p.2)
  have hg : Measurable g := measurable_fst.prodMk (hd.comp measurable_snd)
  let ν := μ.map g
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  let P := finiteMeasureDist ν
  have hP : toMeasure P = ν := toMeasure_finiteMeasureDist ν
  have hf : ν.fst = μ.fst := by
    simp only [ν, Measure.fst, Measure.map_map measurable_fst hg]
    rfl
  have hp : P.fst = finiteMeasureDist μ.fst := by
    apply (toMeasure_eq_iff _ _).mp
    rw [finiteLaw_fst_toMeasure, hP, hf, toMeasure_finiteMeasureDist]
  have hD : mutualInfo P ≤ blockInformationBits μ := finiteDecodedInformation_le μ decode hd
  have hE : estErrorProb P id = blockError μ decode := decodedError_eq μ decode hd
  have hF := fano_inequality_card P id
  have hBin := Known.binaryEntropy_le_one (estErrorProb_nonneg P id) (estErrorProb_le_one P id)
  rw [← hE]
  unfold blockEquivocation condEntropy at *
  rw [← hp]
  unfold mutualInfo at hD
  linarith

/-- The finite-block rate-versus-information inequality from the manuscript,
with a uniform finite message and the actual continuous Bob output. -/
theorem blockInformationBits_ge_fano_of_uniform (μ : Measure (M × (Fin n → ℝ)))
    [IsProbabilityMeasure μ] (hu : μ.fst = toMeasure (ProbDist.uniform (α := M)))
    (decode : (Fin n → ℝ) → M) (hd : Measurable decode) :
    (1 - blockError μ decode) * log2 (Fintype.card M : ℝ) - 1 ≤ blockInformationBits μ := by
  have hu' : finiteMeasureDist μ.fst = ProbDist.uniform := by
    apply (toMeasure_eq_iff _ _).mp
    rwa [toMeasure_finiteMeasureDist]
  have h := blockEquivocation_le_fano μ decode hd
  rw [blockEquivocation, hu', Known.shannonEntropy_uniform] at h
  linarith

/-- An actual Gaussian message-observation law has decoding error at most one. -/
theorem blockError_le_one (μ : Measure (M × (Fin n → ℝ))) [IsProbabilityMeasure μ]
    (decode : (Fin n → ℝ) → M) : blockError μ decode ≤ 1 := by
  apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
  simpa using (measure_mono (μ := μ) (Set.subset_univ {p | decode p.2 ≠ p.1}))

/-- Equivocation decomposes as the message-information gap plus Bob's
conditional message entropy for the same message law. -/
theorem blockEquivocation_eq_informationGap (bob eve : Measure (M × (Fin n → ℝ)))
    [IsProbabilityMeasure bob] [IsProbabilityMeasure eve] (hm : bob.fst = eve.fst) :
    blockEquivocation eve =
      blockInformationBits bob - blockInformationBits eve + blockEquivocation bob := by
  simp only [blockEquivocation, hm]
  ring

/-- Convert the bound in nats per use to the same bound in bits per use. -/
theorem normalized_blockInformationBits_gap_le (bob eve : Measure (M × (Fin n → ℝ)))
    (C : ℝ) (hgap : ((blockMutualInformation bob).toReal - (blockMutualInformation eve).toReal) / n ≤
      C * Real.log 2) : (blockInformationBits bob - blockInformationBits eve) / n ≤ C := by
  have he : (blockInformationBits bob - blockInformationBits eve) / n =
      (((blockMutualInformation bob).toReal - (blockMutualInformation eve).toReal) / n) / Real.log 2 := by
    unfold blockInformationBits
    ring
  rw [he, div_le_iff₀ (Real.log_pos (by norm_num))]
  exact hgap

/-- Fano-to-equivocation step for the actual two output laws. The rate bound
is a hypothesis so the result applies in every channel parameter regime. -/
theorem normalized_blockEquivocation_le (bob eve : Measure (M × (Fin n → ℝ)))
    [IsProbabilityMeasure bob] [IsProbabilityMeasure eve] (hm : bob.fst = eve.fst)
    (decode : (Fin n → ℝ) → M) (hd : Measurable decode) (C : ℝ)
    (hgap : ((blockMutualInformation bob).toReal - (blockMutualInformation eve).toReal) / n ≤
      C * Real.log 2) :
    blockEquivocation eve / n ≤
      C + 1 / (n : ℝ) + blockError bob decode * (log2 (Fintype.card M : ℝ) / n) := by
  rw [blockEquivocation_eq_informationGap bob eve hm, add_div]
  have h1 := normalized_blockInformationBits_gap_le bob eve C hgap
  have h2 := div_le_div_of_nonneg_right (blockEquivocation_le_fano bob decode hd)
    (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  rw [add_div, mul_div_assoc] at h2
  linarith

/-- The weak-secrecy finite-block converse keeps only a lower bound on the
message cardinality and uses the actual Eve leakage. -/
theorem rate_le_blockLeakage_add_fano (bob eve : Measure (M × (Fin n → ℝ)))
    [IsProbabilityMeasure bob] (hu : bob.fst = toMeasure (ProbDist.uniform (α := M)))
    (decode : (Fin n → ℝ) → M) (hd : Measurable decode) (R C : ℝ)
    (hR : R ≤ log2 (Fintype.card M : ℝ) / n)
    (hgap : ((blockMutualInformation bob).toReal - (blockMutualInformation eve).toReal) / n ≤
      C * Real.log 2) :
    (1 - blockError bob decode) * R - 1 / (n : ℝ) ≤ blockInformationBits eve / n + C := by
  have h1 := normalized_blockInformationBits_gap_le bob eve C hgap
  rw [sub_div] at h1
  have h2 := div_le_div_of_nonneg_right (blockInformationBits_ge_fano_of_uniform bob hu decode hd)
    (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  rw [sub_div, mul_div_assoc] at h2
  have h3 := mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr (blockError_le_one bob decode))
  linarith

end
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
