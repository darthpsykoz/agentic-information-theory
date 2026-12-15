import InfoTheory.PaperProofs.MimoIcConstantDofSupport.OperationalCode
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.Quantization
import InfoTheory.Known.Entropy

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Set Filter InfoTheory InfoTheory.Bridge
open scoped BigOperators ENNReal Classical

/-- Actual conditional law of all noisy receive coordinates given the
message tuple and the channel. -/
def mimoConditionalOutput {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (w : ∀ i, Fin (code.messages i)) :
    Measure (MimoRealOutputIndex K N n → ℝ) :=
  volume.withDensity (fun y => ENNReal.ofReal (coherentGaussianDensity (coherentMean code w H) y))

instance mimoConditionalOutput_probability {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (w : ∀ i, Fin (code.messages i)) :
    IsProbabilityMeasure (mimoConditionalOutput code H w) := by
  constructor
  rw [mimoConditionalOutput, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (coherentGaussianDensity_integrable _) (ae_of_all _ (coherentGaussianDensity_nonneg _)),
    coherentGaussianDensity_integral]
  norm_num

theorem mimoConditionalOutput_apply {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (w : ∀ i, Fin (code.messages i))
    (A : Set (MimoRealOutputIndex K N n → ℝ)) (hA : MeasurableSet A) :
    (mimoConditionalOutput code H w).real A =
      ∫ y in A, coherentGaussianDensity (coherentMean code w H) y := by
  rw [measureReal_def, mimoConditionalOutput, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal (coherentGaussianDensity_integrable _).integrableOn
      (ae_of_all _ (coherentGaussianDensity_nonneg _)),
    ENNReal.toReal_ofReal (integral_nonneg (coherentGaussianDensity_nonneg _))]

/-- Joint law of user j's message and its actual noisy complex receive block,
with the entire tuple of independent messages uniform. -/
def mimoMessageObservation {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) :
    Measure (Fin (code.messages j) × (Fin n → Fin N → ℂ)) :=
  Measure.sum (fun w : ∀ i, Fin (code.messages i) =>
    (Fintype.card (∀ i, Fin (code.messages i)) : ℝ≥0∞)⁻¹ •
      (Measure.dirac (w j)).prod ((mimoConditionalOutput code H w).map (complexReceiveBlock j)))

private theorem receive_measurable {K N n : ℕ} (j : Fin K) :
    Measurable (complexReceiveBlock (N := N) (n := n) j) := by
  unfold complexReceiveBlock
  fun_prop

instance mimoMessageObservation_probability {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) :
    IsProbabilityMeasure (mimoMessageObservation code H j) := by
  classical
  let W := ∀ i, Fin (code.messages i)
  letI : Nonempty W := ⟨fun i => ⟨0,code.messages_pos i⟩⟩
  have hpos : (Fintype.card W : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  haveI (w : W) : IsProbabilityMeasure ((mimoConditionalOutput code H w).map (complexReceiveBlock j)) :=
    (Measure.isProbabilityMeasure_map_iff (receive_measurable j).aemeasurable).mpr inferInstance
  constructor
  unfold mimoMessageObservation
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel hpos (ENNReal.natCast_ne_top _)

private noncomputable def measureFiniteLaw {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) [IsProbabilityMeasure μ] : ProbDist A where
  pmf a := (μ {a}).toReal
  nonneg _ := ENNReal.toReal_nonneg
  sum_one := by
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), sum_measure_singleton]
    simp

private theorem toMeasure_measureFiniteLaw {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) [IsProbabilityMeasure μ] :
    toMeasure (measureFiniteLaw μ) = μ := by
  apply Measure.ext_of_singleton
  intro a
  rw [toMeasure_singleton]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

private noncomputable def pushFiniteLaw {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → A) (hf : Measurable f) : ProbDist A :=
  letI : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  measureFiniteLaw (μ.map f)

private theorem toMeasure_pushFiniteLaw {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → A) (hf : Measurable f) : toMeasure (pushFiniteLaw μ f hf) = μ.map f := by
  simp only [pushFiniteLaw, toMeasure_measureFiniteLaw]

private theorem pushFiniteLaw_map {Ω A B : Type*} [MeasurableSpace Ω] [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → A) (hf : Measurable f)
    (g : A → B) : (pushFiniteLaw μ f hf).map g =
      pushFiniteLaw μ (g ∘ f) ((measurable_of_countable g).comp hf) := by
  apply (toMeasure_eq_iff _ _).mp
  rw [toMeasure_map, toMeasure_pushFiniteLaw, toMeasure_pushFiniteLaw,
    Measure.map_map (measurable_of_countable g) hf]

private theorem pushFiniteLaw_integral {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → A) (hf : Measurable f) (cost : A → ℝ) :
    ∑ a, (pushFiniteLaw μ f hf).pmf a * cost a = ∫ ω, cost (f ω) ∂μ := by
  haveI : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  rw [← integral_map hf.aemeasurable (measurable_of_countable cost).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  rfl

private theorem finiteLaw_ext {A : Type*} [Fintype A] {P Q : ProbDist A}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P
  cases Q
  congr
  funext a
  exact h a

private theorem probDist_map_fst {A B : Type*} [Fintype A] [Fintype B] (P : ProbDist (A × B)) :
    P.map Prod.fst = P.fst := by
  classical
  apply finiteLaw_ext
  intro a
  change (∑ x, if x.1 = a then P.pmf x else 0) = ∑ b, P.pmf (a, b)
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

private theorem probDist_map_snd {A B : Type*} [Fintype A] [Fintype B] (P : ProbDist (A × B)) :
    P.map Prod.snd = P.snd := by
  classical
  apply finiteLaw_ext
  intro b
  change (∑ x, if x.2 = b then P.pmf x else 0) = ∑ a, P.pmf (a, b)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single b]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

private theorem toMeasure_probDist_prod {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    (P : ProbDist A) (Q : ProbDist B) : toMeasure (P.prod Q) = (toMeasure P).prod (toMeasure Q) := by
  apply Measure.ext_of_singleton
  rintro ⟨a, b⟩
  rw [toMeasure_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    toMeasure_singleton, toMeasure_singleton]
  exact ENNReal.ofReal_mul (P.nonneg a)

private theorem jointMutualInformation_finiteMap_le {X Y A B : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (f : X → A) (g : Y → B) (hf : Measurable f) (hg : Measurable g) :
    let P := pushFiniteLaw μ (Prod.map f g) (hf.prodMap hg)
    ENNReal.ofReal (Real.log 2 * mutualInfo P) ≤ jointMutualInformation μ := by
  intro P
  have hP : toMeasure P = μ.map (Prod.map f g) := toMeasure_pushFiniteLaw _ _ _
  have hq : toMeasure P.fst = (μ.map Prod.fst).map f := by
    rw [← probDist_map_fst, toMeasure_map, hP,
      Measure.map_map measurable_fst (hf.prodMap hg), Measure.map_map hf measurable_fst]
    rfl
  have hr : toMeasure P.snd = (μ.map Prod.snd).map g := by
    rw [← probDist_map_snd, toMeasure_map, hP,
      Measure.map_map measurable_snd (hf.prodMap hg), Measure.map_map hg measurable_snd]
    rfl
  have hD := InformationTheory.klDiv_map_le μ ((μ.map Prod.fst).prod (μ.map Prod.snd)) (hf.prodMap hg)
  haveI : IsProbabilityMeasure (μ.map Prod.snd) := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  rw [← hP, ← Measure.map_prod_map _ _ hf hg, ← hq, ← hr, ← toMeasure_probDist_prod] at hD
  have hKL := klDivergence_eq_toReal_klDiv P (P.fst.prod P.snd) (absCont_prod_marginals P)
  rw [← mutualInfo_eq_klDivergence] at hKL
  refine le_trans ?_ hD
  rw [hKL]
  exact ENNReal.ofReal_toReal_le


/-- Finite Fano bound in nats, including a one-message alphabet. -/
theorem finite_uniform_fano_nats {M : ℕ} (hM : 0 < M)
    (P : ProbDist (Fin M × Fin M)) (hfst : ∀ x, P.fst.pmf x = 1 / (M : ℝ)) :
    (1 - estErrorProb P id) * Real.log M ≤
      Real.log 2 + Real.log 2 * mutualInfo P := by
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  have hf := fano_inequality_card P id
  have hb := InfoTheory.Known.binaryEntropy_le_one (estErrorProb_nonneg P id) (estErrorProb_le_one P id)
  have heq : P.fst = ProbDist.uniform := by
    cases hp : P.fst with
    | mk pmf nonneg sum_one =>
      have hh : pmf = (ProbDist.uniform : ProbDist (Fin M)).pmf := by
        funext x
        simpa [hp,ProbDist.uniform] using hfst x
      cases hh
      rfl
  have he : shannonEntropy P.fst = log2 M := by
    rw [heq, InfoTheory.Known.shannonEntropy_uniform]
    simp
  have hi : log2 M = condEntropy P + mutualInfo P := by
    unfold condEntropy mutualInfo at *
    linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Fintype.card_fin] at hf
  have hc : (1 - estErrorProb P id) * log2 M ≤ 1 + mutualInfo P := by nlinarith
  unfold log2 at hc
  have hh := mul_le_mul_of_nonneg_left hc hlog.le
  field_simp at hh
  nlinarith

/-- Finite joint distribution of a message and the receiver's decoded value. -/
def decodedFiniteLaw {Y : Type*} [MeasurableSpace Y] {M : ℕ}
    (μ : Measure (Fin M × Y)) [IsProbabilityMeasure μ]
    (dec : Y → Fin M) (hdec : Measurable dec) : ProbDist (Fin M × Fin M) :=
  pushFiniteLaw μ (Prod.map id dec) (measurable_id.prodMap hdec)

/-- Decoded finite-law error is the error event under the original joint law. -/
theorem decodedFiniteLaw_error {Y : Type*} [MeasurableSpace Y] {M : ℕ}
    (μ : Measure (Fin M × Y)) [IsProbabilityMeasure μ]
    (dec : Y → Fin M) (hdec : Measurable dec) :
    estErrorProb (decodedFiniteLaw μ dec hdec) id =
      μ.real {z | dec z.2 ≠ z.1} := by
  classical
  let f : (Fin M × Y) → Fin M × Fin M := Prod.map id dec
  let cost : Fin M × Fin M → ℝ := fun z => if z.2 ≠ z.1 then 1 else 0
  let E : Set (Fin M × Y) := {z | dec z.2 ≠ z.1}
  have hf : Measurable f := measurable_id.prodMap hdec
  have hE : MeasurableSet E := (measurableSet_eq_fun (hdec.comp measurable_snd) measurable_fst).compl
  have he := pushFiniteLaw_integral μ f hf cost
  calc
    _ = ∑ z, (decodedFiniteLaw μ dec hdec).pmf z * cost z := by
      unfold estErrorProb cost
      apply Finset.sum_congr rfl
      intro z _
      simp only [id_eq]
      split_ifs <;> simp
    _ = ∫ z, cost (f z) ∂μ := he
    _ = ∫ z, E.indicator (fun _ => (1 : ℝ)) z ∂μ := by
      congr 1
      funext z
      by_cases hz : dec z.2 ≠ z.1 <;> simp [cost,f,E,hz]
    _ = μ.real E := by simpa using (integral_indicator_const (μ := μ) (1 : ℝ) hE)

/-- Fano plus data processing for the actual message/observation joint law;
the uniformity and decoded-error statements are explicit hypotheses. -/
theorem decoded_fano_joint {Y : Type*} [MeasurableSpace Y] {M : ℕ}
    (hM : 0 < M) (μ : Measure (Fin M × Y)) [IsProbabilityMeasure μ]
    (dec : Y → Fin M) (hdec : Measurable dec)
    (huniform : ∀ x, (decodedFiniteLaw μ dec hdec).fst.pmf x = 1 / (M : ℝ)) :
    ENNReal.ofReal ((1 - estErrorProb (decodedFiniteLaw μ dec hdec) id) * Real.log M - Real.log 2) ≤
      jointMutualInformation μ := by
  have hf := finite_uniform_fano_nats hM (decodedFiniteLaw μ dec hdec) huniform
  have hd := jointMutualInformation_finiteMap_le μ id dec measurable_id hdec
  calc
    _ ≤ ENNReal.ofReal (Real.log 2 * mutualInfo (decodedFiniteLaw μ dec hdec)) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ _ := hd

/-- Receiver j's decoding error is bounded by the operational block error. -/
theorem mimo_decoded_error_le {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) :
    estErrorProb (decodedFiniteLaw (mimoMessageObservation code H j)
      (code.decode j) (code.measurable_decode j)) id ≤ code.averageError H := by
  classical
  let W := ∀ i, Fin (code.messages i)
  letI : Nonempty W := ⟨fun i => ⟨0,code.messages_pos i⟩⟩
  have hw0 : (Fintype.card W : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  haveI (w : W) : IsProbabilityMeasure ((mimoConditionalOutput code H w).map (complexReceiveBlock j)) :=
    (Measure.isProbabilityMeasure_map_iff (receive_measurable j).aemeasurable).mpr inferInstance
  let E : Set (Fin (code.messages j) × (Fin n → Fin N → ℂ)) := {z | code.decode j z.2 ≠ z.1}
  let B (w : W) : Set (MimoRealOutputIndex K N n → ℝ) :=
    {y | code.decode j (complexReceiveBlock j y) ≠ w j}
  have hE : MeasurableSet E := (measurableSet_eq_fun ((code.measurable_decode j).comp measurable_snd) measurable_fst).compl
  have hB (w : W) : MeasurableSet (B w) := ((code.measurable_decode j).comp (receive_measurable j))
    (measurableSet_singleton (w j)).compl
  have hsub (w : W) : B w ⊆ mimoErrorRegion code w := fun y hy => ⟨j,hy⟩
  have hbound (w : W) : (mimoConditionalOutput code H w).real (B w) ≤
      ∫ y in mimoErrorRegion code w, coherentGaussianDensity (coherentMean code w H) y := by
    rw [← mimoConditionalOutput_apply code H w _ (mimoErrorRegion_measurable code w)]
    exact measureReal_mono (hsub w) (measure_ne_top _ _)
  have hp (w : W) : ((Measure.dirac (w j)).prod ((mimoConditionalOutput code H w).map (complexReceiveBlock j))) E =
      mimoConditionalOutput code H w (B w) := by
    rw [Measure.dirac_prod, Measure.map_apply (by fun_prop) hE,
      Measure.map_apply (receive_measurable j) (measurable_prodMk_left hE)]
    rfl
  have hmass : (mimoMessageObservation code H j).real E =
      (∑ w : W, (mimoConditionalOutput code H w).real (B w)) / (Fintype.card W : ℝ) := by
    simp only [measureReal_def]
    unfold mimoMessageObservation
    rw [Measure.sum_apply _ hE, tsum_fintype, ENNReal.toReal_sum]
    · simp_rw [smul_apply, smul_eq_mul, hp, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      simp [W, Finset.mul_sum,div_eq_mul_inv,mul_comm, Fintype.card_pi]
    · intro w _
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hw0) (measure_ne_top _ _)
  rw [decodedFiniteLaw_error]
  change (mimoMessageObservation code H j).real E ≤ _
  rw [hmass]
  unfold ConstantMimoCode.averageError
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum (fun w _ => hbound w)

/-- Operational Fano reduction for the true Gaussian receive law. The two
explicit finite-law identities are the remaining measure-arithmetic bridge. -/
theorem mimo_fano_of_decoded_conditions {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K)
    (huniform : ∀ x, (decodedFiniteLaw (mimoMessageObservation code H j)
      (code.decode j) (code.measurable_decode j)).fst.pmf x = 1 / (code.messages j : ℝ))
    (herr : estErrorProb (decodedFiniteLaw (mimoMessageObservation code H j)
      (code.decode j) (code.measurable_decode j)) id ≤ code.averageError H) :
    ENNReal.ofReal ((1 - code.averageError H) * Real.log (code.messages j) - Real.log 2) ≤
      jointMutualInformation (mimoMessageObservation code H j) := by
  have hlog : 0 ≤ Real.log (code.messages j : ℝ) := Real.log_nonneg (by exact_mod_cast code.messages_pos j)
  apply (ENNReal.ofReal_le_ofReal ?_).trans
    (decoded_fano_joint (code.messages_pos j) (mimoMessageObservation code H j)
      (code.decode j) (code.measurable_decode j) huniform)
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right (sub_le_sub_left herr 1) hlog) _

/-- Operational Fano bound, conditional only on the uniform message marginal. -/
theorem mimo_fano_of_uniform_marginal {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K)
    (huniform : ∀ x, (decodedFiniteLaw (mimoMessageObservation code H j)
      (code.decode j) (code.measurable_decode j)).fst.pmf x = 1 / (code.messages j : ℝ)) :
    ENNReal.ofReal ((1 - code.averageError H) * Real.log (code.messages j) - Real.log 2) ≤
      jointMutualInformation (mimoMessageObservation code H j) :=
  mimo_fano_of_decoded_conditions code H j huniform (mimo_decoded_error_le code H j)

private theorem mimo_uniform_marginal {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K) :
    ∀ x, (decodedFiniteLaw (mimoMessageObservation code H j)
      (code.decode j) (code.measurable_decode j)).fst.pmf x = 1 / (code.messages j : ℝ) := by
  classical
  intro x
  rw [← probDist_map_fst, decodedFiniteLaw, pushFiniteLaw_map]
  change ((mimoMessageObservation code H j).map (Prod.fst ∘ Prod.map id (code.decode j)) {x}).toReal = _
  have heq : (Prod.fst ∘ Prod.map id (code.decode j) : (Fin (code.messages j) × (Fin n → Fin N → ℂ)) → Fin (code.messages j)) = Prod.fst := rfl
  rw [heq, Measure.map_apply measurable_fst (measurableSet_singleton x)]
  unfold mimoMessageObservation
  rw [Measure.sum_apply _ (measurable_fst (measurableSet_singleton x)), tsum_fintype]
  have hp (w : ∀ i, Fin (code.messages i)) :
      ((Measure.dirac (w j)).prod ((mimoConditionalOutput code H w).map (complexReceiveBlock j)))
        (Prod.fst ⁻¹' {x}) = if w j = x then 1 else 0 := by
    haveI : IsProbabilityMeasure ((mimoConditionalOutput code H w).map (complexReceiveBlock j)) :=
      (Measure.isProbabilityMeasure_map_iff (receive_measurable j).aemeasurable).mpr inferInstance
    rw [show Prod.fst ⁻¹' {x} = {x} ×ˢ Set.univ by ext z; simp]
    simp [Measure.prod_prod, Pi.single_apply, eq_comm]
  simp_rw [smul_apply, smul_eq_mul, hp, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun w : ∀ i, Fin (code.messages i) => w j = x)).card =
      ∏ i ∈ Finset.univ.erase j, code.messages i := by
    simpa using (Fintype.card_filter_piFinset_eq_of_mem
      (fun i : Fin K => (Finset.univ : Finset (Fin (code.messages i)))) j (Finset.mem_univ x))
  rw [hcard]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  have hc : Fintype.card (∀ i, Fin (code.messages i)) =
      code.messages j * ∏ i ∈ Finset.univ.erase j, code.messages i := by
    rw [Fintype.card_pi]
    simpa using (Finset.mul_prod_erase Finset.univ (fun i : Fin K => code.messages i)
      (Finset.mem_univ j)).symm
  rw [hc, Nat.cast_mul]
  have hn : (code.messages j : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (code.messages_pos j))
  have hp : (↑(∏ i ∈ Finset.univ.erase j, code.messages i) : ℝ) ≠ 0 := by
    exact_mod_cast Finset.prod_ne_zero_iff.mpr (by simp [Nat.ne_of_gt (code.messages_pos _)])
  field_simp


/-- Operational Fano bound for every receiver, including a one-message code. -/
theorem mimo_fano {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K) :
    ENNReal.ofReal ((1 - code.averageError H) * Real.log (code.messages j) - Real.log 2) ≤
      jointMutualInformation (mimoMessageObservation code H j) :=
  mimo_fano_of_uniform_marginal code H j (mimo_uniform_marginal code H j)

open Lean in
run_cmd do
  for decl in #[``mimoConditionalOutput_probability, ``mimoConditionalOutput_apply,
      ``mimoMessageObservation_probability, ``finite_uniform_fano_nats, ``decodedFiniteLaw_error, ``mimo_decoded_error_le, ``decoded_fano_joint, ``mimo_fano_of_decoded_conditions, ``mimo_fano_of_uniform_marginal, ``mimo_fano] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
