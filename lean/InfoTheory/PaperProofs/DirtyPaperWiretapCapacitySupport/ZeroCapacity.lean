import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.OperationalConverse

/-! The zero-capacity branch with an explicit peak-power-achieving one-message code. -/

open MeasureTheory ProbabilityTheory InfoTheory InfoTheory.Bridge
open scoped Topology ENNReal
open Filter
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

namespace GaussianWiretapBlockCode

private abbrev Observation (n : ℕ) := Fin n → ℝ

/-- The one-message code transmits zero using no randomization, samples the
independent Gaussian state and receiver noises, and always decodes its only
message. It obeys the average and almost-sure peak power constraints. -/
def zeroRateCode (n : ℕ) {P : ℝ} (Q A B : ℝ) (hP : 0 ≤ P) :
    GaussianWiretapBlockCode n P Q A B := by
  let μS := heatNoise n Q
  let μY := heatNoise n A
  let μZ := heatNoise n B
  let μ := μS.prod (μY.prod μZ)
  let sampleLaw : ProbabilityMeasure (Observation n × Observation n × Observation n) :=
    ⟨μ, inferInstanceAs (IsProbabilityMeasure ((heatNoise n Q).prod ((heatNoise n A).prod (heatNoise n B))))⟩
  refine
    { extraMessages := 0
      Sample := Observation n × Observation n × Observation n
      law := sampleLaw
      Seed := Unit
      msg := fun _ => 0
      state := Prod.fst
      seed := fun _ => ()
      noiseY := fun x => x.2.1
      noiseZ := fun x => x.2.2
      msg_measurable := measurable_const
      state_measurable := measurable_fst
      seed_measurable := measurable_const
      noiseY_measurable := measurable_fst.comp measurable_snd
      noiseZ_measurable := measurable_snd.comp measurable_snd
      msg_uniform := ?_
      state_gaussian := ?_
      noiseY_gaussian := ?_
      noiseZ_gaussian := ?_
      msg_indep_state := indepFun_const_left _ _
      seed_indep := indepFun_const_left _ _
      receiver_indep := ?_
      noise_indep := ?_
      encode := fun _ => 0
      encode_measurable := measurable_const
      square_integrable := by simp
      average_power := by simpa using hP
      decode := fun _ => 0
      decode_measurable := measurable_const }
  · change μ.map (fun _ => (0 : Fin 1)) = toMeasure ProbDist.uniform
    rw [Measure.map_const, measure_univ, one_smul]
    apply Measure.ext_of_singleton
    intro a
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    rw [toMeasure_singleton]
    simp [ProbDist.uniform]
  · change μ.map Prod.fst = μS
    rw [show μ = μS.prod (μY.prod μZ) from rfl, Measure.map_fst_prod, measure_univ, one_smul]
  · change μ.map (Prod.fst ∘ Prod.snd) = μY
    rw [← Measure.map_map measurable_fst measurable_snd, show μ = μS.prod (μY.prod μZ) from rfl, Measure.map_snd_prod, measure_univ,
      one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  · change μ.map (Prod.snd ∘ Prod.snd) = μZ
    rw [← Measure.map_map measurable_snd measurable_snd, show μ = μS.prod (μY.prod μZ) from rfl, Measure.map_snd_prod, measure_univ,
      one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  · exact indepFun_prod (μ := μS) (ν := μY.prod μZ)
      (show Measurable (fun s : Observation n => ((0 : Fin 1), s, ())) from by fun_prop)
      (show Measurable (fun p : Observation n × Observation n => (p.1, p.2)) from by fun_prop)
  · have hmap : μ.map Prod.snd = μY.prod μZ := by
      rw [show μ = μS.prod (μY.prod μZ) from rfl, Measure.map_snd_prod, measure_univ, one_smul]
    apply (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp measurable_snd).aemeasurable (measurable_snd.comp measurable_snd).aemeasurable).2
    change μ.map (fun p => (p.2.1, p.2.2)) =
      (μ.map (Prod.fst ∘ Prod.snd)).prod (μ.map (Prod.snd ∘ Prod.snd))
    rw [show (fun p : Observation n × Observation n × Observation n => (p.2.1, p.2.2)) = Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd, ← Measure.map_map measurable_snd measurable_snd,
      hmap, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul]

/-- The explicit one-message code has no error, no leakage, and zero peak power. -/
theorem zeroRateCode_exact (n : ℕ) {P : ℝ} (Q A B : ℝ) (hP : 0 ≤ P) :
    let c := zeroRateCode n Q A B hP
    c.extraMessages = 0 ∧ c.error = 0 ∧ (blockMutualInformation c.eveLaw).toReal = 0 ∧
      (∀ ω, (∑ i, c.signal ω i ^ 2) ≤ (n : ℝ) * P) := by
  intro c
  have hcount : c.extraMessages = 0 := rfl
  have herror : c.error = 0 := by
    unfold error blockError
    have hempty : {p : Fin (c.extraMessages + 1) × Observation n | c.decode p.2 ≠ p.1} = ∅ := by
      ext p
      have : Subsingleton (Fin (c.extraMessages + 1)) := hcount ▸ inferInstanceAs (Subsingleton (Fin 1))
      simp [Subsingleton.elim (c.decode p.2) p.1]
    simp [hempty]
  have hE : blockMutualInformation c.eveLaw = 0 := by
    have hsingle : Subsingleton (Fin (c.extraMessages + 1)) := hcount ▸ inferInstanceAs (Subsingleton (Fin 1))
    have hmeas : Measurable (fun (p : Fin (c.extraMessages + 1) × Observation n) => p.2) := measurable_snd
    have h0 : ∃ a : Fin (c.extraMessages + 1), ∀ (p : Fin (c.extraMessages + 1) × Observation n), p.1 = a :=
      ⟨0, fun p => Subsingleton.elim _ _⟩
    obtain ⟨a, ha⟩ := h0
    have hfst : c.eveLaw.fst = Measure.dirac a := by
      change c.eveLaw.map Prod.fst = _
      rw [show (Prod.fst : Fin (c.extraMessages + 1) × Observation n → _) = fun _ => a from funext ha,
        Measure.map_const, measure_univ, one_smul]
    have hprod : c.eveLaw = c.eveLaw.fst.prod c.eveLaw.snd := by
      have h := (indepFun_iff_map_prod_eq_prod_map_map (μ := c.eveLaw)
        (show Measurable (fun (_ : Fin (c.extraMessages + 1) × Observation n) => a) from measurable_const).aemeasurable
        hmeas.aemeasurable).mp (indepFun_const_left _ _)
      change c.eveLaw.map (fun p => (a, p.2)) =
        (c.eveLaw.map (fun _ => a)).prod c.eveLaw.snd at h
      rw [Measure.map_const, measure_univ, one_smul] at h
      have he : (fun p : Fin (c.extraMessages + 1) × Observation n => (a, p.2)) = id := by
        funext p
        exact Prod.ext (ha p).symm rfl
      rwa [he, Measure.map_id, ← hfst] at h
    unfold blockMutualInformation
    conv_lhs => congr; rfl; rw [← hprod]
    exact InformationTheory.klDiv_self c.eveLaw
  refine ⟨hcount, herror, by simp [hE], fun ω => ?_⟩
  change (∑ _ : Fin n, (0 : ℝ) ^ 2) ≤ _
  simp only [zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
  exact mul_nonneg (Nat.cast_nonneg n) hP

end GaussianWiretapBlockCode

/-- The achievability condition for weak secrecy from the manuscript. The
message size may grow faster than the target rate. -/
def WeaklySecretlyAchievable (P Q A B R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ c : ∀ n, GaussianWiretapBlockCode n P Q A B,
    (∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) * R) ≤ (((c n).extraMessages + 1 : ℕ) : ℝ)) ∧
    Tendsto (fun n => (c n).error) atTop (𝓝 0) ∧ Tendsto (fun n => (c n).leakage) atTop (𝓝 0)

/-- Strong secrecy adds vanishing unnormalized leakage to the weak condition
for the same code sequence. -/
def StronglySecretlyAchievable (P Q A B R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ c : ∀ n, GaussianWiretapBlockCode n P Q A B,
    (∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) * R) ≤ (((c n).extraMessages + 1 : ℕ) : ℝ)) ∧
    Tendsto (fun n => (c n).error) atTop (𝓝 0) ∧ Tendsto (fun n => (c n).leakage) atTop (𝓝 0) ∧
    Tendsto (fun n => (blockMutualInformation (c n).eveLaw).toReal) atTop (𝓝 0)

/-- Both operational secrecy capacities, in bits per use, are zero in the
zero-power regime or when Eve’s noise variance is at most Bob’s. Rate zero
has a strongly secret code sequence satisfying the peak power constraint. -/
theorem zero_secrecy_capacities {P Q A B : ℝ} (hP : 0 ≤ P) (_hQ : 0 ≤ Q)
    (_hA : 0 ≤ A) (hB : 0 ≤ B) (hzero : B ≤ A ∨ P = 0) :
    (⨆ R : {R : ℝ // WeaklySecretlyAchievable P Q A B R}, ENNReal.ofReal R.val) = 0 ∧
    (⨆ R : {R : ℝ // StronglySecretlyAchievable P Q A B R}, ENNReal.ofReal R.val) = 0 ∧
    ∃ c : ∀ n, GaussianWiretapBlockCode n P Q A B, (∀ n, (c n).extraMessages = 0) ∧
      (∀ n, (c n).error = 0) ∧ (∀ n, (blockMutualInformation (c n).eveLaw).toReal = 0) ∧
      ∀ n ω, (∑ i, (c n).signal ω i ^ 2) ≤ (n : ℝ) * P := by
  have hweak : ∀ R : ℝ, WeaklySecretlyAchievable P Q A B R → R ≤ 0 := by
    rintro R ⟨_, c, hr, he, hl⟩
    exact weakRate_nonpos_of_zeroCapacity c R hB hzero hr he hl
  have hstrong : ∀ R : ℝ, StronglySecretlyAchievable P Q A B R → R ≤ 0 := by
    rintro R ⟨hR, c, hr, he, hl, _⟩
    exact hweak R ⟨hR, c, hr, he, hl⟩
  refine ⟨le_antisymm (iSup_le fun r => ENNReal.ofReal_eq_zero.mpr (hweak r.val r.prop) |>.le) bot_le,
    le_antisymm (iSup_le fun r => ENNReal.ofReal_eq_zero.mpr (hstrong r.val r.prop) |>.le) bot_le,
    fun n => GaussianWiretapBlockCode.zeroRateCode n Q A B hP, ?_, ?_, ?_, ?_⟩
  · exact fun n => (GaussianWiretapBlockCode.zeroRateCode_exact n Q A B hP).1
  · exact fun n => (GaussianWiretapBlockCode.zeroRateCode_exact n Q A B hP).2.1
  · exact fun n => (GaussianWiretapBlockCode.zeroRateCode_exact n Q A B hP).2.2.1
  · exact fun n => (GaussianWiretapBlockCode.zeroRateCode_exact n Q A B hP).2.2.2

end
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
