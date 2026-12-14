import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.FanoConverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Operational limits for measurable randomized codes on the identical-gain Gaussian channel. -/

open MeasureTheory ProbabilityTheory InfoTheory InfoTheory.Bridge
open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private abbrev Vector (n : ℕ) := Fin n → ℝ

/-- A block code with a uniform finite message and an independent private encoder
seed. The grouped independence fields express independence of the primitive
message, state, seed, and receiver noises. The transmitted signal is evaluated
from the measurable encoder and the two observations use the same state gain. -/
structure GaussianWiretapBlockCode (n : ℕ) (P Q A B : ℝ) where
  extraMessages : ℕ
  Sample : Type
  [sampleMeasurable : MeasurableSpace Sample]
  law : ProbabilityMeasure Sample
  Seed : Type
  [seedMeasurable : MeasurableSpace Seed]
  msg : Sample → Fin (extraMessages + 1)
  state : Sample → Vector n
  seed : Sample → Seed
  noiseY : Sample → Vector n
  noiseZ : Sample → Vector n
  msg_measurable : Measurable msg
  state_measurable : Measurable state
  seed_measurable : Measurable seed
  noiseY_measurable : Measurable noiseY
  noiseZ_measurable : Measurable noiseZ
  msg_uniform : (law : Measure Sample).map msg = toMeasure ProbDist.uniform
  state_gaussian : (law : Measure Sample).map state = RdpFisherWassersteinLaw.heatNoise n Q
  noiseY_gaussian : (law : Measure Sample).map noiseY = RdpFisherWassersteinLaw.heatNoise n A
  noiseZ_gaussian : (law : Measure Sample).map noiseZ = RdpFisherWassersteinLaw.heatNoise n B
  msg_indep_state : msg ⟂ᵢ[(law : Measure Sample)] state
  seed_indep : seed ⟂ᵢ[(law : Measure Sample)] (fun ω => (msg ω, state ω))
  receiver_indep : (fun ω => (msg ω, state ω, seed ω)) ⟂ᵢ[(law : Measure Sample)]
      (fun ω => (noiseY ω, noiseZ ω))
  noise_indep : noiseY ⟂ᵢ[(law : Measure Sample)] noiseZ
  encode : Fin (extraMessages + 1) × Vector n × Seed → Vector n
  encode_measurable : Measurable encode
  square_integrable : Integrable (fun ω => ∑ i, encode (msg ω, state ω, seed ω) i ^ 2) (law : Measure Sample)
  average_power : (∫ ω, ∑ i, encode (msg ω, state ω, seed ω) i ^ 2 ∂(law : Measure Sample)) / n ≤ P
  decode : Vector n → Fin (extraMessages + 1)
  decode_measurable : Measurable decode

attribute [instance] GaussianWiretapBlockCode.sampleMeasurable GaussianWiretapBlockCode.seedMeasurable

namespace GaussianWiretapBlockCode

variable {n : ℕ} {P Q A B : ℝ} (c : GaussianWiretapBlockCode n P Q A B)

/-- The actual transmitted signal. -/
def signal (ω : c.Sample) : Vector n := c.encode (c.msg ω, c.state ω, c.seed ω)

private theorem signal_measurable : Measurable c.signal :=
  c.encode_measurable.comp (c.msg_measurable.prodMk (c.state_measurable.prodMk c.seed_measurable))

/-- Bob observes the signal, state, and his receiver noise. -/
def bobLaw : Measure (Fin (c.extraMessages + 1) × Vector n) :=
  c.law.toMeasure.map (fun ω => (c.msg ω, c.signal ω + c.state ω + c.noiseY ω))

/-- Eve observes the signal, state, and her receiver noise. -/
def eveLaw : Measure (Fin (c.extraMessages + 1) × Vector n) :=
  c.law.toMeasure.map (fun ω => (c.msg ω, c.signal ω + c.state ω + c.noiseZ ω))

private theorem bobObservation_measurable : Measurable
    (fun ω => c.signal ω + c.state ω + c.noiseY ω) :=
  (c.signal_measurable.add c.state_measurable).add c.noiseY_measurable

private theorem eveObservation_measurable : Measurable
    (fun ω => c.signal ω + c.state ω + c.noiseZ ω) :=
  (c.signal_measurable.add c.state_measurable).add c.noiseZ_measurable

instance : IsProbabilityMeasure c.bobLaw := (Measure.isProbabilityMeasure_map_iff
  (c.msg_measurable.prodMk c.bobObservation_measurable).aemeasurable).mpr inferInstance

instance : IsProbabilityMeasure c.eveLaw := (Measure.isProbabilityMeasure_map_iff
  (c.msg_measurable.prodMk c.eveObservation_measurable).aemeasurable).mpr inferInstance

private theorem bob_fst : c.bobLaw.fst = c.law.toMeasure.map c.msg :=
  Measure.fst_map_prodMk c.msg_measurable c.bobObservation_measurable

private theorem eve_fst : c.eveLaw.fst = c.law.toMeasure.map c.msg :=
  Measure.fst_map_prodMk c.msg_measurable c.eveObservation_measurable

private theorem signal_plus_state_indep :
    ((fun ω => (c.msg ω, c.signal ω + c.state ω)) ⟂ᵢ[c.law.toMeasure] c.noiseY) ∧
      ((fun ω => (c.msg ω, c.signal ω + c.state ω)) ⟂ᵢ[c.law.toMeasure] c.noiseZ) := by
  have hf : Measurable (fun p : Fin (c.extraMessages + 1) × Vector n × c.Seed =>
      (p.1, c.encode p + p.2.1)) := measurable_fst.prodMk
        (c.encode_measurable.add (measurable_fst.comp measurable_snd))
  exact ⟨c.receiver_indep.comp hf measurable_fst, c.receiver_indep.comp hf measurable_snd⟩

/-- The message count and rate in bits per channel use. -/
def rate : ℝ := log2 ((c.extraMessages + 1 : ℕ) : ℝ) / n

/-- The probability of decoding error under the actual Bob law. -/
def error : ℝ := blockError c.bobLaw c.decode

/-- The normalized leakage to the actual Eve output, in nats per use. -/
def leakage : ℝ := (blockMutualInformation c.eveLaw).toReal / n

/-- The normalized Eve equivocation in bits per use. -/
def equivocation : ℝ := blockEquivocation c.eveLaw / n

/-- The difference in normalized mutual information between Bob and Eve,
in nats per use, on an actual randomized Gaussian block code. -/
def informationGap : ℝ :=
  ((blockMutualInformation c.bobLaw).toReal - (blockMutualInformation c.eveLaw).toReal) / n

/-- The complete zero-capacity finite-block information bound for actual
randomized encoders, including both zero receiver variances. -/
theorem informationGap_nonpos (hn : 0 < n) (hB : 0 ≤ B) (hzero : B ≤ A ∨ P = 0) :
    c.informationGap ≤ 0 := by
  obtain ⟨hY, hZ⟩ := c.signal_plus_state_indep
  have hT := c.signal_measurable.add c.state_measurable
  rcases hzero with hBA | hP
  · exact normalized_outputInformation_difference_nonpos c.law.toMeasure c.msg_measurable hT
      c.noiseY_measurable c.noiseZ_measurable hY hZ c.noiseY_gaussian c.noiseZ_gaussian hB hBA
  · have hp : (∫ ω, ∑ i, c.signal ω i ^ 2 ∂c.law.toMeasure) / n ≤ 0 := hP ▸ c.average_power
    have hBob := noisyMessageLaw_eq_map c.law.toMeasure c.msg_measurable hT
      c.noiseY_measurable hY c.noiseY_gaussian
    have hzeroBob := messageInformation_eq_zero_of_zero_power c.law.toMeasure c.msg_measurable
      c.state_measurable c.msg_indep_state c.square_integrable hp hn A
    have hBob' : noisyMessageLaw (c.law.toMeasure.map (fun ω => (c.msg ω, c.signal ω + c.state ω))) A = c.bobLaw := hBob
    have heq : blockMutualInformation c.bobLaw = 0 := by
      rw [← hBob']
      exact hzeroBob
    unfold informationGap
    rw [heq, ENNReal.toReal_zero, zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ENNReal.toReal_nonneg) (Nat.cast_nonneg n)

/-- The paper's inequality on message count is equivalent to the lower rate
constraint in bits for every positive blocklength. -/
theorem messageCount_ge_iff (hn : 0 < n) (R : ℝ) :
    (2 : ℝ) ^ ((n : ℝ) * R) ≤ ((c.extraMessages + 1 : ℕ) : ℝ) ↔ R ≤ c.rate := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm : 0 < ((c.extraMessages + 1 : ℕ) : ℝ) := by positivity
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num) _) hm,
    Real.log_rpow (by norm_num), rate, log2, le_div_iff₀ hn', le_div_iff₀ hlog]
  ring_nf

/-- The finite-block Fano bound on actual Eve equivocation. -/
theorem equivocation_le (C : ℝ) (hgap : c.informationGap ≤ C * Real.log 2) :
    c.equivocation ≤ C + 1 / (n : ℝ) + c.error * c.rate := by
  have h := normalized_blockEquivocation_le c.bobLaw c.eveLaw (c.bob_fst.trans c.eve_fst.symm)
    c.decode c.decode_measurable C hgap
  simpa only [equivocation, error, rate, Fintype.card_fin] using h

/-- The finite-block Fano converse with the exact Eve leakage and the message
count condition used for weak and strong secrecy. -/
theorem weakRate_le (R C : ℝ) (hR : R ≤ c.rate) (hgap : c.informationGap ≤ C * Real.log 2) :
    (1 - c.error) * R - 1 / (n : ℝ) ≤ c.leakage / Real.log 2 + C := by
  have hf : R ≤ log2 (Fintype.card (Fin (c.extraMessages + 1)) : ℝ) / n := by
    simpa only [Fintype.card_fin, rate] using hR
  have h := rate_le_blockLeakage_add_fano c.bobLaw c.eveLaw (c.bob_fst.trans c.msg_uniform)
    c.decode c.decode_measurable R C hf hgap
  simpa only [error, blockInformationBits, leakage, div_right_comm] using h

end GaussianWiretapBlockCode

variable {P Q A B : ℝ}

/-- The manuscript's weak secrecy converse as a limit of the actual finite-block
inequalities. The sequence's rates need only be eventually at least `R`. -/
theorem weakRate_le_of_informationGap (c : ∀ n, GaussianWiretapBlockCode n P Q A B) (R C : ℝ)
    (hR : ∀ᶠ n in atTop, R ≤ (c n).rate)
    (herr : Tendsto (fun n => (c n).error) atTop (𝓝 0))
    (hleak : Tendsto (fun n => (c n).leakage) atTop (𝓝 0))
    (hgap : ∀ᶠ n in atTop, (c n).informationGap ≤ C * Real.log 2) : R ≤ C := by
  have hi : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hleft : Tendsto (fun n => (1 - (c n).error) * R - 1 / (n : ℝ)) atTop (𝓝 R) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub herr).mul_const R).sub hi
  have hright : Tendsto (fun n => (c n).leakage / Real.log 2 + C) atTop (𝓝 C) := by
    simpa using (hleak.div_const (Real.log 2)).add_const C
  exact le_of_tendsto_of_tendsto hleft hright ((hR.and hgap).mono fun n h => (c n).weakRate_le R C h.1 h.2)

/-- The manuscript's rate--equivocation limit, given the finite-block information
gap bound for the actual channel laws. -/
theorem equivocationRate_le_of_informationGap (c : ∀ n, GaussianWiretapBlockCode n P Q A B)
    (R Re C : ℝ) (hRate : Tendsto (fun n => (c n).rate) atTop (𝓝 R))
    (herr : Tendsto (fun n => (c n).error) atTop (𝓝 0))
    (hRe : Re ≤ liminf (fun n => (c n).equivocation) atTop)
    (hgap : ∀ᶠ n in atTop, (c n).informationGap ≤ C * Real.log 2) : Re ≤ C := by
  have hi : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hupper : Tendsto (fun n : ℕ => C + 1 / (n : ℝ) + (c n).error * (c n).rate) atTop (𝓝 C) := by
    simpa using (tendsto_const_nhds.add hi).add (herr.mul hRate)
  refine hRe.trans (liminf_le_of_le ?_ ?_)
  · exact ⟨0, eventually_map.mpr (Eventually.of_forall fun n : ℕ => div_nonneg
      (blockEquivocation_nonneg_of_uniform (c n).eveLaw ((c n).eve_fst.trans (c n).msg_uniform))
      (Nat.cast_nonneg n))⟩
  · intro x hx
    apply ge_of_tendsto hupper
    filter_upwards [hx, hgap] with n hn hg
    exact hn.trans ((c n).equivocation_le C hg)

/-- No positive weakly secret rate is possible when Eve's noise is at most
Bob's or when the encoder has zero power, even with private randomization. -/
theorem weakRate_nonpos_of_zeroCapacity (c : ∀ n, GaussianWiretapBlockCode n P Q A B) (R : ℝ)
    (hB : 0 ≤ B) (hzero : B ≤ A ∨ P = 0)
    (hR : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) * R) ≤ (((c n).extraMessages + 1 : ℕ) : ℝ))
    (herr : Tendsto (fun n => (c n).error) atTop (𝓝 0))
    (hleak : Tendsto (fun n => (c n).leakage) atTop (𝓝 0)) : R ≤ 0 := by
  have hn : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  apply weakRate_le_of_informationGap c R 0 ?_ herr hleak ?_
  · exact (hn.and hR).mono fun n h => ((c n).messageCount_ge_iff h.1 R).mp h.2
  · exact hn.mono fun n hn' => by simpa using (c n).informationGap_nonpos hn' hB hzero

/-- Zero-capacity rate--equivocation branch of Theorem 2. -/
theorem equivocationRate_nonpos_of_zeroCapacity (c : ∀ n, GaussianWiretapBlockCode n P Q A B)
    (R Re : ℝ) (hB : 0 ≤ B) (hzero : B ≤ A ∨ P = 0)
    (hRate : Tendsto (fun n => (c n).rate) atTop (𝓝 R))
    (herr : Tendsto (fun n => (c n).error) atTop (𝓝 0))
    (hRe : Re ≤ liminf (fun n => (c n).equivocation) atTop) : Re ≤ 0 := by
  apply equivocationRate_le_of_informationGap c R Re 0 hRate herr hRe
  exact (eventually_gt_atTop 0).mono fun n hn => by
    simpa using (c n).informationGap_nonpos hn hB hzero

end
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
