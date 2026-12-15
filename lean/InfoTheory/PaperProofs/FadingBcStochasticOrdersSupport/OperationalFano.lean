import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.LessNoisy
import InfoTheory.Bridge.Mathlib
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Continuous-output Fano bound for the uniform finite messages in the
operational converse for Theorem 3. -/

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private theorem boolMeasure_bernoulli (ν : Measure Bool) [IsProbabilityMeasure ν]
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hν : ν {true} = ENNReal.ofReal p) :
    ν = InfoTheory.Bridge.toMeasure (InfoTheory.ProbDist.bernoulli p hp.1 hp.2) := by
  apply Measure.ext_of_singleton
  intro b
  cases b
  · rw [InfoTheory.Bridge.toMeasure_singleton]
    have he : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
    rw [he, measure_compl (measurableSet_singleton true) (measure_ne_top _ _), measure_univ, hν]
    simpa only [InfoTheory.ProbDist.bernoulli, Bool.false_eq_true, ite_false, ENNReal.ofReal_one] using
      (ENNReal.ofReal_sub 1 hp.1).symm
  · simpa [InfoTheory.Bridge.toMeasure_singleton, InfoTheory.ProbDist.bernoulli] using hν

private theorem scaledBernoulliKL_ge (p q : ℝ) (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    -p * Real.log q - Real.log 2 ≤
      (klDiv (InfoTheory.Bridge.toMeasure (InfoTheory.ProbDist.bernoulli p hp.1 hp.2))
        (InfoTheory.Bridge.toMeasure (InfoTheory.ProbDist.bernoulli q hq.1.le hq.2.le))).toReal := by
  let A := InfoTheory.ProbDist.bernoulli p hp.1 hp.2
  let B := InfoTheory.ProbDist.bernoulli q hq.1.le hq.2.le
  have hB (b : Bool) : 0 < B.pmf b := by
    cases b
    · exact sub_pos.mpr hq.2
    · exact hq.1
  have hac : InfoTheory.AbsCont A B := fun b h => ((hB b).ne' h).elim
  rw [← InfoTheory.Bridge.klDivergence_eq_toReal_klDiv A B hac]
  have hterm (b : Bool) :
      (if A.pmf b ≤ 0 then 0 else A.pmf b * InfoTheory.log2 (A.pmf b / B.pmf b)) =
        (A.pmf b * Real.log (A.pmf b) - A.pmf b * Real.log (B.pmf b)) / Real.log 2 := by
    by_cases hz : A.pmf b = 0
    · simp [hz]
    · rw [ite_eq_right (not_le.mpr (lt_of_le_of_ne (A.nonneg b) (Ne.symm hz))),
        InfoTheory.log2, Real.log_div hz (hB b).ne']
      ring
  simp only [InfoTheory.klDivergence, Fintype.sum_bool, hterm, mul_add]
  rw [mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne',
    mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  change -p*Real.log q-Real.log 2 ≤
    p*Real.log p-p*Real.log q + ((1-p)*Real.log (1-p)-(1-p)*Real.log (1-q))
  have hE := Real.binEntropy_le_log_two (p := p)
  simp only [Real.binEntropy, Real.log_inv] at hE
  have hlog : Real.log (1-q) ≤ 0 := Real.log_nonpos (sub_nonneg.mpr hq.2.le)
    (sub_le_self _ hq.1.le)
  have hnon := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.2) hlog
  linarith

/-- Uniform finite messages observed through an arbitrary measurable output.
Data processing to the correctness event gives Fano's logarithmic loss in
nats, with no discrete-output or density assumption. -/
theorem continuous_uniformMessage_fano {M Y : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace Y]
    (ρ : Measure (M × Y)) [IsProbabilityMeasure ρ] (hM : 1 < Fintype.card M)
    (huniform : ∀ m : M, ρ.fst {m} = (Fintype.card M : ℝ≥0∞)⁻¹)
    (decode : Y → M) (hdecode : Measurable decode) (hfin : jointInformation ρ ≠ ⊤) :
    let e := (ρ {z | decode z.2 ≠ z.1}).toReal
    Real.log (Fintype.card M : ℝ) ≤ (jointInformation ρ).toReal +
      Real.log 2 + e*Real.log (Fintype.card M : ℝ) := by
  classical
  let E : Set (M × Y) := {z | decode z.2 = z.1}
  let flag (z : M × Y) : Bool := decide (z ∈ E)
  have hE : MeasurableSet E := measurableSet_eq_fun (hdecode.comp measurable_snd) measurable_fst
  have hpre : flag ⁻¹' {true} = E := by ext z; simp [flag]
  have hf : Measurable flag := measurable_to_bool (hpre ▸ hE)
  let prod := ρ.fst.prod ρ.snd
  have hprod : prod E = (Fintype.card M : ℝ≥0∞)⁻¹ := by
    unfold prod
    rw [Measure.prod_apply_symm hE]
    have hsection (y : Y) : (fun m => (m, y)) ⁻¹' E = ({decode y} : Set M) := by
      ext m
      simp [E, eq_comm]
    simp only [hsection, huniform, lintegral_const, measure_univ, mul_one]
  let p := (ρ E).toReal
  let q := (Fintype.card M : ℝ)⁻¹
  have hp : p ∈ Set.Icc 0 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    change (ρ E).toReal ≤ 1
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one (μ := ρ) (s := E))
  have hcard : (1 : ℝ) < Fintype.card M := by exact_mod_cast hM
  have hq : q ∈ Set.Ioo 0 1 := ⟨inv_pos.mpr (zero_lt_one.trans hcard),
    inv_lt_one_of_one_lt₀ hcard⟩
  let hPmap : IsProbabilityMeasure (ρ.map flag) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let hQmap : IsProbabilityMeasure (prod.map flag) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hpMap := boolMeasure_bernoulli (ρ.map flag) hp (by
    rw [Measure.map_apply hf (measurableSet_singleton true), hpre, ENNReal.ofReal_toReal (measure_ne_top _ _)])
  have hqMap := boolMeasure_bernoulli (prod.map flag) ⟨hq.1.le, hq.2.le⟩ (by
    rw [Measure.map_apply hf (measurableSet_singleton true), hpre, hprod]
    simp [q, ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hcard), ENNReal.ofReal_natCast])
  have hD := klDiv_map_le ρ prod hf
  rw [hpMap, hqMap] at hD
  have h := (scaledBernoulliKL_ge p q hp hq).trans (ENNReal.toReal_mono hfin hD)
  have hcompl : {z : M × Y | decode z.2 ≠ z.1} = Eᶜ := rfl
  rw [hcompl, measure_compl hE (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_sub_of_le (prob_le_one (μ := ρ) (s := E)) ENNReal.one_ne_top,
    ENNReal.toReal_one]
  change Real.log (Fintype.card M : ℝ) ≤
    (jointInformation ρ).toReal + Real.log 2 + (1-p)*Real.log (Fintype.card M : ℝ)
  rw [show Real.log q = -Real.log (Fintype.card M : ℝ) from Real.log_inv _] at h
  linarith

private theorem uniform_jointMeasure_le {M Y : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace Y]
    (ρ : Measure (M × Y)) [IsProbabilityMeasure ρ] (hM : 0 < Fintype.card M)
    (huniform : ∀ m : M, ρ.fst {m} = (Fintype.card M : ℝ≥0∞)⁻¹) :
    ρ ≤ (Fintype.card M : ℝ≥0∞) • (ρ.fst.prod ρ.snd) := by
  classical
  apply Measure.le_iff.mpr
  intro s hs
  let A (m : M) : Set Y := Prod.mk m ⁻¹' s
  have hA (m : M) : MeasurableSet (A m) := measurable_prodMk_left hs
  have hdecomp : s = ⋃ m : M, ({m} : Set M) ×ˢ A m := by
    ext z
    simp only [mem_iUnion, mem_prod, mem_singleton_iff]
    exact ⟨fun hz => ⟨z.1, rfl, hz⟩, by rintro ⟨m, rfl, h⟩; exact h⟩
  have hcard : (Fintype.card M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.ne'
  calc
    ρ s ≤ ∑ m : M, ρ (({m} : Set M) ×ˢ A m) := by
      rw [hdecomp]
      exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
    _ ≤ ∑ m : M, ρ.snd (A m) := by
      apply Finset.sum_le_sum
      intro m _
      rw [Measure.snd_apply (hA m), ← univ_prod]
      exact measure_mono (prod_mono_left (subset_univ _))
    _ = _ := by
      rw [smul_apply, Measure.prod_apply hs, lintegral_fintype]
      simp only [huniform, smul_eq_mul, Finset.mul_sum, ← mul_assoc, A]
      apply Finset.sum_congr rfl
      intro m _
      rw [mul_right_comm, ENNReal.mul_inv_cancel hcard (ENNReal.natCast_ne_top _), one_mul]

/-- Mutual information with a uniform finite message is finite for every
measurable output. This discharges the finiteness hypothesis of Fano
independently of the fade and input moments. -/
theorem uniform_jointInformation_ne_top {M Y : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace Y]
    (ρ : Measure (M × Y)) [IsProbabilityMeasure ρ] (hM : 0 < Fintype.card M)
    (huniform : ∀ m : M, ρ.fst {m} = (Fintype.card M : ℝ≥0∞)⁻¹) :
    jointInformation ρ ≠ ⊤ := by
  let prod := ρ.fst.prod ρ.snd
  let K : ℝ≥0∞ := Fintype.card M
  have hK : K ≠ ⊤ := ENNReal.natCast_ne_top _
  have hdom : ρ ≤ K • prod := uniform_jointMeasure_le ρ hM huniform
  have hac : ρ ≪ prod := fun s hs => le_antisymm
    (by simpa [smul_apply, hs] using ((Measure.le_iff'.mp hdom) s)) bot_le
  have hRN : ρ.rnDeriv prod ≤ᵐ[prod] fun _ => K := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (ρ.measurable_rnDeriv prod)
    intro s hs _
    rw [Measure.setLIntegral_rnDeriv hac, lintegral_const, Measure.restrict_apply_univ]
    exact (Measure.le_iff'.mp hdom) s
  have hKpos : 0 < K.toReal := by dsimp [K]; exact_mod_cast hM
  have hK₁ : 1 ≤ K.toReal := by dsimp [K]; exact_mod_cast hM
  have hKL : (fun x => ENNReal.ofReal (klFun (ρ.rnDeriv prod x).toReal)) ≤ᵐ[prod]
      fun _ => ENNReal.ofReal (K.toReal * Real.log K.toReal + 1) := by
    filter_upwards [hRN] with x hx
    let t := (ρ.rnDeriv prod x).toReal
    have ht : 0 ≤ t := ENNReal.toReal_nonneg
    have hle : t ≤ K.toReal := ENNReal.toReal_mono hK hx
    apply ENNReal.ofReal_le_ofReal
    rw [klFun_apply]
    change t*Real.log t + 1-t ≤ _
    by_cases h : t = 0
    · simpa [h] using mul_nonneg hKpos.le (Real.log_nonneg hK₁)
    · have hlog := Real.log_le_log (lt_of_le_of_ne ht (Ne.symm h)) hle
      calc
        _ ≤ t*Real.log K.toReal+1 := by linarith only [mul_le_mul_of_nonneg_left hlog ht, ht]
        _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hle (Real.log_nonneg hK₁)) 1
  unfold jointInformation
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  exact (lt_of_le_of_lt (lintegral_mono_ae hKL) (by simp : (∫⁻ _ : M × Y,
    ENNReal.ofReal (K.toReal * Real.log K.toReal + 1) ∂prod) < ⊤)).ne

/-- The operational Fano estimate including a singleton message. -/
theorem continuous_uniformMessage_fano_full {M Y : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace Y]
    (ρ : Measure (M × Y)) [IsProbabilityMeasure ρ] (hM : 0 < Fintype.card M)
    (huniform : ∀ m : M, ρ.fst {m} = (Fintype.card M : ℝ≥0∞)⁻¹)
    (decode : Y → M) (hdecode : Measurable decode) :
    let e := (ρ {z | decode z.2 ≠ z.1}).toReal
    Real.log (Fintype.card M : ℝ) ≤ (jointInformation ρ).toReal +
      Real.log 2 + e*Real.log (Fintype.card M : ℝ) := by
  rcases eq_or_lt_of_le (Nat.succ_le_iff.mpr hM) with h₁ | h₂
  · simpa [← h₁] using add_nonneg (ENNReal.toReal_nonneg (a := jointInformation ρ))
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  · exact continuous_uniformMessage_fano ρ h₂ huniform decode hdecode
      (uniform_jointInformation_ne_top ρ hM huniform)

open Lean in
run_cmd do
  for result in #[``continuous_uniformMessage_fano, ``uniform_jointInformation_ne_top,
      ``continuous_uniformMessage_fano_full] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
