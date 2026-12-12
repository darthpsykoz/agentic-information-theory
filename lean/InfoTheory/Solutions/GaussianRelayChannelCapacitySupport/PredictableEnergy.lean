import InfoTheory.Bridge.GaussianConverse
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Predictable mean energy against the standard Gaussian reference

A strictly causal real drift defines a probability-density tilt of product
Gaussian noise. Testing relative entropy against this tilt bounds the
energy of a predictable conditional mean without invoking a chain rule
for continuous mutual information.
-/

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

open MeasureTheory InformationTheory Bridge
open scoped BigOperators ENNReal

private theorem causal_gaussian_exp_integral {n : ℕ}
    {d : Fin n → (Fin n → ℝ) → ℝ} (hc : IsStrictlyCausal d)
    (hm : ∀ i, Measurable (d i)) :
    Integrable (fun y => Real.exp (causalBlockLLR 1 1 d y)) (awgnNoise n 1) ∧
    (∫ y, Real.exp (causalBlockLLR 1 1 d y) ∂(awgnNoise n 1)) = 1 := by
  let G := awgnNoise n 1
  let Q := G.map (causalOutput d)
  let L := causalBlockLLR 1 1 d
  have hL : Measurable L := measurable_causalBlockLLR 1 1 hm
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (measurable_causalOutput hm).aemeasurable).2 inferInstance
  have hLneg : Measurable (fun y => ENNReal.ofReal (Real.exp (-L y))) :=
    hL.neg.exp.ennreal_ofReal
  have hQ : G.withDensity (fun y => ENNReal.ofReal (Real.exp (L y))) = Q := calc
    _ = (Q.withDensity (fun y => ENNReal.ofReal (Real.exp (-L y)))).withDensity
        (fun y => ENNReal.ofReal (Real.exp (L y))) := by
          rw [← awgnNoise_eq_withDensity_causalBlockLLR zero_lt_one zero_lt_one hc hm]
    _ = Q := by
      rw [← withDensity_mul Q hLneg hL.exp.ennreal_ofReal]
      have he : (fun y => ENNReal.ofReal (Real.exp (-L y))) *
          (fun y => ENNReal.ofReal (Real.exp (L y))) = 1 := by
        funext y
        rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp
      rw [he, withDensity_one]
  have hmass : (∫⁻ y, ENNReal.ofReal (Real.exp (L y)) ∂G) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hQ, measure_univ]
  have hi : Integrable (fun y => Real.exp (L y)) G := by
    refine ⟨hL.exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (Real.exp_pos (L y)).le), hmass]
    exact ENNReal.one_lt_top
  refine ⟨hi, ?_⟩
  have h := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => (Real.exp_pos (L y)).le)
  rw [hmass] at h
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (integral_nonneg fun y => (Real.exp_pos (L y)).le),
    ENNReal.toReal_one] at h'
  exact h'

/-- Relative entropy from standard product Gaussian noise dominates every
strictly causal Gaussian drift test. The right side uses nats. -/
theorem causal_gaussian_test_le_kl {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hac : μ ≪ awgnNoise n 1) (hi : Integrable (llr μ (awgnNoise n 1)) μ)
    {d : Fin n → (Fin n → ℝ) → ℝ} (hc : IsStrictlyCausal d) (hm : ∀ i, Measurable (d i))
    (hL : Integrable (causalBlockLLR 1 1 d) μ) :
    (∫ y, causalBlockLLR 1 1 d y ∂μ) ≤ (klDiv μ (awgnNoise n 1)).toReal := by
  let G := awgnNoise n 1
  let L := causalBlockLLR 1 1 d
  obtain ⟨he, he1⟩ := causal_gaussian_exp_integral hc hm
  have hQ : μ ≪ G.tilted L := hac.trans (absolutelyContinuous_tilted he)
  have hg := toReal_klDiv_of_measure_eq hQ (by
    rw [measure_univ, (isProbabilityMeasure_tilted he).measure_univ])
  rw [integral_llr_tilted_right hac hL he hi, he1, Real.log_one, add_zero] at hg
  rw [toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ])]
  linarith [ENNReal.toReal_nonneg (a := klDiv μ (G.tilted L))]

/-- A square-integrable strictly causal predictor whose residual is
orthogonal to the predictor has total squared norm at most twice the
divergence to standard Gaussian noise. For the silent output of a relay
channel, the predictors of each coordinate are the source conditional
means given the corresponding noisy prefixes. -/
theorem predictable_energy_le_two_kl {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hac : μ ≪ awgnNoise n 1) (hi : Integrable (llr μ (awgnNoise n 1)) μ)
    {d : Fin n → (Fin n → ℝ) → ℝ} (hc : IsStrictlyCausal d) (hm : ∀ i, Measurable (d i))
    (hsq : ∀ i, Integrable (fun y => d i y ^ 2) μ)
    (hr : ∀ i, Integrable (fun y => d i y * (y i - d i y)) μ)
    (horth : ∀ i, (∫ y, d i y * (y i - d i y) ∂μ) = 0) :
    (∑ i, ∫ y, d i y ^ 2 ∂μ) ≤ 2 * (klDiv μ (awgnNoise n 1)).toReal := by
  have he : causalBlockLLR 1 1 d =
      fun y => ∑ i, (d i y * (y i - d i y) + d i y ^ 2 / 2) := by
    funext y
    unfold causalBlockLLR
    exact Finset.sum_congr rfl fun i _ => by rw [div_self one_ne_zero, Real.log_one]; ring
  have hI : ∀ i, Integrable (fun y => d i y * (y i - d i y) + d i y ^ 2 / 2) μ :=
    fun i => (hr i).add ((hsq i).div_const _)
  have hL : Integrable (causalBlockLLR 1 1 d) μ :=
    he ▸ integrable_finsetSum _ (fun i _ => hI i)
  have h := causal_gaussian_test_le_kl μ hac hi hc hm hL
  rw [he, integral_finsetSum _ (fun i _ => hI i)] at h
  have ht (i : Fin n) :
      (∫ y, d i y * (y i - d i y) + d i y ^ 2 / 2 ∂μ) =
        (∫ y, d i y ^ 2 ∂μ) / 2 := by
    rw [integral_add (hr i) ((hsq i).div_const _), horth i, zero_add, integral_div]
  simp_rw [ht, ← Finset.sum_div] at h
  linarith

/-- The σ-algebra generated by the coordinates strictly before slot `i`. -/
abbrev relayPrefixSigma {n : ℕ} (i : Fin n) : MeasurableSpace (Fin n → ℝ) :=
  MeasurableSpace.comap (fun y (j : Fin i.val) => y ⟨j.val, j.isLt.trans i.isLt⟩) inferInstance

set_option maxHeartbeats 1000000 in
/-- Predictable energy bound for the actual prefix conditional means of an
arbitrary square-integrable output law with finite Gaussian divergence. -/
theorem prefix_condExp_energy_le_two_kl {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hac : μ ≪ awgnNoise n 1) (hi : Integrable (llr μ (awgnNoise n 1)) μ)
    (h₂ : ∀ i : Fin n, MemLp (fun y => y i) 2 μ) :
    (∑ i : Fin n, ∫ y, (μ[(fun z => z i) | relayPrefixSigma i] y) ^ 2 ∂μ) ≤
      2 * (klDiv μ (awgnNoise n 1)).toReal := by
  let past := fun (i : Fin n) (y : Fin n → ℝ) (j : Fin i.val) =>
    y ⟨j.val, j.isLt.trans i.isLt⟩
  have hp (i : Fin n) : Measurable (past i) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hs (i : Fin n) : relayPrefixSigma i ≤ (inferInstance : MeasurableSpace (Fin n → ℝ)) :=
    (hp i).comap_le
  let d : Fin n → (Fin n → ℝ) → ℝ := fun i => μ[(fun y => y i) | relayPrefixSigma i]
  have hsm (i : Fin n) : StronglyMeasurable[relayPrefixSigma i] (d i) := stronglyMeasurable_condExp
  have hc : IsStrictlyCausal d := by
    intro i y y' h
    have hd : Measurable[(inferInstance : MeasurableSpace (Fin i.val → ℝ)).comap (past i)] (d i) :=
      (hsm i).measurable
    obtain ⟨f, _, hf⟩ := hd.exists_eq_measurable_comp
    have he : past i y = past i y' := funext fun j => h _ j.isLt
    rw [hf, Function.comp_apply, Function.comp_apply, he]
  have hD (i : Fin n) : MemLp (d i) 2 μ := by
    have hEq := MemLp.condExpL2_ae_eq_condExp (𝕜 := ℝ) (hs i) (h₂ i)
    rw [memLp_congr_ae hEq.symm]
    exact Lp.memLp _
  have hsq (i : Fin n) := (hD i).integrable_sq
  have hr (i : Fin n) : Integrable (fun y => d i y * (y i - d i y)) μ :=
    (hD i).integrable_mul ((h₂ i).sub (hD i))
  have horth (i : Fin n) : (∫ y, d i y * (y i - d i y) ∂μ) = 0 := by
    let f : (Fin n → ℝ) → ℝ := fun y => y i
    have hf : Integrable f μ := (h₂ i).integrable one_le_two
    have hmul : Integrable (d i * f) μ := (hD i).integrable_mul (h₂ i)
    have hpull := condExp_mul_of_stronglyMeasurable_left (hsm i) hmul hf
    calc
      _ = (∫ y, d i y * f y ∂μ) - ∫ y, d i y ^ 2 ∂μ := by
        simp_rw [mul_sub, ← pow_two]
        exact integral_sub hmul (hsq i)
      _ = 0 := by
        change (∫ y, (d i * f) y ∂μ) - ∫ y, d i y ^ 2 ∂μ = 0
        rw [← integral_condExp (hs i) (f := d i * f), integral_congr_ae hpull]
        change (∫ y, d i y * d i y ∂μ) - ∫ y, d i y ^ 2 ∂μ = 0
        simp only [← pow_two, sub_self]
  exact predictable_energy_le_two_kl μ hac hi hc (fun i => ((hsm i).mono (hs i)).measurable)
    hsq hr horth

open Lean Elab Command in
run_cmd do
  for decl in #[``causal_gaussian_exp_integral, ``causal_gaussian_test_le_kl, ``predictable_energy_le_two_kl, ``relayPrefixSigma, ``prefix_condExp_energy_le_two_kl] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "unexpected axioms in {decl}: {extra}"

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
