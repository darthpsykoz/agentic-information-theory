import InfoTheory.Problems.QuantumCapacitySingleLetter
import InfoTheory.PaperProofs.QubitUniformHorizonSharpSupport.RepetitionBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Conditional horizon bounds for qubit channels with explicit constants

This module re-runs the arithmetic of `InfoTheory.PaperProofs.QubitUniformHorizon` for the
re-tuned family `Z_{1/2-δ} ∘ X_{δ²/8}` (bit-flip rate `q = δ²/8` instead of `δ²/20`), with the
good-vertex threshold `u = 2^{-24}` and the operating point `4kδ² = 2^{-33}`.

`FamilyBounds` packages the two channel estimates for the arithmetic argument.
`familyBounds_of_tunedShortBlockBounds` obtains this package from the short-block converse.
* The verified capacity lower bound `(7/250) δ² ≤ Q` for `δ ≤ 2^{-10}` comes from the length
  `⌈2/δ²⌉` repetition code: `1 - h(e^{-4}) - h((2+δ²)/8) ≥ 2·(7/250)·(1+δ²/2)`.
* The short-block converse is the log-determinant bound of the 2026-12-11 attempt with
  `γ = 8`, `u = 2^{-24}`: in nats,
  `log 2 · k · Q^{(k)}/k ≤ 10^6 z² + z (2 + 2^{24}) m (1 + log (1 + 1/m))`, `m = z/32`,
  for `z = 4kδ² ≤ 2^{-33}`.

The conclusions are a separation `Q - Q^{(k)}/k ≥ (7/500)·2^{-35}/k` at every length and
the lower bound `K(η) > (7/500)·2^{-35}/η` on any uniform additive-error horizon.
-/

namespace InfoTheory.PaperProofs.QubitUniformHorizonSharp

/-- The operating point `z₀ = 2^{-33}`. -/
noncomputable def z₀ : ℝ := (2 ^ 33 : ℝ)⁻¹

/-- The converse bound on total optimized coherent information, in nats, for `γ = 8`,
`u = 2^{-24}`. -/
noncomputable def converseBound (z : ℝ) : ℝ :=
  10 ^ 6 * z ^ 2 + z * (2 + 2 ^ 24) * (z / 32) * (1 + Real.log (1 + 32 / z))

/-- The two estimates needed for the horizon argument. -/
def FamilyBounds : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ (2 ^ 10 : ℝ)⁻¹ →
    ∃ N : QuantumChannel 2 2, (7 / 250 : ℝ) * δ ^ 2 ≤ quantumCapacity N ∧
      ∀ k : ℕ, 0 < k → 4 * (k : ℝ) * δ ^ 2 ≤ z₀ →
        Real.log 2 * (k : ℝ) * coherentInfoRegN N k ≤ converseBound (4 * (k : ℝ) * δ ^ 2)

/-- The remaining short-block premise for the tuned biased Pauli family. -/
def TunedShortBlockBounds : Prop :=
  ∀ (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ (2 ^ 10 : ℝ)⁻¹) (k : ℕ),
    0 < k → 4 * (k : ℝ) * δ ^ 2 ≤ z₀ →
      Real.log 2 * (k : ℝ) * coherentInfoRegN (tunedPauli δ hδ hδ') k ≤
        converseBound (4 * (k : ℝ) * δ ^ 2)

/-- The repetition witness supplies the capacity lower estimate in `FamilyBounds`. -/
theorem familyBounds_of_tunedShortBlockBounds (h : TunedShortBlockBounds) : FamilyBounds := by
  intro δ hδ hδ'
  have hrate := tuned_repetition_rate hδ hδ'
  exact ⟨tunedPauli δ hδ hδ', hrate.1.trans hrate.2, h δ hδ hδ'⟩

private theorem log_one_add_le : Real.log (1 + 32 / z₀) ≤ 39 * Real.log 2 := by
  have hz : 32 / z₀ = 2 ^ 38 := by
    unfold z₀; rw [div_inv_eq_mul]; norm_num
  have hpow : Real.log ((2 : ℝ) ^ 39) = 39 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  rw [hz, ← hpow]
  apply Real.log_le_log (by positivity)
  norm_num

/-- The arithmetic core: at `z₀ = 2^{-33}` the converse bound is at most
`log 2 · (7/250) · z₀ / 8` nats. -/
theorem converseBound_at_z₀ :
    converseBound z₀ ≤ Real.log 2 * ((7 / 250 : ℝ) * z₀ / 8) := by
  have hz : 0 < z₀ := by unfold z₀; positivity
  have hlog := log_one_add_le
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have hdiv : z₀ / 32 = (2 ^ 38 : ℝ)⁻¹ := by unfold z₀; norm_num
  have hz' : z₀ = (2 ^ 33 : ℝ)⁻¹ := rfl
  have key : 10 ^ 6 * z₀ + (2 + 2 ^ 24) * (z₀ / 32) * (1 + Real.log (1 + 32 / z₀)) ≤
      Real.log 2 * ((7 / 250 : ℝ) / 8) := by
    rw [hdiv]
    have h1 : (2 + 2 ^ 24 : ℝ) * (2 ^ 38 : ℝ)⁻¹ * (1 + Real.log (1 + 32 / z₀)) ≤
        (2 + 2 ^ 24 : ℝ) * (2 ^ 38 : ℝ)⁻¹ * (1 + 39 * 0.6931471808) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have h2 : (10 : ℝ) ^ 6 * z₀ = 10 ^ 6 * (2 ^ 33 : ℝ)⁻¹ := by rw [hz']
    rw [h2]
    have h3 : (10 : ℝ) ^ 6 * (2 ^ 33 : ℝ)⁻¹ +
        (2 + 2 ^ 24 : ℝ) * (2 ^ 38 : ℝ)⁻¹ * (1 + 39 * 0.6931471808) ≤
        0.6931471803 * ((7 / 250 : ℝ) / 8) := by norm_num
    nlinarith
  calc
    converseBound z₀ = z₀ * (10 ^ 6 * z₀ + (2 + 2 ^ 24) * (z₀ / 32) *
        (1 + Real.log (1 + 32 / z₀))) := by unfold converseBound; ring
    _ ≤ z₀ * (Real.log 2 * ((7 / 250 : ℝ) / 8)) := mul_le_mul_of_nonneg_left key hz.le
    _ = Real.log 2 * ((7 / 250 : ℝ) * z₀ / 8) := by ring

/-- Under the two family estimates, every positive block length has a qubit channel with
capacity gap at least `(7/500)·2^{-35}/k` bits per use. -/
theorem exists_gap (h : FamilyBounds) {k : ℕ} (hk : 0 < k) :
    ∃ N : QuantumChannel 2 2,
      (7 / 500 : ℝ) * (z₀ / 4) / (k : ℝ) ≤ quantumCapacity N - coherentInfoRegN N k := by
  have hz : 0 < z₀ := by unfold z₀; positivity
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  set δ := Real.sqrt (z₀ / (4 * (k : ℝ))) with hδdef
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hδsq : δ ^ 2 = z₀ / (4 * (k : ℝ)) := Real.sq_sqrt (by positivity)
  have hδsmall : δ ≤ (2 ^ 10 : ℝ)⁻¹ := by
    have hsq : δ ^ 2 ≤ ((2 ^ 10 : ℝ)⁻¹) ^ 2 := by
      rw [hδsq, div_le_iff₀ (by positivity : 0 < 4 * (k : ℝ))]
      unfold z₀
      have : (0 : ℝ) ≤ (2 ^ 33 : ℝ)⁻¹ := by positivity
      nlinarith
    exact (pow_le_pow_iff_left₀ hδ.le (by positivity) (by norm_num)).1 hsq
  have hzδ : 4 * (k : ℝ) * δ ^ 2 = z₀ := by rw [hδsq]; field_simp
  obtain ⟨N, hcap, hreg⟩ := h δ hδ hδsmall
  have hbound := hreg k hk (by rw [hzδ])
  rw [hzδ] at hbound
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hregle : (k : ℝ) * coherentInfoRegN N k ≤ (7 / 250 : ℝ) * z₀ / 8 := by
    apply (mul_le_mul_iff_of_pos_left hln).mp
    rw [← mul_assoc]
    exact hbound.trans converseBound_at_z₀
  have hregle' : coherentInfoRegN N k ≤ (7 / 250 : ℝ) * z₀ / 8 / (k : ℝ) := by
    rw [le_div_iff₀ hkR]; linarith
  have hcap' : (7 / 250 : ℝ) * z₀ / 4 / (k : ℝ) ≤ quantumCapacity N := by
    convert hcap using 1
    rw [hδsq]; field_simp
  refine ⟨N, ?_⟩
  have e1 : (7 / 250 : ℝ) * z₀ / 4 / (k : ℝ) =
      2 * ((7 / 250 : ℝ) * z₀ / 8 / (k : ℝ)) := by ring
  have e2 : (7 / 500 : ℝ) * (z₀ / 4) / (k : ℝ) = (7 / 250 : ℝ) * z₀ / 8 / (k : ℝ) := by ring
  rw [e2]
  linarith

/-- A positive block length with uniform additive error strictly below `η` on all qubit
channels must exceed `(7/500)·2^{-35}/η ≈ 4.07·10^{-13}/η`. -/
theorem horizon_gt_inverse_error (h : FamilyBounds) {k : ℕ} (hk : 0 < k)
    {η : ℝ} (hη : 0 < η)
    (happrox : ∀ N : QuantumChannel 2 2, quantumCapacity N - coherentInfoRegN N k < η) :
    (7 / 500 : ℝ) * (z₀ / 4) / η < (k : ℝ) := by
  obtain ⟨N, hgap⟩ := exists_gap h hk
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have h1 := hgap.trans_lt (happrox N)
  rw [div_lt_iff₀ hkR] at h1
  rw [div_lt_iff₀ hη]
  linarith

/-- The two family estimates imply the negation of the frozen statement. -/
theorem not_statement (h : FamilyBounds) :
    ¬ InfoTheory.Problems.QuantumCapacitySingleLetter.Statement := by
  intro hs
  obtain ⟨k, hk, hreg⟩ := hs 2 2 (by decide) (by decide)
  obtain ⟨N, hgap⟩ := exists_gap h hk
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hz : 0 < z₀ := by unfold z₀; positivity
  have hpos : 0 < (7 / 500 : ℝ) * (z₀ / 4) / (k : ℝ) := by positivity
  rw [hreg N, sub_self] at hgap
  exact (not_le_of_gt hpos) hgap

end InfoTheory.PaperProofs.QubitUniformHorizonSharp

run_cmd do
  for result in #[``InfoTheory.PaperProofs.QubitUniformHorizonSharp.constantXWord_apply,
      ``InfoTheory.PaperProofs.QubitUniformHorizonSharp.xRepetitionState_mat,
      ``InfoTheory.PaperProofs.QubitUniformHorizonSharp.biasedPauli_apply,
      ``InfoTheory.PaperProofs.QubitUniformHorizonSharp.coherentInfo_xRepetition,
      ``InfoTheory.PaperProofs.QubitUniformHorizonSharp.repetition_coherentInfo_lower,
      ``InfoTheory.PaperProofs.QubitUniformHorizonSharp.repetition_rate_lower,
      ``InfoTheory.PaperProofs.QubitUniformHorizonSharp.tuned_repetition_rate,
      ``InfoTheory.PaperProofs.QubitUniformHorizonSharp.baseline_repetition_rate,
      ``InfoTheory.PaperProofs.QubitUniformHorizonSharp.familyBounds_of_tunedShortBlockBounds,
      ``InfoTheory.PaperProofs.QubitUniformHorizonSharp.converseBound_at_z₀,
      ``InfoTheory.PaperProofs.QubitUniformHorizonSharp.exists_gap,
      ``InfoTheory.PaperProofs.QubitUniformHorizonSharp.horizon_gt_inverse_error,
      ``InfoTheory.PaperProofs.QubitUniformHorizonSharp.not_statement] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
