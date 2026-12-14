import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Exact Gaussian observation rescaling in the affine-bridge converse. -/

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- The conditional law of independent Gaussian observation coordinates,
with mean vector `a • x` and scalar covariance `v Iₙ`. -/
noncomputable def blockGaussianLaw {n : ℕ} (a : ℝ) (v : ℝ≥0) (x : Fin n → ℝ) :
    Measure (Fin n → ℝ) :=
  Measure.pi (fun i => gaussianReal (a * x i) v)

private noncomputable def blockNoiseLaw (n : ℕ) (v : ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 v)

private instance (n : ℕ) (v : ℝ≥0) : IsProbabilityMeasure (blockNoiseLaw n v) := by
  unfold blockNoiseLaw
  infer_instance

/-- A measurable Gaussian transition kernel constructed by adding
independent noise to the scaled input vector. -/
noncomputable def gaussianBlockKernel (n : ℕ) (a : ℝ) (v : ℝ≥0) :
    Kernel (Fin n → ℝ) (Fin n → ℝ) :=
  (Kernel.id ⊗ₖ Kernel.const _ (blockNoiseLaw n v)).map (fun p i => a * p.1 i + p.2 i)

/-- Each transition is the product of the corresponding one-dimensional
Gaussian laws with the stated mean and variance. -/
theorem gaussianBlockKernel_apply {n : ℕ} (a : ℝ) (v : ℝ≥0) (x : Fin n → ℝ) :
    gaussianBlockKernel n a v x = blockGaussianLaw a v x := by
  let F := fun (p : (Fin n → ℝ) × (Fin n → ℝ)) i => a * p.1 i + p.2 i
  have hF : Measurable F := measurable_pi_iff.mpr (fun i => by fun_prop)
  have hshift : (blockNoiseLaw n v).map (fun y i => a * x i + y i) = blockGaussianLaw a v x := by
    have hm (i : Fin n) : AEMeasurable (fun y : ℝ => a * x i + y) (gaussianReal 0 v) :=
      (by fun_prop : Measurable (fun y : ℝ => a * x i + y)).aemeasurable
    unfold blockNoiseLaw blockGaussianLaw
    rw [Measure.pi_map_pi hm]
    simp [gaussianReal_map_const_add]
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ y, f y ∂(Kernel.id ⊗ₖ Kernel.const _ (blockNoiseLaw n v)).map F x) =
    ∫⁻ y, f y ∂blockGaussianLaw a v x
  have hfF : Measurable (fun p => f (F p)) := hf.comp hF
  rw [Kernel.lintegral_map _ hF _ hf, Kernel.lintegral_compProd _ _ _ hfF]
  simp only [Kernel.const_apply, Kernel.lintegral_id]
  rw [← hshift, lintegral_map hf (measurable_pi_iff.mpr (fun i => by fun_prop))]

instance (n : ℕ) (a : ℝ) (v : ℝ≥0) : IsMarkovKernel (gaussianBlockKernel n a v) where
  isProbabilityMeasure x := by
    rw [gaussianBlockKernel_apply]
    unfold blockGaussianLaw
    infer_instance

/-- The invertible observation map used in the affine-bridge argument. -/
noncomputable def blockRescale {n : ℕ} (b : ℝ) (hb : b ≠ 0) :
    (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun y := fun i => y i / b
  invFun z := fun i => z i * b
  left_inv := fun y => funext (fun i => div_mul_cancel₀ (y i) hb)
  right_inv := fun y => funext (fun i => mul_div_cancel_right₀ (y i) hb)
  measurable_toFun := by
    change Measurable (fun y : Fin n → ℝ => fun i => y i / b)
    exact measurable_pi_iff.mpr (fun i => by fun_prop)
  measurable_invFun := by
    change Measurable (fun y : Fin n → ℝ => fun i => y i * b)
    exact measurable_pi_iff.mpr (fun i => by fun_prop)

/-- Pushforward of the Gaussian block law by `Z = Y/b` identifies the
conditional mean and covariance exactly, for either sign of `b`. -/
theorem blockGaussianLaw_rescale {n : ℕ} (a b : ℝ) (hb : b ≠ 0) (v : ℝ≥0)
    (x : Fin n → ℝ) :
    (blockGaussianLaw a v x).map (blockRescale b hb) =
      blockGaussianLaw (a / b) (v / (b ^ 2).toNNReal) x := by
  unfold blockGaussianLaw
  have hf (i : Fin n) : AEMeasurable (fun y : ℝ => y / b) (gaussianReal (a * x i) v) :=
    (by fun_prop : Measurable (fun y : ℝ => y / b)).aemeasurable
  change (Measure.pi (fun i => gaussianReal (a * x i) v)).map (fun y i => y i / b) = _
  rw [Measure.pi_map_pi hf]
  congr 1
  funext i
  have hv : NNReal.mk (b ^ 2) (sq_nonneg b) = (b ^ 2).toNNReal :=
    NNReal.eq (Real.coe_toNNReal (b ^ 2) (sq_nonneg b)).symm
  rw [gaussianReal_map_div_const, hv]
  congr 1
  ring

/-- For the normalized correlation model the rescaled covariance is
`(1-a²)/b²`, and the rescaled mean is `(a/b) • x`. -/
theorem correlation_block_rescale {n : ℕ} {a b : ℝ} (ha : |a| < 1) (hb : b ≠ 0)
    (x : Fin n → ℝ) :
    (blockGaussianLaw a (1 - a ^ 2).toNNReal x).map (blockRescale b hb) =
      blockGaussianLaw (a / b) ((1 - a ^ 2) / b ^ 2).toNNReal x := by
  have hasq : a ^ 2 < (1 : ℝ) ^ 2 := sq_lt_sq.mpr (by simpa using ha)
  have ha' : 0 ≤ 1 - a ^ 2 := by linarith
  rw [blockGaussianLaw_rescale a b hb, Real.toNNReal_div ha']

/-- Under the alternative, dividing by its correlation coefficient gives
the heat-kernel conditional law centered at the input. -/
theorem alternative_block_becomes_heat_kernel {n : ℕ} {b : ℝ} (hb : b ≠ 0)
    (hb₁ : |b| < 1) (x : Fin n → ℝ) :
    (blockGaussianLaw b (1 - b ^ 2).toNNReal x).map (blockRescale b hb) =
      blockGaussianLaw 1 ((1 - b ^ 2) / b ^ 2).toNNReal x := by
  rw [correlation_block_rescale hb₁ hb, div_self hb]

/-- A common invertible scaling of the observation preserves the decoder's
joint KL divergence with the message. -/
theorem klDiv_rescale_observation {n : ℕ} {M : Type*} [MeasurableSpace M]
    (P Q : Measure (M × (Fin n → ℝ))) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (b : ℝ) (hb : b ≠ 0) :
    klDiv (P.map (MeasurableEquiv.refl M |>.prodCongr (blockRescale b hb)))
      (Q.map (MeasurableEquiv.refl M |>.prodCongr (blockRescale b hb))) = klDiv P Q := by
  let e := (MeasurableEquiv.refl M).prodCongr (blockRescale (n := n) b hb)
  change klDiv (P.map e) (Q.map e) = klDiv P Q
  apply le_antisymm (klDiv_map_le P Q e.measurable)
  have h := klDiv_map_le (P.map e) (Q.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id, Measure.map_id] at h

run_cmd do
  for result in #[``blockGaussianLaw, ``gaussianBlockKernel, ``gaussianBlockKernel_apply,
      ``blockRescale, ``blockGaussianLaw_rescale,
      ``correlation_block_rescale, ``alternative_block_becomes_heat_kernel, ``klDiv_rescale_observation] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
