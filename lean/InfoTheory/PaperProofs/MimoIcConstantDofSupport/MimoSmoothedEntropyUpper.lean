import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCleanEnergy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedBlockEntropyUpper

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

/-- The Gaussian-smoothed clean receiver block has the desired power
scaling, with a constant depending only on the receiver and the channel. -/
theorem mimoSmoothedReceiver_entropy_upper {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) {P : ℝ} (hP : 1 ≤ P)
    (hcode : code.RespectsPower P) :
    canonicalDensityEntropy (Measure.pi (fun _ : Fin n =>
      (volume : Measure (Fin (mimoQuadratureCount N) → ℝ))))
      (smoothedBlockJoint (mimoCleanJoint code H j) (1/2)).snd ≤
    (n : ℝ) * ((N : ℝ) * Real.log P + (N : ℝ) * Real.log (2*Real.pi) +
      mimoReceiverGain H j + (mimoQuadratureCount N : ℝ)/2) := by
  let R := mimoCleanJoint code H j
  let S := smoothedBlockJoint R (1/2)
  let r := mimoQuadratureCount N
  have hv : (1/2 : ℝ≥0) ≠ 0 := by norm_num
  obtain ⟨g,hg,hg0,hgb,hμ⟩ := smoothedBlock_marginal_real_density R (1/2) hv
  let ceiling := gaussianDensityCeiling (n*r) (1/2)
  have hceiling : 0 < ceiling := gaussianDensityCeiling_pos (n*r) (1/2) hv
  have hm (t : Fin n) (i : Fin r) : Integrable (fun x => (x t i)^2) S.snd := by
    apply (integrable_map_measure (show AEStronglyMeasurable (fun x : Fin n → Fin r → ℝ => (x t i)^2) _ from
      (show Measurable (fun x : Fin n → Fin r → ℝ => (x t i)^2) by fun_prop).aestronglyMeasurable)
      measurable_snd.aemeasurable).mpr
    exact smoothedBlock_coordinate_sq R (1/2) t i (mimoCleanJoint_moments code H j t i)
  have hf : Measurable (fun x : Fin n → Fin r → ℝ => ∑ t : Fin n, ∑ i : Fin r, (x t i)^2) := by fun_prop
  have henergy : (∫ x, ∑ t : Fin n, ∑ i : Fin r, (x t i)^2 ∂S.snd) ≤
      (2*mimoReceiverGain H j + r)*(n : ℝ)*P := by
    rw [Measure.snd, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
    have hh := smoothedBlock_energy_le R (1/2) (mimoReceiverGain H j * P)
      (mimoCleanJoint_moments code H j) (mimoCleanJoint_energy code H j hcode)
    have hn : (0 : ℝ) ≤ n := by positivity
    have hr : (0 : ℝ) ≤ r := by positivity
    have hcard : (r : ℝ) = (N : ℝ) * 2 := by dsimp [r,mimoQuadratureCount]; simp
    rw [hcard] at hr ⊢
    norm_num at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hP) (mul_nonneg hn hr)]
  have hh := block_scaled_gaussian_entropy S.snd g hg hg0 ceiling hceiling hgb hμ
    P (2*mimoReceiverGain H j + r) hP (by have := mimoReceiverGain_nonneg H j; positivity) hm henergy
  have hr : (r : ℝ) = 2 * (N : ℝ) := by
    dsimp [r,mimoQuadratureCount]
    simp [mul_comm]
  rw [hr] at hh ⊢
  convert hh using 1 <;> ring

open Lean in
run_cmd do
  for decl in #[``mimoSmoothedReceiver_entropy_upper] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
