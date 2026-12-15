import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCleanEnergy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedBlockPast

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators

/-- Realifying the actual receiver output gives the clean channel output plus
its actual noise quadratures, pointwise. -/
theorem mimoReceiver_real_mean_noise {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K)
    (w : ∀ i, Fin (code.messages i)) (z : Fin n → TinNoiseIndex K N → ℝ) (t : Fin n) :
    mimoOutputReal (complexReceiveBlock j (fun a => coherentMean code w H a + z a.2.1 (a.1,a.2.2)) t) =
      mimoCleanReceiver code H j w t + mimoReceiverQuadratures j (z t) := by
  funext q
  let e := Fintype.equivFin (Fin N × Bool)
  obtain ⟨⟨b,r⟩,rfl⟩ := e.surjective q
  cases r <;>
    simp [mimoOutputReal, mimoReceiverQuadratures, complexReceiveBlock, coherentMean,
      mimoCleanReceiver, mimoChannelLinear, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      e, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Finset.sum_add_distrib]

/-- The real operational receiver marginal is the standard Gaussian smoothing
of the clean receiver signal law. -/
theorem mimoReceiver_real_law_eq_smoothed {K M N n : ℕ}
    (code : ConstantMimoCode K M N n) (H : ConstantMimoChannel K M N) (j : Fin K) :
    ((mimoMessageObservation code H j).snd).map (fun y t => mimoOutputReal (y t)) =
      (smoothedBlockJoint (mimoCleanJoint code H j) (1/2)).snd := by
  let W := ∀ i, Fin (code.messages i)
  let Z := Fin n → TinNoiseIndex K N → ℝ
  let Q : Measure (Fin n → Fin (mimoQuadratureCount N) → ℝ) :=
    Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 (1/2)
  let a : W → Unit × (Fin n → Fin (mimoQuadratureCount N) → ℝ) := fun w => ((),mimoCleanReceiver code H j w)
  let b : Z → Fin n → Fin (mimoQuadratureCount N) → ℝ := fun z t => mimoReceiverQuadratures j (z t)
  have ha : Measurable a := measurable_of_finite _
  have hb : Measurable b := by unfold b mimoReceiverQuadratures; fun_prop
  have hb_law : (Measure.pi fun _ : Fin n => tinNoiseLaw K N).map b = Q :=
    mimoReceiverQuadratures_block_law j
  have hp := Measure.map_prod_map (mimoMessageProduct code) (Measure.pi fun _ : Fin n => tinNoiseLaw K N) ha hb
  rw [hb_law] at hp
  unfold Measure.snd
  rw [mimoMessageObservation_eq_product_noise, Measure.map_map (by unfold mimoOutputReal; fun_prop) measurable_snd,
    Measure.map_map (by unfold mimoOutputReal; fun_prop) (by unfold complexReceiveBlock coherentMean; fun_prop)]
  unfold smoothedBlockJoint mimoCleanJoint
  rw [Measure.map_map measurable_snd (by fun_prop)]
  change _ = ( (mimoMessageProduct code).map a |>.prod Q).map (fun z => z.1.2 + z.2)
  rw [hp, Measure.map_map (by fun_prop) (ha.prodMap hb)]
  congr 1
  funext z
  funext t
  exact mimoReceiver_real_mean_noise code H j z.1 z.2 t

open Lean in
run_cmd do
  for decl in #[``mimoReceiver_real_mean_noise, ``mimoReceiver_real_law_eq_smoothed] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
