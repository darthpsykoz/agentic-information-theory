import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoMessageSignal
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalEnergy

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory
open scoped BigOperators

def mimoCleanReceiver {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K)
    (w : ∀ i, Fin (code.messages i)) : Fin n → Fin (mimoQuadratureCount N) → ℝ :=
  fun t => mimoOutputReal (∑ i, mimoChannelLinear H j i (code.encode i (w i) t))

def mimoCleanJoint {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) :
    Measure (Unit × (Fin n → Fin (mimoQuadratureCount N) → ℝ)) :=
  (mimoMessageProduct code).map (fun w => ((), mimoCleanReceiver code H j w))

instance mimoCleanJoint_probability {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) : IsProbabilityMeasure (mimoCleanJoint code H j) := by
  apply (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
  infer_instance

theorem mimoOutputReal_energy {N : ℕ} (x : Fin N → ℂ) :
    ∑ q, (mimoOutputReal x q)^2 = ∑ b, ‖x b‖^2 := by
  rw [← (Fintype.equivFin (Fin N × Bool)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Fintype.sum_bool, mimoOutputReal, Equiv.symm_apply_apply, Bool.false_eq_true, ↓reduceIte]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem mimoCleanJoint_moments {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (t : Fin n) (q : Fin (mimoQuadratureCount N)) :
    Integrable (fun z => (z.2 t q)^2) (mimoCleanJoint code H j) := by
  have hm : Measurable (fun z : Unit × (Fin n → Fin (mimoQuadratureCount N) → ℝ) => (z.2 t q)^2) := by fun_prop
  apply (integrable_map_measure hm.aestronglyMeasurable (measurable_of_countable _).aemeasurable).2
  exact Integrable.of_finite

def mimoReceiverGain {K M N : ℕ} (H : ConstantMimoChannel K M N) (j : Fin K) : ℝ :=
  (K : ℝ) * ∑ b : Fin N, ∑ p : Fin K × Fin M, ‖H (j,p.1,b,p.2)‖^2

theorem mimoReceiverGain_nonneg {K M N : ℕ} (H : ConstantMimoChannel K M N) (j : Fin K) :
    0 ≤ mimoReceiverGain H j := by unfold mimoReceiverGain; positivity

theorem mimoCleanReceiver_energy {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) (w : ∀ i, Fin (code.messages i))
    {P : ℝ} (hP : code.RespectsPower P) :
    (∑ t, ∑ q, (mimoCleanReceiver code H j w t q)^2) ≤
      (n : ℝ) * (mimoReceiverGain H j * P) := by
  let z (t : Fin n) (b : Fin N) :=
    ∑ p : Fin K × Fin M, H (j,p.1,b,p.2) * code.encode p.1 (w p.1) t p.2
  let A (b : Fin N) := ∑ p : Fin K × Fin M, ‖H (j,p.1,b,p.2)‖^2
  let X (t : Fin n) := ∑ p : Fin K × Fin M, ‖code.encode p.1 (w p.1) t p.2‖^2
  have hz (t : Fin n) (b : Fin N) : ‖z t b‖^2 ≤ A b * X t := by
    have h := norm_sum_le Finset.univ
      (fun p : Fin K × Fin M => H (j,p.1,b,p.2) * code.encode p.1 (w p.1) t p.2)
    simp only [norm_mul] at h
    calc
      _ ≤ (∑ p : Fin K × Fin M, ‖H (j,p.1,b,p.2)‖ * ‖code.encode p.1 (w p.1) t p.2‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hc (t : Fin n) : (∑ q, (mimoCleanReceiver code H j w t q)^2) = ∑ b, ‖z t b‖^2 := by
    rw [mimoCleanReceiver, mimoOutputReal_energy]
    congr 1
    funext b
    simp [z, mimoChannelLinear, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hX : ∑ t, X t ≤ (K : ℝ) * ((n : ℝ)*P) := by
    simp only [X,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (f := fun i : Fin K => ∑ t, ∑ a, ‖code.encode i (w i) t a‖^2)
        (g := fun _ => (n : ℝ)*P) (fun i _ => hP i (w i)))
  calc
    _ = ∑ t, ∑ b, ‖z t b‖^2 := by simp only [hc]
    _ ≤ ∑ t, ∑ b, A b * X t :=
      Finset.sum_le_sum (fun t _ => Finset.sum_le_sum (fun b _ => hz t b))
    _ = (∑ b, A b) * (∑ t, X t) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (∑ b, A b) * ((K : ℝ) * ((n : ℝ)*P)) :=
      mul_le_mul_of_nonneg_left hX (by dsimp [A]; positivity)
    _ = _ := by unfold mimoReceiverGain; dsimp [A]; ring

theorem mimoCleanJoint_energy {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) (j : Fin K) {P : ℝ} (hP : code.RespectsPower P) :
    (∫ z, ∑ t, ∑ q, (z.2 t q)^2 ∂mimoCleanJoint code H j) ≤
      (n : ℝ) * (mimoReceiverGain H j * P) := by
  have hm : Measurable (fun z : Unit × (Fin n → Fin (mimoQuadratureCount N) → ℝ) =>
      ∑ t, ∑ q, (z.2 t q)^2) := by fun_prop
  rw [mimoCleanJoint, integral_map (measurable_of_countable _).aemeasurable hm.aestronglyMeasurable]
  have hi : Integrable (fun w => ∑ t, ∑ q, (mimoCleanReceiver code H j w t q)^2)
      (mimoMessageProduct code) := Integrable.of_finite
  simpa using integral_mono hi (integrable_const _) (mimoCleanReceiver_energy code H j · hP)

open Lean in
run_cmd do
  for decl in #[``mimoCleanJoint_probability, ``mimoOutputReal_energy, ``mimoCleanJoint_moments, ``mimoReceiverGain_nonneg, ``mimoCleanReceiver_energy, ``mimoCleanJoint_energy] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
