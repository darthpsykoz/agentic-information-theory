import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoOperationalNoise
import Mathlib.Probability.Distributions.Uniform

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal BigOperators

/-- The independent uniform law of all messages. -/
def mimoMessageProduct {K M N n : ℕ} (code : ConstantMimoCode K M N n) :
    Measure (∀ i, Fin (code.messages i)) :=
  Measure.pi fun i => Measure.uniformOfFinset (Finset.univ : Finset (Fin (code.messages i)))

instance mimoUniformMessage_probability {K M N n : ℕ} (code : ConstantMimoCode K M N n) (i : Fin K) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin (code.messages i)))) := by
  letI : Nonempty (Fin (code.messages i)) := ⟨⟨0, code.messages_pos i⟩⟩
  constructor
  rw [Measure.uniformOfFinset_apply]
  simp only [Finset.filter_true_of_mem, mem_univ, Finset.filter_const, Finset.card_univ, Fintype.card_fin]
  simpa using ENNReal.div_self (by exact_mod_cast (Nat.ne_of_gt (code.messages_pos i))) (ENNReal.natCast_ne_top _)

instance mimoMessageProduct_probability {K M N n : ℕ} (code : ConstantMimoCode K M N n) :
    IsProbabilityMeasure (mimoMessageProduct code) := by
  unfold mimoMessageProduct
  infer_instance

/-- The product of independent uniform user messages is uniform on the entire
message tuple, exactly matching the operational Fano law. -/
theorem mimoMessageProduct_eq_uniform {K M N n : ℕ} (code : ConstantMimoCode K M N n) :
    mimoMessageProduct code = Measure.uniformOfFinset (Finset.univ : Finset (∀ i, Fin (code.messages i))) := by
  classical
  letI : ∀ i, Nonempty (Fin (code.messages i)) := fun i => ⟨⟨0,code.messages_pos i⟩⟩
  apply Measure.ext_of_singleton
  intro w
  unfold mimoMessageProduct
  rw [← Set.univ_pi_singleton w, Measure.pi_pi, Set.univ_pi_singleton]
  simp only [Measure.uniformOfFinset_apply_singleton, Finset.mem_univ, if_true,
    Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
  symm
  apply ENNReal.prod_inv_distrib
  intro i hi j hj hij
  exact Or.inr (ENNReal.natCast_ne_top _)

/-- A designated message is independent of the tuple of all other messages. -/
theorem mimoMessageProduct_split {K M N n : ℕ} (code : ConstantMimoCode K M N n) (j : Fin K) :
    (mimoMessageProduct code).map (fun w => (fun i : {i : Fin K // i ≠ j} => w i, w j)) =
      (Measure.pi (fun i : {i : Fin K // i ≠ j} =>
        Measure.uniformOfFinset (Finset.univ : Finset (Fin (code.messages i))))).prod
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin (code.messages j)))) := by
  let α : Fin K → Type := fun i => Fin (code.messages i)
  let G : ∀ i, Measure (α i) := fun i => Measure.uniformOfFinset Finset.univ
  let e := MeasurableEquiv.piEquivPiSubtypeProd α (fun i => i ≠ j)
  let z : {i : Fin K // ¬ i ≠ j} := ⟨j,by simp⟩
  let f : (∀ i : {i : Fin K // ¬ i ≠ j}, α i) → α j := fun w => w z
  have hf : Measurable f := measurable_pi_apply z
  have hprod : (Measure.pi (fun i : {i : Fin K // ¬ i ≠ j} => G i)).map f = G j := by
    rw [Measure.pi_map_eval]
    simp
    rfl
  have he := measurePreserving_piEquivPiSubtypeProd G (fun i => i ≠ j)
  have heq : (fun x : ∀ i, α i => (fun i : {i : Fin K // i ≠ j} => x i, x j)) =
      Prod.map id f ∘ e := by rfl
  change (Measure.pi G).map _ = _
  rw [heq, ← Measure.map_map (measurable_id.prodMap hf) e.measurable, he.map_eq,
    ← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id, hprod]

open Lean in
run_cmd do
  for decl in #[``mimoUniformMessage_probability, ``mimoMessageProduct_probability,
      ``mimoMessageProduct_eq_uniform, ``mimoMessageProduct_split] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
