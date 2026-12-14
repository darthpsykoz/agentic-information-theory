import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.DeletionComparison
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Bernoulli

/-! Conditional laws of deletion scores for one fixed defective support. -/

open Finset MeasureTheory Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

noncomputable section

variable {Item Test : Type*} [Fintype Item] [DecidableEq Item]
  [Fintype Test] [DecidableEq Test]

private theorem grouped_independent_product {Ω ι κ : Type*} [MeasurableSpace Ω]
    {J : κ → Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → Bool} (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (a : (Σ j, J j) → ι) (ha : Function.Injective a) :
    let G (j : κ) (ω : Ω) (r : J j) := X (a ⟨j, r⟩) ω
    iIndepFun G P ∧ ∀ j, P.map (G j) = infinitePi (fun r => P.map (X (a ⟨j, r⟩))) := by
  intro G
  let q (j : κ) (r : J j) := P.map (X (a ⟨j, r⟩))
  have hprob (j : κ) (r : J j) : IsProbabilityMeasure (q j r) :=
    (Measure.isProbabilityMeasure_map_iff (hX _).aemeasurable).mpr inferInstance
  let e := MeasurableEquiv.piCurry (fun (j : κ) (_ : J j) => Bool)
  have hflat : P.map (fun ω s => X (a s) ω) = infinitePi (fun s => q s.1 s.2) :=
    (hInd.precomp ha).map_fun_eq_infinitePi_map (fun s => hX (a s))
  have hgroup : P.map (fun ω j => G j ω) = infinitePi (fun j => infinitePi (q j)) := by
    have hf : Measurable (fun ω (s : Σ j, J j) => X (a s) ω) := measurable_pi_iff.mpr fun s => hX _
    have heq : e ∘ (fun ω (s : Σ j, J j) => X (a s) ω) = fun ω j => G j ω := rfl
    rw [← heq, ← Measure.map_map e.measurable hf, hflat]
    exact infinitePi_map_piCurry q
  have hG (j : κ) : Measurable (G j) := measurable_pi_iff.mpr fun r => hX _
  have hmarg (j : κ) : P.map (G j) = infinitePi (q j) := by
    have heq : G j = (fun x : (i : κ) → J i → Bool => x j) ∘ (fun ω i => G i ω) := rfl
    rw [heq, ← Measure.map_map (measurable_pi_apply j) (measurable_pi_iff.mpr hG),
      hgroup, infinitePi_map_eval]
  refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map hG).mpr ?_, hmarg⟩
  simpa only [hmarg] using hgroup

/-- The product-law receiver bits for a fixed defective support. -/
def conditionalTestLaw (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (pool : Test → Finset Item) (S : Finset Item) (j : Test) : Measure Bool :=
  let z := decide (pool j ∩ S).Nonempty
  bernoulliMeasure z (!z) ⟨1 - p, sub_nonneg.mpr hp1, by linarith⟩

private instance conditionalTestLaw_probability (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (pool : Test → Finset Item) (S : Finset Item) (j : Test) :
    IsProbabilityMeasure (conditionalTestLaw p hp hp1 pool S j) := by
  unfold conditionalTestLaw
  infer_instance

private theorem conditionalTestLaw_real_singleton (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (pool : Test → Finset Item) (S : Finset Item) (j : Test) (y : Bool) :
    (conditionalTestLaw p hp hp1 pool S j).real {y} = noisyRowMass p (pool j) S y := by
  classical
  unfold conditionalTestLaw noisyRowMass
  rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  cases hb : decide (pool j ∩ S).Nonempty <;> cases y <;>
    simp [hb, unitInterval.symm] <;> ring

/-- The conditional product measure used for independence gives exactly
the finite observation probabilities used in the deletion comparison. -/
theorem modifiedObservationMass_eq_real_probability (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (H S : Finset Item) (pool : Test → Finset Item) (o : Finset Item × (Test → Bool)) :
    ((infinitePi (conditionalTestLaw p hp hp1 pool S)).map
      (fun y => (S ∩ H, y))).real {o} = modifiedObservationMass p H pool S o := by
  classical
  rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  by_cases ho : o.1 = S ∩ H
  · have he : (fun y : Test → Bool => (S ∩ H, y)) ⁻¹' {o} = {o.2} := by
      ext y
      simp [Prod.ext_iff, ho]
    rw [he, infinitePi_eq_pi, Measure.pi_singleton, ENNReal.toReal_prod, modifiedObservationMass,
      if_pos ho]
    exact Finset.prod_congr rfl fun j _ => conditionalTestLaw_real_singleton p hp hp1 pool S j (o.2 j)
  · have he : (fun y : Test → Bool => (S ∩ H, y)) ⁻¹' {o} = ∅ := by
      ext y
      simp [Prod.ext_iff, Ne.symm ho]
    rw [he, measure_empty, ENNReal.toReal_zero, modifiedObservationMass, if_neg ho]

/-- For a fixed support, the deletion scores are mutually independent.
Each score has exactly the law of a sum of one independent signed
log-likelihood step per unique-defective test. -/
theorem deletionLogLikelihood_independent
    (H S : Finset Item) (pool : Test → Finset Item) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    let P := infinitePi (conditionalTestLaw p hp.le hp1.le pool S)
    let score (i : ↥(S \ H)) (y : Test → Bool) := deletionLogLikelihood p H pool S i (S ∩ H, y)
    let b := bernoulliMeasure true false ⟨1 - p, sub_nonneg.mpr hp1.le, by linarith⟩
    iIndepFun score P ∧ ∀ i, P.map (score i) =
      (infinitePi (fun _ : ↥(uniqueDefectiveTests pool S i) => b)).map
        (fun y => ∑ j, if y j then logLikelihoodStep p else -logLikelihoodStep p) := by
  intro P score b
  let I := ↥(S \ H)
  let J (i : I) := ↥(uniqueDefectiveTests pool S i)
  let a (idx : Σ i, J i) : Test := idx.2.val
  have ha : Function.Injective a := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hj
    change j.val = j'.val at hj
    have hi : i = i' := by
      apply Subtype.ext
      by_contra h
      have hj'' : j.val ∈ uniqueDefectiveTests pool S i' := by
        rw [hj]
        exact j'.property
      exact Finset.disjoint_left.mp (uniqueDefectiveTests_disjoint pool S h) j.property hj''
    subst i'
    exact congrArg (Sigma.mk i) (Subtype.ext hj)
  let X (j : Test) (y : Test → Bool) := y j
  have hX (j : Test) : Measurable (X j) := measurable_pi_apply j
  have hInd : iIndepFun X P := by
    change iIndepFun (fun j y => y j) (infinitePi _)
    exact iIndepFun_infinitePi (fun j => (measurable_id : Measurable (id : Bool → Bool)))
  obtain ⟨hG, hmarg⟩ := grouped_independent_product hX hInd a ha
  let G (i : I) (y : Test → Bool) (j : J i) := X j y
  let total (i : I) (y : J i → Bool) :=
    ∑ j, if y j then logLikelihoodStep p else -logLikelihoodStep p
  have heq (i : I) : score i = total i ∘ G i := by
    funext y
    rw [show score i y = deletionLogLikelihood p H pool S i (S ∩ H, y) from rfl,
      deletionLogLikelihood_eq_uniqueSum hp hp1 H S pool (Finset.mem_sdiff.mp i.property).2 _ rfl]
    rw [← Finset.sum_attach]
    rfl
  have htotal (i : I) : Measurable (total i) := measurable_of_countable _
  refine ⟨?_, fun i => ?_⟩
  · rw [show score = fun i => total i ∘ G i from funext heq]
    exact hG.comp total htotal
  · rw [heq, ← Measure.map_map (htotal i) (measurable_pi_iff.mpr fun j => hX j), hmarg]
    apply congrArg (fun μ : Measure (J i → Bool) => μ.map (total i))
    apply congrArg (fun ν : J i → Measure Bool => infinitePi ν)
    funext j
    have hj := (Finset.mem_filter.mp j.property).2
    have hpos : (pool j ∩ S).Nonempty := by simp [hj]
    change P.map (fun y => y j) = b
    rw [show P = infinitePi (conditionalTestLaw p hp.le hp1.le pool S) from rfl, infinitePi_map_eval]
    simp [conditionalTestLaw, hpos, b]

end
end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
