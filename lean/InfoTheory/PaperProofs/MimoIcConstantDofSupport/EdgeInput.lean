import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PairInformation
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UniformSignals

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory Filter
open scoped BigOperators ENNReal

/-- Scalar law embedded in a one-dimensional real coordinate space. -/
def edgeScalarVectorLaw (ν : Measure ℝ) : Measure (Fin 1 → ℝ) :=
  ν.map (fun x (_ : Fin 1) => x)

instance edgeScalarVectorLaw_prob (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (edgeScalarVectorLaw ν) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private theorem continuous_scalarAppend : Continuous
    (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => Fin.append p.1 p.2) := by
  apply continuous_pi
  intro i
  induction i using Fin.addCases with
  | left i => simp; fun_prop
  | right i => simp; fun_prop

private theorem scalarAppend_distance (p q : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    realCoordinateDistance (Fin.append p.1 p.2) (Fin.append q.1 q.2) ^ 2 =
      realCoordinateDistance p.1 q.1 ^ 2 + realCoordinateDistance p.2 q.2 ^ 2 := by
  simp only [realCoordinateDistance, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [Real.sq_sqrt (by positivity)]

/-- One independent scalar draw for each of the two complex quadratures. -/
def edgeDigitPair (ν : Measure ℝ) : Measure (Fin 2 → ℝ) :=
  ((edgeScalarVectorLaw ν).prod (edgeScalarVectorLaw ν)).map (fun p => Fin.append p.1 p.2)

instance edgeDigitPair_prob (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (edgeDigitPair ν) :=
  (Measure.isProbabilityMeasure_map_iff continuous_scalarAppend.measurable.aemeasurable).mpr inferInstance

theorem edgeDigitPair_compact (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) : IsCompact (edgeDigitPair ν).support := by
  have hs : IsCompact (edgeScalarVectorLaw ν).support :=
    compact_map_signal hν ν.support_mem_ae (by fun_prop)
  exact compact_map_signal (hs.prod hs)
    (by filter_upwards [Measure.quasiMeasurePreserving_fst.ae (edgeScalarVectorLaw ν).support_mem_ae,
      Measure.quasiMeasurePreserving_snd.ae (edgeScalarVectorLaw ν).support_mem_ae] with p hp hq
        exact ⟨hp,hq⟩) continuous_scalarAppend

theorem edgeDigitPair_exact (ν : Measure ℝ) [IsProbabilityMeasure ν] {t : ℝ}
    (ht : IsExactDimensional (edgeScalarVectorLaw ν) t) :
    IsExactDimensional (edgeDigitPair ν) (2*t) := by
  have h := exact_dimension_pair (edgeScalarVectorLaw ν) (edgeScalarVectorLaw ν)
    (fun p => Fin.append p.1 p.2) continuous_scalarAppend scalarAppend_distance ht ht
  have he : t+t = 2*t := by ring
  rw [← he]
  exact h

/-- A uniform complex cube followed by independent pairs of scalar draws,
with each pair ordered as real and imaginary coordinates. -/
def edgeInput (ν : Measure ℝ) (a : ℕ) : ∀ u : ℕ, Measure (Fin ((a+u)*2) → ℝ)
  | 0 => by simpa using uniformCube (a*2)
  | u+1 => by
      exact ((edgeInput ν a u).prod (edgeDigitPair ν)).map
        (pairSignals (n := a+u) (m := 1))

/-- The base law is the uniform real cube. -/
theorem edgeInput_zero (ν : Measure ℝ) (a : ℕ) : edgeInput ν a 0 = uniformCube (a*2) := by
  rfl

/-- Each step adjoins an independent pair of scalar draws, with `pairSignals`
placing the new pair after the existing complex coordinates. -/
theorem edgeInput_succ (ν : Measure ℝ) (a u : ℕ) :
    edgeInput ν a (u+1) = ((edgeInput ν a u).prod (edgeDigitPair ν)).map
      (pairSignals (n := a+u) (m := 1)) := by
  rfl

instance edgeInput_prob (ν : Measure ℝ) [IsProbabilityMeasure ν] (a u : ℕ) :
    IsProbabilityMeasure (edgeInput ν a u) := by
  induction u with
  | zero => simpa [edgeInput] using (inferInstance : IsProbabilityMeasure (uniformCube (a*2)))
  | succ u ih =>
    haveI := ih
    simpa [edgeInput] using
      ((Measure.isProbabilityMeasure_map_iff
        (continuous_pairSignals (n := a+u) (m := 1)).measurable.aemeasurable).mpr
        (inferInstance : IsProbabilityMeasure ((edgeInput ν a u).prod (edgeDigitPair ν))))

theorem edgeInput_compact (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) (a u : ℕ) : IsCompact (edgeInput ν a u).support := by
  induction u with
  | zero => simpa [edgeInput] using uniformCube_compact_support (a*2)
  | succ u ih =>
    have hp := edgeDigitPair_compact ν hν
    have h := compact_map_signal (ih.prod hp)
      (by filter_upwards [Measure.quasiMeasurePreserving_fst.ae (edgeInput ν a u).support_mem_ae,
        Measure.quasiMeasurePreserving_snd.ae (edgeDigitPair ν).support_mem_ae] with p hp hq
          exact ⟨hp,hq⟩) (continuous_pairSignals (n := a+u) (m := 1))
    simpa [edgeInput] using h

theorem edgeInput_exact (ν : Measure ℝ) [IsProbabilityMeasure ν] {t : ℝ}
    (ht : IsExactDimensional (edgeScalarVectorLaw ν) t) (a u : ℕ) :
    IsExactDimensional (edgeInput ν a u) (2*(a : ℝ) + 2*(u : ℝ)*t) := by
  induction u with
  | zero =>
    simpa [edgeInput, Nat.cast_mul, mul_comm] using uniformCube_exact (a*2)
  | succ u ih =>
    have h := exact_dimension_pair (edgeInput ν a u) (edgeDigitPair ν)
      (pairSignals (n := a+u) (m := 1)) (continuous_pairSignals (n := a+u) (m := 1))
      (pairSignals_distance (n := a+u) (m := 1)) ih (edgeDigitPair_exact ν ht)
    convert h using 1
    · simp [edgeInput, Nat.add_assoc]
    · push_cast
      ring

open Lean in
run_cmd do
  for decl in #[``edgeScalarVectorLaw_prob, ``edgeDigitPair_prob, ``edgeDigitPair_compact,
      ``edgeDigitPair_exact, ``edgeInput_zero, ``edgeInput_succ, ``edgeInput_prob, ``edgeInput_compact, ``edgeInput_exact] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
