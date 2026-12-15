import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeInput
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.VectorDigitFamily
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DigitSeparation

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Filter
open scoped BigOperators Classical

/-- Select the last u complex coordinates, retaining real/imaginary ordering. -/
def edgeHighCoordinates (a u : ℕ) (x : Fin ((a+u)*2) → ℝ) : Fin (u*2) → ℝ :=
  projectionRealVector (fun i : Fin u => projectionComplexVector x (Fin.natAdd a i))

private theorem complex_real_inverse {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    projectionComplexVector (projectionRealVector x) i = x i := by
  apply Complex.ext
  · change projectionRealVector x (finProdFinEquiv (i,0)) = (x i).re
    simp [projectionRealVector]
  · change projectionRealVector x (finProdFinEquiv (i,1)) = (x i).im
    simp [projectionRealVector]

/-- The selector uses the repository's real/imaginary coordinate indexing. -/
theorem edgeHighCoordinates_index (a u : ℕ) (x : Fin ((a+u)*2) → ℝ)
    (i : Fin u) (q : Fin 2) :
    edgeHighCoordinates a u x (finProdFinEquiv (i,q)) =
      x (finProdFinEquiv (Fin.natAdd a i,q)) := by
  fin_cases q <;> simp [edgeHighCoordinates, projectionRealVector, projectionComplexVector] <;> rfl

theorem edgeHighCoordinates_continuous (a u : ℕ) : Continuous (edgeHighCoordinates a u) := by
  apply continuous_pi
  intro j
  obtain ⟨⟨i,q⟩,rfl⟩ := (finProdFinEquiv (m := u) (n := 2)).surjective j
  simp_rw [edgeHighCoordinates_index]
  fun_prop

/-- The high-coordinate selection commutes with adjoining a complex pair. -/
theorem edgeHighCoordinates_pair (a u : ℕ)
    (x : Fin ((a+u)*2) → ℝ) (z : Fin (1*2) → ℝ) :
    edgeHighCoordinates a (u+1) (pairSignals (n := a+u) (m := 1) (x,z)) =
      pairSignals (n := u) (m := 1) (edgeHighCoordinates a u x,z) := by
  unfold edgeHighCoordinates pairSignals
  apply congrArg projectionRealVector
  funext i
  rw [complex_real_inverse]
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left, complex_real_inverse]
    have he : Fin.natAdd a (Fin.castAdd 1 i) = Fin.castAdd 1 (Fin.natAdd a i) := by
      apply Fin.ext
      simp
    rw [he, Fin.append_left]
  | right i =>
    simp only [Fin.append_right]
    have he : Fin.natAdd a (Fin.natAdd u i) = Fin.natAdd (a+u) i := by
      apply Fin.ext
      simp [Nat.add_assoc]
    rw [he, Fin.append_right]

/-- Independent scalar digit pairs without the initial uniform block. -/
def edgeHighLaw (ν : Measure ℝ) : ∀ u : ℕ, Measure (Fin (u*2) → ℝ)
  | 0 => uniformCube 0
  | u+1 => ((edgeHighLaw ν u).prod (edgeDigitPair ν)).map (pairSignals (n := u) (m := 1))

instance edgeHighLaw_prob (ν : Measure ℝ) [IsProbabilityMeasure ν] (u : ℕ) :
    IsProbabilityMeasure (edgeHighLaw ν u) := by
  induction u with
  | zero => exact uniformCube_probability 0
  | succ u ih =>
    haveI := ih
    exact (Measure.isProbabilityMeasure_map_iff
      (continuous_pairSignals (n := u) (m := 1)).measurable.aemeasurable).mpr inferInstance

/-- Discarding the uniform coordinates leaves exactly the independent
sequence of scalar-digit quadrature pairs. -/
theorem edgeHighCoordinates_law (ν : Measure ℝ) [IsProbabilityMeasure ν] (a u : ℕ) :
    (edgeInput ν a u).map (edgeHighCoordinates a u) = edgeHighLaw ν u := by
  induction u with
  | zero =>
    haveI : IsProbabilityMeasure ((edgeInput ν a 0).map (edgeHighCoordinates a 0)) :=
      (Measure.isProbabilityMeasure_map_iff (edgeHighCoordinates_continuous a 0).measurable.aemeasurable).mpr inferInstance
    have hsingle (x y : Fin (0*2) → ℝ) : x = y := by
      funext i
      exact Fin.elim0 i
    ext s hs
    by_cases hn : s.Nonempty
    · have he : s = Set.univ := Set.eq_univ_of_forall (fun x =>
        (hsingle x hn.choose) ▸ hn.choose_spec)
      rw [he, measure_univ, measure_univ]
    · have he : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
      simp [he]
  | succ u ih =>
    haveI : IsProbabilityMeasure (edgeDigitPair ν) := edgeDigitPair_prob ν
    rw [edgeInput_succ, Measure.map_map (edgeHighCoordinates_continuous a (u+1)).measurable
      (continuous_pairSignals (n := a+u) (m := 1)).measurable]
    change _ = ((edgeHighLaw ν u).prod (edgeDigitPair ν)).map (pairSignals (n := u) (m := 1))
    have hfun : edgeHighCoordinates a (u+1) ∘ (pairSignals (n := a+u) (m := 1)) =
        (pairSignals (n := u) (m := 1)) ∘ Prod.map (edgeHighCoordinates a u) id := by
      funext w
      exact edgeHighCoordinates_pair a u w.1 w.2
    rw [hfun, ← Measure.map_map (continuous_pairSignals (n := u) (m := 1)).measurable
      ((edgeHighCoordinates_continuous a u).measurable.prodMap measurable_id),
      ← Measure.map_prod_map _ _ (edgeHighCoordinates_continuous a u).measurable measurable_id,
      Measure.map_id, ih]

/-- The scalar digit law, embedded in one coordinate, is the corresponding
one-dimensional vector digit law. -/
theorem edgeScalarVectorLaw_digit {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nonempty α] (p : Measure α) [IsProbabilityMeasure p]
    (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (d : α → ℝ) :
    edgeScalarVectorLaw (digitLaw p ρ d) = vectorDigitLaw p ρ (fun a (_ : Fin 1) => d a) := by
  have hm : Measurable (fun w : ℕ → α => ∑' k, ρ^k*d (w k)) := by
    have h := (vectorDigitSeries_measurable ρ hρ (fun a (_ : Fin 1) => d a))
    exact (measurable_pi_apply (0 : Fin 1)).comp h
  unfold edgeScalarVectorLaw digitLaw vectorDigitLaw
  rw [Measure.map_map (by fun_prop) hm]
  apply Measure.map_congr
  exact Filter.Eventually.of_forall (fun w => by funext i; fin_cases i; rfl)

/-- One complex digit pair is the vector digit law of the product alphabet. -/
theorem edgeDigitPair_digit {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nonempty α] (p : Measure α) [IsProbabilityMeasure p]
    (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (d : α → ℝ) :
    edgeDigitPair (digitLaw p ρ d) = vectorDigitLaw (p.prod p) ρ
      (fun a => Fin.append (fun _ : Fin 1 => d a.1) (fun _ : Fin 1 => d a.2)) := by
  unfold edgeDigitPair
  rw [edgeScalarVectorLaw_digit p ρ hρ d]
  exact vectorDigitLaw_append p p ρ hρ _ _

/-- Reindex the concatenated real coordinates into complex-coordinate order. -/
def edgePairReindex (u : ℕ) (k : Fin ((u+1)*2)) : Fin (u*2+2) :=
  let ik := (finProdFinEquiv (m := u+1) (n := 2)).symm k
  Fin.addCases (fun i : Fin u => Fin.castAdd 2 (finProdFinEquiv (i,ik.2)))
    (fun i : Fin 1 => Fin.natAdd (u*2) (finProdFinEquiv (i,ik.2))) ik.1

/-- The reorder map is real linear. -/
def edgePairReorder (u : ℕ) : (Fin (u*2+2) → ℝ) →ₗ[ℝ] (Fin ((u+1)*2) → ℝ) where
  toFun x k := x (edgePairReindex u k)
  map_add' x y := by funext k; rfl
  map_smul' c x := by funext k; rfl

theorem edgePairReorder_append (u : ℕ) (x : Fin (u*2) → ℝ) (z : Fin 2 → ℝ) :
    edgePairReorder u (Fin.append x z) = pairSignals (n := u) (m := 1) (x,z) := by
  funext k
  obtain ⟨⟨i,q⟩,rfl⟩ := (finProdFinEquiv (m := u+1) (n := 2)).surjective k
  change Fin.append x z (edgePairReindex u (finProdFinEquiv (i,q))) =
    projectionRealVector (Fin.append (projectionComplexVector x) (projectionComplexVector z))
      (finProdFinEquiv (i,q))
  simp only [edgePairReindex, projectionRealVector, Equiv.symm_apply_apply]
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.addCases_left, Fin.append_left]
    fin_cases q <;> simp [projectionComplexVector] <;> rfl
  | right i =>
    simp only [Fin.addCases_right, Fin.append_right]
    fin_cases q <;> simp [projectionComplexVector] <;> rfl

open Lean in
run_cmd do
  for decl in #[``edgeHighCoordinates_index, ``edgeHighCoordinates_continuous, ``edgeHighCoordinates_pair, ``edgeHighLaw_prob, ``edgeHighCoordinates_law, ``edgeScalarVectorLaw_digit, ``edgeDigitPair_digit, ``edgePairReorder_append] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
