import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeHighInput

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Filter
open scoped BigOperators Classical

/-- The finite product alphabet of u independent real/imaginary digit pairs. -/
def edgeHighAlphabet (α : Type) : ℕ → Type
  | 0 => PUnit
  | u+1 => edgeHighAlphabet α u × (α × α)

instance edgeHighAlphabet_fintype (α : Type) [Fintype α] (u : ℕ) : Fintype (edgeHighAlphabet α u) := by
  induction u with
  | zero => change Fintype PUnit; infer_instance
  | succ u ih => change Fintype (edgeHighAlphabet α u × (α × α)); letI := ih; infer_instance

instance edgeHighAlphabet_measurable (α : Type) [MeasurableSpace α] (u : ℕ) :
    MeasurableSpace (edgeHighAlphabet α u) := by
  induction u with
  | zero => change MeasurableSpace PUnit; infer_instance
  | succ u ih => change MeasurableSpace (edgeHighAlphabet α u × (α × α)); letI := ih; infer_instance

instance edgeHighAlphabet_singletons (α : Type) [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (u : ℕ) : MeasurableSingletonClass (edgeHighAlphabet α u) := by
  induction u with
  | zero => change MeasurableSingletonClass PUnit; infer_instance
  | succ u ih => change MeasurableSingletonClass (edgeHighAlphabet α u × (α × α)); letI := ih; infer_instance

/-- Independent alphabet letters, recursively grouped by complex coordinate. -/
def edgeHighAlphabetLaw {α : Type} [MeasurableSpace α] (p : Measure α) :
    ∀ u : ℕ, Measure (edgeHighAlphabet α u)
  | 0 => Measure.dirac PUnit.unit
  | u+1 => (edgeHighAlphabetLaw p u).prod (p.prod p)

instance edgeHighAlphabetLaw_prob {α : Type} [MeasurableSpace α] (p : Measure α)
    [IsProbabilityMeasure p] (u : ℕ) : IsProbabilityMeasure (edgeHighAlphabetLaw p u) := by
  induction u with
  | zero => change IsProbabilityMeasure (Measure.dirac PUnit.unit); infer_instance
  | succ u ih => change IsProbabilityMeasure ((edgeHighAlphabetLaw p u).prod (p.prod p)); letI := ih; infer_instance

/-- Each alphabet symbol lists exactly the scalar digit in each quadrature. -/
def edgeHighDigit {α : Type} (d : α → ℝ) : ∀ u : ℕ, edgeHighAlphabet α u → Fin (u*2) → ℝ
  | 0, _ => fun i => Fin.elim0 i
  | u+1, a => pairSignals (n := u) (m := 1)
      (edgeHighDigit d u a.1, Fin.append (fun _ : Fin 1 => d a.2.1) (fun _ : Fin 1 => d a.2.2))

/-- The actual high-coordinate law is a vector self-similar law over the
product alphabet, retaining each of the original scalar digit symbols. -/
theorem edgeHighLaw_digit {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nonempty α] (p : Measure α) [IsProbabilityMeasure p]
    (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (d : α → ℝ) (u : ℕ) :
    edgeHighLaw (digitLaw p ρ d) u =
      vectorDigitLaw (edgeHighAlphabetLaw p u) ρ (edgeHighDigit d u) := by
  haveI : IsProbabilityMeasure (digitLaw p ρ d) := by
    unfold digitLaw
    apply (Measure.isProbabilityMeasure_map_iff ?_).mpr inferInstance
    have hm := (vectorDigitSeries_measurable ρ hρ (fun a (_ : Fin 1) => d a))
    exact ((measurable_pi_apply (0 : Fin 1)).comp hm).aemeasurable
  induction u with
  | zero =>
    haveI : IsProbabilityMeasure (vectorDigitLaw (edgeHighAlphabetLaw p 0) ρ (edgeHighDigit d 0)) :=
      vectorDigitLaw_probability _ ρ hρ _
    have hsingle (x y : Fin (0*2) → ℝ) : x = y := by funext i; exact Fin.elim0 i
    ext s hs
    by_cases hn : s.Nonempty
    · have he : s = Set.univ := Set.eq_univ_of_forall (fun x =>
        (hsingle x hn.choose) ▸ hn.choose_spec)
      rw [he, measure_univ, measure_univ]
    · have he : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
      simp [he]
  | succ u ih =>
    change ((edgeHighLaw (digitLaw p ρ d) u).prod (edgeDigitPair (digitLaw p ρ d))).map
      (pairSignals (n := u) (m := 1)) = _
    rw [ih, edgeDigitPair_digit p ρ hρ d]
    let D := edgeHighDigit d u
    let E : (α × α) → Fin 2 → ℝ := fun a => Fin.append (fun _ : Fin 1 => d a.1) (fun _ : Fin 1 => d a.2)
    let R := edgePairReorder u
    have hR : Measurable R := R.continuous_of_finiteDimensional.measurable
    have hA : Measurable (fun z : (Fin (u*2) → ℝ) × (Fin 2 → ℝ) => Fin.append z.1 z.2) := by
      apply measurable_pi_iff.mpr
      intro i
      induction i using Fin.addCases with
      | left i => simp; fun_prop
      | right i => simp; fun_prop
    have hp : (pairSignals (n := u) (m := 1)) = R ∘ (fun z => Fin.append z.1 z.2) := by
      funext z
      exact (edgePairReorder_append u z.1 z.2).symm
    rw [hp, ← Measure.map_map hR hA, vectorDigitLaw_append, vectorDigitLaw_map_linear]
    congr 2
    funext a
    exact edgePairReorder_append u (D a.1) (E a.2)
    all_goals exact hρ

/-- Every real quadrature in an alphabet symbol is one of the original digits. -/
theorem edgeHighDigit_coord {α : Type} (d : α → ℝ) (u : ℕ)
    (a : edgeHighAlphabet α u) (k : Fin (u*2)) : ∃ b : α, edgeHighDigit d u a k = d b := by
  induction u with
  | zero => exact Fin.elim0 k
  | succ u ih =>
    obtain ⟨⟨i,q⟩,rfl⟩ := (finProdFinEquiv (m := u+1) (n := 2)).surjective k
    change ∃ b : α, projectionRealVector (Fin.append
      (projectionComplexVector (edgeHighDigit d u a.1))
      (projectionComplexVector (Fin.append (fun _ : Fin 1 => d a.2.1)
        (fun _ : Fin 1 => d a.2.2)))) (finProdFinEquiv (i,q)) = d b
    simp only [projectionRealVector, Equiv.symm_apply_apply]
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      fin_cases q
      · change ∃ b, edgeHighDigit d u a.1 (finProdFinEquiv (i,0)) = d b
        exact ih a.1 _
      · change ∃ b, edgeHighDigit d u a.1 (finProdFinEquiv (i,1)) = d b
        exact ih a.1 _
    | right i =>
      simp only [Fin.append_right]
      fin_cases i
      fin_cases q
      · exact ⟨a.2.1, by simp [projectionComplexVector]; rfl⟩
      · exact ⟨a.2.2, by simp [projectionComplexVector]; rfl⟩

/-- Both quadratures of every complex digit belong to the original finite alphabet. -/
theorem edgeHighDigit_complex_mem (A : Finset ℝ) (u : ℕ)
    (a : edgeHighAlphabet ↥A u) (i : Fin u) :
    (projectionComplexVector (edgeHighDigit (fun z : ↥A => (z : ℝ)) u a) i).re ∈ A ∧
    (projectionComplexVector (edgeHighDigit (fun z : ↥A => (z : ℝ)) u a) i).im ∈ A := by
  constructor
  · change edgeHighDigit (fun z : ↥A => (z : ℝ)) u a (finProdFinEquiv (i,0)) ∈ A
    obtain ⟨b,hb⟩ := edgeHighDigit_coord (fun z : ↥A => (z : ℝ)) u a _
    rw [hb]
    exact b.property
  · change edgeHighDigit (fun z : ↥A => (z : ℝ)) u a (finProdFinEquiv (i,1)) ∈ A
    obtain ⟨b,hb⟩ := edgeHighDigit_coord (fun z : ↥A => (z : ℝ)) u a _
    rw [hb]
    exact b.property

open Lean in
run_cmd do
  for decl in #[``edgeHighAlphabetLaw_prob, ``edgeHighLaw_digit, ``edgeHighDigit_coord, ``edgeHighDigit_complex_mem] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
