import Mathlib.Probability.Independence.Basic

/-! Selection of the transmitted and competing symbols from independent
random codebooks in Lemma 9. Each time uses a fresh draw of this array. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory

variable {X ι κ : Type} [MeasurableSpace X] [Fintype ι] [Fintype κ]

theorem independent_select (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (a : κ → ι) (ha : Function.Injective a) :
    MeasurePreserving (fun b : ι → X => fun i => b (a i)) (Measure.pi μ)
      (Measure.pi fun i => μ (a i)) := by
  have h : iIndepFun (fun i (b : ι → X) => b i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨by fun_prop, ?_⟩
  have hm := (h.precomp ha).map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (a i)).aemeasurable)
  exact hm.trans (congrArg Measure.pi (funext fun i => (measurePreserving_eval μ (a i)).map_eq))


theorem independent_select_extra (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (a : κ → ι) (ha : Function.Injective a) (u : ι) (hu : ∀ i, u ≠ a i) :
    MeasurePreserving (fun b : ι → X => (b u, fun i => b (a i))) (Measure.pi μ)
      ((μ u).prod (Measure.pi fun i => μ (a i))) := by
  let e : Unit ⊕ κ → ι := Sum.elim (fun _ => u) a
  have he : Function.Injective e := by
    rintro (x|x) (y|y) h
    · simp
    · exact (hu y h).elim
    · exact (hu x h.symm).elim
    · exact congrArg Sum.inr (ha h)
  have hs := (measurePreserving_sumPiEquivProdPi (X := fun _ : Unit ⊕ κ => X)
    (fun i => μ (e i))).comp (independent_select μ e he)
  exact ((measurePreserving_eval (fun _ : Unit => μ u) ()).prod
    (MeasurePreserving.id (Measure.pi fun i => μ (a i)))).comp hs


variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]

/-- Joint law of the intended input and one receiver's output. -/
noncomputable def inputOutputLaw (p : κ → Measure X) (ν : Measure Z)
    (j : κ) (out : (κ → X) × Z → Y) : Measure (X × Y) :=
  ((Measure.pi p).prod ν).map (fun t => (t.1 j, out t))

theorem inputOutputLaw_prob (p : κ → Measure X) [∀ i, IsProbabilityMeasure (p i)]
    (ν : Measure Z) [IsProbabilityMeasure ν] (j : κ) (out : (κ → X) × Z → Y)
    (ho : Measurable out) : IsProbabilityMeasure (inputOutputLaw p ν j out) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop :
    Measurable (fun t : (κ → X) × Z => (t.1 j, out t))).aemeasurable).mpr inferInstance

/-- True codeword and observation have the prescribed joint law. -/
theorem intended_symbol (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : Measure Z) [IsProbabilityMeasure ν] (a : κ → ι) (ha : Function.Injective a)
    (j : κ) (out : (κ → X) × Z → Y) (ho : Measurable out) :
    MeasurePreserving
      (fun t : (ι → X) × Z => (t.1 (a j), out (fun i => t.1 (a i), t.2)))
      ((Measure.pi μ).prod ν) (inputOutputLaw (fun i => μ (a i)) ν j out) := by
  have ht := (independent_select μ a ha).prod (MeasurePreserving.id ν)
  have hm : Measurable (fun t : (κ → X) × Z => (t.1 j, out t)) := by fun_prop
  exact (show MeasurePreserving _ _ _ from ⟨hm, rfl⟩).comp ht


/-- A different codeword of the intended user has the same law and is
independent of the actual output, including all interfering signals. -/
theorem competing_symbol (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : Measure Z) [IsProbabilityMeasure ν] (a : κ → ι) (ha : Function.Injective a)
    (j : κ) (out : (κ → X) × Z → Y) (ho : Measurable out)
    (u : ι) (hu : ∀ i, u ≠ a i) (hp : μ u = μ (a j)) :
    let P := inputOutputLaw (fun i => μ (a i)) ν j out
    MeasurePreserving (fun t : (ι → X) × Z => (t.1 u, out (fun i => t.1 (a i), t.2)))
      ((Measure.pi μ).prod ν) ((P.map Prod.fst).prod (P.map Prod.snd)) := by
  intro P
  let p := fun i => μ (a i)
  let ρ := (Measure.pi p).prod ν
  have hm : Measurable (fun t : (κ → X) × Z => (t.1 j, out t)) := by fun_prop
  have h1 : P.map Prod.fst = μ u := by
    rw [hp]
    unfold P inputOutputLaw
    rw [Measure.map_map measurable_fst hm]
    have ht := (measurePreserving_eval p j).comp
      (show MeasurePreserving Prod.fst ρ (Measure.pi p) from ⟨measurable_fst, by simp [ρ]⟩)
    exact ht.map_eq
  have h2 : P.map Prod.snd = ρ.map out := by
    unfold P inputOutputLaw
    rw [Measure.map_map measurable_snd hm]
    rfl
  rw [h1,h2]
  have ht := ((independent_select_extra μ a ha u hu).prod (MeasurePreserving.id ν))
  have hs := (measurePreserving_prodAssoc (μ u) (Measure.pi p) ν).comp ht
  have hOut : MeasurePreserving out ρ (ρ.map out) := ⟨ho, rfl⟩
  exact ((MeasurePreserving.id (μ u)).prod hOut).comp hs


/-- Draw the book and noise sequences independently, then evaluate a function
of both at every time. -/
theorem iid_pair_map {n : ℕ} (μ : Measure X) (ν : Measure Z) (P : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (f : X × Z → Y) (hf : MeasurePreserving f (μ.prod ν) P) :
    MeasurePreserving
      (fun t : (Fin n → X) × (Fin n → Z) => fun i => f (t.1 i, t.2 i))
      ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => ν))
      (Measure.pi fun _ : Fin n => P) := by
  exact (measurePreserving_pi (fun _ : Fin n => μ.prod ν) (fun _ => P) (f := fun _ => f)
    (fun _ => hf)).comp (measurePreserving_arrowProdEquivProdArrow X Z (Fin n)
      (fun _ => μ) (fun _ => ν)).symm


run_cmd do
  for result in #[``independent_select, ``independent_select_extra, ``inputOutputLaw_prob, ``intended_symbol, ``competing_symbol, ``iid_pair_map] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
