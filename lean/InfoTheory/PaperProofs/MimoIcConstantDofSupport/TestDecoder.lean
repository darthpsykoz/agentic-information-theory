import InfoTheory.PaperProofs.MimoIcConstantDofSupport.CodebookDraw
import Mathlib.MeasureTheory.Measure.Real

/-! A measurable decoder for a finite list of candidate input-output pairs.
The bound only uses the individual true and competing laws. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Set

variable {T : Type} [MeasurableSpace T]

theorem exists_test_decoder (S : Set T) (hS : MeasurableSet S) (m : ℕ) (hm : 0 < m) :
    ∃ d : (Fin m → T) → Fin m, Measurable d ∧
      ∀ v w, d v ≠ w → v w ∉ S ∨ ∃ u, u ≠ w ∧ v u ∈ S := by
  classical
  let a : (Fin m → T) → Fin m → Bool :=
    fun v i => if v i ∈ S then true else false
  let pick : (Fin m → Bool) → Fin m :=
    fun b => if h : ∃ i, b i = true then h.choose else ⟨0, hm⟩
  have ha : Measurable a := measurable_pi_iff.mpr fun i =>
    Measurable.ite ((measurable_pi_apply i) hS) measurable_const measurable_const
  refine ⟨pick ∘ a, (measurable_of_countable pick).comp ha, ?_⟩
  intro v w hw
  by_cases h : v w ∈ S
  · have hp : ∃ i, a v i = true := ⟨w, by simp [a,h]⟩
    have ht : a v (pick (a v)) = true := by
      unfold pick
      rw [dif_pos hp]
      exact hp.choose_spec
    exact Or.inr ⟨_, hw, by simpa [a, Function.comp] using ht⟩
  · exact Or.inl h

private theorem map_real_event {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Measure T} {f : Ω → T} (hf : MeasurePreserving f μ P)
    {S : Set T} (hs : MeasurableSet S) : μ.real (f ⁻¹' S) = P.real S := by
  rw [measureReal_def, measureReal_def, ← Measure.map_apply hf.measurable hs, hf.map_eq]

theorem test_decoder_error {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P Q : Measure T) (S : Set T) (hS : MeasurableSet S)
    {m : ℕ} (d : (Fin m → T) → Fin m)
    (hd : ∀ v w, d v ≠ w → v w ∉ S ∨ ∃ u, u ≠ w ∧ v u ∈ S)
    (v : Ω → Fin m → T) (w : Fin m)
    (ht : MeasurePreserving (fun b => v b w) μ P)
    (hf : ∀ u, u ≠ w → MeasurePreserving (fun b => v b u) μ Q) :
    μ.real {b | d (v b) ≠ w} ≤ P.real Sᶜ + ((m - 1 : ℕ) : ℝ) * Q.real S := by
  let I := Finset.univ.erase w
  let A := (fun b => v b w) ⁻¹' Sᶜ
  let B := fun u => (fun b => v b u) ⁻¹' S
  have sub : {b | d (v b) ≠ w} ⊆ A ∪ ⋃ u ∈ I, B u := by
    intro b hb
    rcases hd _ _ hb with hm | ⟨u,hu,hb⟩
    · exact Or.inl hm
    · exact Or.inr (mem_iUnion₂.mpr ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩, hb⟩)
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  apply add_le_add (map_real_event ht hS.compl).le
  refine (measureReal_biUnion_finset_le I B).trans ?_
  have he (u) (hu : u ∈ I) : μ.real (B u) = Q.real S :=
    map_real_event (hf u (Finset.mem_erase.mp hu).1) hS
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul]
  simp [I]


run_cmd do
  for result in #[``exists_test_decoder, ``test_decoder_error] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
