import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AuxiliaryOutput

/-! A data-processing and chain-rule inequality for the consequence of Lemma 5. -/

open MeasureTheory InformationTheory

namespace InfoTheory.PaperProofs.MimoIcConstantDof

/-- For independent inputs J and X and arbitrary observation Y,
I(f(X,J) ; Y) ≤ I(J ; (X,Y)) + I(X ; Y). No finiteness of information is required. -/
theorem jointMutualInformation_signal_le {J X Y V : Type*}
    [MeasurableSpace J] [StandardBorelSpace J] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace V]
    (P : Measure (J × X × Y)) [IsProbabilityMeasure P]
    (ν : Measure J) (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (h : P.map (fun t => (t.1, t.2.1)) = ν.prod μ)
    (f : X → J → V) (hf : Measurable (fun t : X × J => f t.1 t.2)) :
    jointMutualInformation (P.map (fun t => (f t.2.1 t.1, t.2.2))) ≤
      jointMutualInformation P + jointMutualInformation (P.map Prod.snd) := by
  let A : J × X × Y → J × X := fun t => (t.1, t.2.1)
  let F : J × X → V := fun t => f t.2 t.1
  let G : J × X × Y → V × Y := fun t => (F (A t), t.2.2)
  have hA : Measurable A := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hF : Measurable F := hf.comp measurable_swap
  have hG : Measurable G := (hF.comp hA).prodMk (measurable_snd.comp measurable_snd)
  have hJ : P.fst = ν := by
    have e := congrArg Measure.fst h
    rw [Measure.fst_prod, Measure.fst, Measure.map_map measurable_fst hA] at e
    exact e
  have hX : P.snd.fst = μ := by
    have e := congrArg Measure.snd h
    rw [Measure.snd_prod, Measure.snd, Measure.map_map measurable_snd hA] at e
    rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst measurable_snd]
    exact e
  have hV : (P.map G).fst = (ν.prod μ).map F := by
    rw [← h, Measure.fst, Measure.map_map measurable_fst hG, Measure.map_map hF hA]
    rfl
  have hY : (P.map G).snd = P.snd.snd := by
    simp only [Measure.snd, Measure.map_map measurable_snd hG,
      Measure.map_map measurable_snd measurable_snd]
    rfl
  have href : (ν.prod (μ.prod P.snd.snd)).map G = (P.map G).fst.prod (P.map G).snd := by
    rw [hV, hY, ← Measure.prodAssoc_prod, Measure.map_map hG MeasurableEquiv.prodAssoc.measurable]
    have e := Measure.map_prod_map (ν.prod μ) P.snd.snd hF measurable_id
    rw [Measure.map_id] at e
    exact e.symm
  have hd := klDiv_map_le P (ν.prod (μ.prod P.snd.snd)) hG
  rw [href] at hd
  have hc := jointMutualInformation_add_klDiv_output P (μ.prod P.snd.snd)
  change jointMutualInformation P + klDiv P.snd (μ.prod P.snd.snd) =
    klDiv P (P.fst.prod (μ.prod P.snd.snd)) at hc
  rw [hJ] at hc
  rw [← hc, ← hX] at hd
  exact hd

run_cmd do
  let axioms ← Lean.collectAxioms ``jointMutualInformation_signal_le
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "jointMutualInformation_signal_le depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
