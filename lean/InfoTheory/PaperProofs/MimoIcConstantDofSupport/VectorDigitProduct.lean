import InfoTheory.PaperProofs.MimoIcConstantDofSupport.VectorDigitLaw
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PairedSignals

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory Filter
open scoped Topology Classical

/-- Pairing two independent iid sequences is an iid sequence of pairs. -/
theorem iidWords_pair {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (p : Measure α) (q : Measure β) [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    ((Measure.infinitePi (fun _ : ℕ => p)).prod (Measure.infinitePi (fun _ : ℕ => q))).map
      (fun w k => (w.1 k, w.2 k)) = Measure.infinitePi (fun _ : ℕ => p.prod q) := by
  let μ := Measure.infinitePi (fun _ : ℕ => p)
  let ν := Measure.infinitePi (fun _ : ℕ => q)
  let zip : ((ℕ → α) × (ℕ → β)) → (ℕ → α × β) := fun w k => (w.1 k,w.2 k)
  have hz : Measurable zip := by unfold zip; fun_prop
  refine (Measure.isProjectiveLimit_infinitePi (fun _ : ℕ => p.prod q)).unique ?_ |>.symm
  intro s
  rw [Measure.map_map (Finset.measurable_restrict s) hz]
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β s
  apply e.map_measurableEquiv_injective
  rw [Measure.map_map e.measurable ((Finset.measurable_restrict s).comp hz)]
  have hfun : e ∘ (s.restrict ∘ zip) = Prod.map s.restrict s.restrict := by
    funext w
    rfl
  rw [hfun, ← Measure.map_prod_map μ ν (Finset.measurable_restrict s) (Finset.measurable_restrict s),
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  exact (measurePreserving_arrowProdEquivProdArrow α β s (fun _ => p) (fun _ => q)).map_eq.symm

/-- Concatenation of two independent digit laws is a digit law over the
product alphabet, with the same contraction ratio. -/
theorem vectorDigitLaw_append {α β : Type} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : Measure α) (q : Measure β) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) {n m : ℕ}
    (d : α → Fin n → ℝ) (e : β → Fin m → ℝ) :
    ((vectorDigitLaw p ρ d).prod (vectorDigitLaw q ρ e)).map (fun z => Fin.append z.1 z.2) =
      vectorDigitLaw (p.prod q) ρ (fun z => Fin.append (d z.1) (e z.2)) := by
  let F := digitSeries ρ d
  let G := digitSeries ρ e
  let J : ((Fin n → ℝ) × (Fin m → ℝ)) → (Fin (n+m) → ℝ) := fun z => Fin.append z.1 z.2
  let zips : ((ℕ → α) × (ℕ → β)) → (ℕ → α × β) := fun z k => (z.1 k,z.2 k)
  have hf : Measurable F := vectorDigitSeries_measurable ρ hρ d
  have hg : Measurable G := vectorDigitSeries_measurable ρ hρ e
  have hj : Measurable J := by
    apply measurable_pi_iff.mpr
    intro i
    induction i using Fin.addCases with
    | left i => simp [J]; fun_prop
    | right i => simp [J]; fun_prop
  have hz : Measurable zips := by unfold zips; fun_prop
  have hd : Measurable (digitSeries ρ (fun z : α × β => Fin.append (d z.1) (e z.2))) :=
    vectorDigitSeries_measurable ρ hρ _
  unfold vectorDigitLaw
  rw [Measure.map_prod_map _ _ hf hg, Measure.map_map hj (hf.prodMap hg)]
  rw [← iidWords_pair p q, Measure.map_map hd hz]
  apply Measure.map_congr
  apply Filter.Eventually.of_forall
  rintro ⟨u,v⟩
  funext i
  induction i using Fin.addCases with
  | left i => simp [J, F, G, zips, digitSeries]
  | right i => simp [J, F, G, zips, digitSeries]

open Lean in
run_cmd do
  for decl in #[``iidWords_pair, ``vectorDigitLaw_append] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
