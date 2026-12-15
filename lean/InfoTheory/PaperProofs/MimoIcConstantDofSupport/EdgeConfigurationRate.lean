import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeInterference
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeHighDigit
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeRate

/-! Edge achievability at explicit nested cross-link configurations. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Module
open scoped Classical Topology
set_option synthInstance.maxSize 256
variable {K M N a u b v : ℕ}

/-- Edge achievability at every fixed cross-link array carrying the nested
configurations. The only analytic premises are the cited Hochman and
Feng--Hu finite-alphabet theorems. -/
theorem edge_configuration_rate (Hc : CrossArray K M N)
    (Vlo Vup : Fin K → Submodule ℂ (Fin M → ℂ))
    (Wlo Wup : Fin K → Submodule ℂ (Fin N → ℂ))
    (hVV : ∀ i, Vlo i ≤ Vup i) (hWW : ∀ j, Wlo j ≤ Wup j)
    (hVl : ∀ i, finrank ℂ (Vlo i) = a) (hVu : ∀ i, finrank ℂ (Vup i) = a+u)
    (hWl : ∀ j, finrank ℂ (Wlo j) = b) (hWu : ∀ j, finrank ℂ (Wup j) = b+v)
    (hlo : ∀ i j (h : i ≠ j), (Vlo i).map (vertexCrossMap Hc j i h) ≤ Wlo j)
    (hup : ∀ i j (h : i ≠ j), (Vup i).map (vertexCrossMap Hc j i h) ≤ Wup j)
    (hu : 0 < u) (hbv : b+v ≤ N) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hm : ((N-b : ℕ) : ℝ) = a + θ * (u+v))
    (hoch : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], HochmanAnalytic ↥A)
    (fengS : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], FengHuScalar ↥A)
    (fengV : ∀ (α : Type) [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α], FengHuVector α) :
    ∀ᵐ Hd : DirectArray K M N ∂volume, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ P : ℝ in Filter.atTop, symmetricRate ((splitChannel K M N).symm (Hc,Hd)) P
        ((a : ℝ) + θ*u - ε) := by
  have hvm : v ≤ N-b := by omega
  choose Ψ hΨ hΨup hΨspan hΨlo hΨlospan using fun i =>
    exists_edge_nested_frame (Vlo i) (Vup i) (hVV i) (hVl i) (hVu i)
  choose Φ hΦ hΦlo hΦup hΦspan using fun j =>
    exists_edge_receive_frame (Wlo j) (Wup j) (hWW j) (hWl j) (hWu j) hbv
  let e := edgeGainEnumeration Hc hvm Φ Ψ
  let n₀ := (K-1)*u*2
  apply edge_rate_from_digit_interference Hc Φ Ψ hΦ hΨ e n₀ hvm hu θ hθ0 hθ1 hm hoch fengS
  intro l Q basis ρ hQ hb hρ j
  let S := gainDigits basis Q
  have hS : 1 < S.card := by
    dsimp [S]
    rw [gainDigits_card]
    exact one_lt_pow₀ (by omega) (gainDimension_pos e l).ne'
  letI : Nonempty ↥S := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp (by omega))
  let p : Measure ↥S := Measure.uniformOfFinset Finset.univ
  letI : IsProbabilityMeasure p := (uniform_digit_entropy (α := ↥S)).1
  let ν := alphabetLaw S ρ
  haveI : IsProbabilityMeasure ν := digitLaw_probability p ρ hρ Subtype.val
  let A := edgeHighAlphabet ↥S u
  let P : Measure A := edgeHighAlphabetLaw p u
  let d : A → Fin (u*2) → ℝ := edgeHighDigit Subtype.val u
  let η : Fin K → Measure (Fin ((a+u)*2) → ℝ) := fun _ => edgeInput ν a u
  haveI : ∀ i, IsProbabilityMeasure (η i) := fun _ => inferInstance
  have hmarg (i : {i : Fin K // i ≠ j}) : (η i.val).map (edgeHighCoordinates a u) =
      vectorDigitLaw P ρ d := by
    rw [edgeHighCoordinates_law]
    exact edgeHighLaw_digit p ρ hρ Subtype.val u
  obtain ⟨hl,hh⟩ := edge_cross_coefficients Hc Vlo Vup Wlo Wup Ψ Φ hΨup hΨlo hΦlo hΦup hlo hup
  have hcard : Fintype.card {i : Fin K // i ≠ j} = K-1 := by
    rw [Fintype.card_subtype_compl (fun i : Fin K => i = j), Fintype.card_subtype_eq,
      Fintype.card_fin]
  have hres := edgeFrameInterference_exact_words (Q := Q) P ρ hρ Hc j hvm (Φ j) Ψ η (fun _ => d)
    hmarg (fun i k l => hl i.val j i.property k l) (fun i k hk l => hh i.val j i.property k hk l)
    e basis (fun k i l => (edgeHighGain_mem_enumeration Hc hvm Φ Ψ j i k l).1)
    (fun k i l => (edgeHighGain_mem_enumeration Hc hvm Φ Ψ j i k l).2)
    (fun i z k => (edgeHighDigit_complex_mem S u z k).1)
    (fun i z k => (edgeHighDigit_complex_mem S u z k).2) (fengV _)
  rw [hcard] at hres
  simpa [η,ν,S,n₀] using hres

open Lean in
run_cmd do
  for decl in #[``edge_configuration_rate] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
