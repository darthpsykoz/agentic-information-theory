import InfoTheory.PaperProofs.MimoIcConstantDofSupport.Achievability
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TupleClosed

/-! Almost-everywhere achievable rates and lower degrees of freedom. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Filter
open scoped Classical Topology
set_option synthInstance.maxSize 256
variable {K M N : ℕ}

/-- The almost-everywhere symmetric rate and sum lower DoF in Theorem 1,
conditional only on its cited Hochman and Feng--Hu inputs. -/
theorem ae_achievable_lower_dof (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (hoch : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], HochmanAnalytic ↥A)
    (fengS : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], FengHuScalar ↥A)
    (fengV : ∀ (α : Type) [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α], FengHuVector α) :
    ∀ᵐ H : ConstantMimoChannel K M N ∂volume,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
        symmetricRate H P (envelopeDoF K M N - ε)) ∧
      (K : ℝ) * envelopeDoF K M N ≤
        liminf (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hbound := (envelope_crossing_bounds hK hM hN).2.2.2.1
  have hd : 0 < envelopeDoF K M N :=
    (div_pos (mul_pos hMr hNr) (add_pos hMr hNr)).trans_le hbound
  have hsections : ∀ᵐ Hc : CrossArray K M N, ∀ ε : ℝ, 0 < ε →
      ∀ᵐ Hd : DirectArray K M N, ∀ᶠ P : ℝ in atTop,
        symmetricRate ((splitChannel K M N).symm (Hc,Hd)) P (envelopeDoF K M N - ε) := by
    filter_upwards [(generic_exceptional_locus K M N).2.2] with Hc hc ε hε
    filter_upwards [generic_achievability hK hM hN Hc hc hoch fengS fengV] with Hd hd'
    exact hd' ε hε
  have ha := ae_symmetric_rate hd hsections
  filter_upwards [ha] with H hH
  exact ⟨hH,lower_dof_of_symmetric hd hH⟩

open Lean in
run_cmd do
  for decl in #[``ae_achievable_lower_dof] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
