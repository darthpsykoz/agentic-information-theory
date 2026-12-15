import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EnvelopeBreakpoints

/-! Merging consecutive integer segments with a common slope. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Module
open scoped Classical BigOperators

/-- A run of equal unit slopes forms a single affine envelope segment. -/
theorem envelope_affine_of_unit_slope_run {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ M) (s : ℝ)
    (hs : ∀ i, a ≤ i → i < b → envelopeUnitSlope K M N i = s) :
    ∀ z ∈ Set.Icc (a : ℝ) (b : ℝ), envelope K M N z = envelope K M N a + s*(z-a) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    intro z hz
    have hz0 : z = 0 := le_antisymm hz.2 hz.1
    subst z
    ring
  | succ b ih =>
    by_cases he : a = b+1
    · subst a
      intro z hz
      have hz0 : z = ((b+1 : ℕ) : ℝ) := le_antisymm hz.2 hz.1
      subst z
      ring
    · have hab' : a ≤ b := by omega
      have hb' : b ≤ M := by omega
      have hrun : ∀ i, a ≤ i → i < b → envelopeUnitSlope K M N i = s :=
        fun i hai hib => hs i hai (by omega)
      have hind := ih hab' hb' hrun
      have hstep := envelope_affine_unit_interval (N := N) hK hM b (by omega)
      have hbase := hind (b : ℝ) ⟨by exact_mod_cast hab', le_rfl⟩
      have hsl := hs b hab' (by omega)
      intro z hz
      by_cases hzb : z ≤ b
      · exact hind z ⟨hz.1,hzb⟩
      · have hunit : z ∈ Set.Icc (b : ℝ) ((b+1 : ℕ) : ℝ) := ⟨le_of_not_ge hzb,hz.2⟩
        rw [hstep z hunit]
        unfold envelopeUnitSlope at hsl
        rw [hsl, hbase]
        push_cast
        ring

open Lean in
run_cmd do
  for decl in #[``envelope_affine_of_unit_slope_run] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
