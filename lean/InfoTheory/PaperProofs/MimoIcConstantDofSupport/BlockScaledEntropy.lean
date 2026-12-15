import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalScaledEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockFlatten

/-! Change of coordinates and scaled entropy bounds for time blocks. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped ENNReal NNReal ProbabilityTheory

theorem canonicalDensityEntropy_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (η μ : Measure X) [SigmaFinite η] [IsFiniteMeasure μ] (e : X ≃ᵐ Y) :
    canonicalDensityEntropy (η.map e) (μ.map e) = canonicalDensityEntropy η μ := by
  let f := fun y => ((μ.map e).rnDeriv (η.map e) y).toReal *
    Real.log (((μ.map e).rnDeriv (η.map e) y).toReal)
  have hrn := e.measurableEmbedding.rnDeriv_map μ η
  unfold canonicalDensityEntropy
  congr 1
  calc
    _ = ∫ x, f (e x) ∂η := by
      symm
      exact (MeasurePreserving.mk e.measurable rfl).integral_comp e.measurableEmbedding f
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hrn] with x hx
      simp only [f,hx]

/-- Flattening a time block preserves product Lebesgue measure. -/
theorem blockUnflatten_volume (n r : ℕ) :
    (volume : Measure (Fin (n*r) → ℝ)).map (blockUnflatten n r) =
      Measure.pi (fun _ : Fin n => (volume : Measure (Fin r → ℝ))) := by
  let e : Fin n × Fin r ≃ Fin (n*r) := finProdFinEquiv
  have hflat : (Measure.pi (fun _ : Fin (n*r) => (volume : Measure ℝ))).map
      (fun (x : Fin (n*r) → ℝ) (p : Fin n × Fin r) => x (e p)) =
        Measure.pi (fun _ : Fin n × Fin r => (volume : Measure ℝ)) := by
    have h := Measure.pi_map_piCongrLeft e.symm (fun _ : Fin n × Fin r => (volume : Measure ℝ))
    convert h using 1
    congr 1
    funext x p
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  let c := MeasurableEquiv.curry (Fin n) (Fin r) ℝ
  have hinv : (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin r => (volume : Measure ℝ)))).map c.symm =
      Measure.pi (fun _ : Fin n × Fin r => (volume : Measure ℝ)) := by
    symm
    apply Measure.pi_eq
    intro A hA
    rw [Measure.map_apply c.symm.measurable (MeasurableSet.univ_pi hA)]
    have hp : c.symm ⁻¹' Set.univ.pi A = Set.univ.pi (fun i : Fin n => Set.univ.pi (fun j : Fin r => A (i,j))) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro h i j
        exact h (i,j)
      · intro h ij
        exact h ij.1 ij.2
    rw [hp, Measure.pi_pi]
    · simp_rw [Measure.pi_pi (fun j => hA (·,j))]
      rw [Finset.prod_product]
    · intro i
      exact MeasurableSet.univ_pi (fun j => hA (i,j))
  have hcurry : (Measure.pi (fun _ : Fin n × Fin r => (volume : Measure ℝ))).map c =
      Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin r => (volume : Measure ℝ))) := by
    have hh := congrArg (fun μ => μ.map c) hinv
    rw [Measure.map_map c.measurable c.symm.measurable, c.self_comp_symm, Measure.map_id] at hh
    exact hh.symm
  rw [volume_pi]
  simp_rw [volume_pi]
  rw [← hcurry, ← hflat, Measure.map_map c.measurable (by fun_prop)]
  congr 1
  funext x i j
  exact blockUnflatten_apply x i j

open Lean in
run_cmd do
  for decl in #[``canonicalDensityEntropy_map_equiv, ``blockUnflatten_volume] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
