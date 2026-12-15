import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianUniformBlockHalf
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectedNoise

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator

/-- The real-coordinate matrix of an arbitrary real-linear map on complex
vectors, with the physical real and imaginary noise coordinates enumerated. -/
def physicalNoiseMatrix {M m : ℕ} (T : (Fin M → ℂ) →ₗ[ℝ] (Fin m → ℝ)) :
    Matrix (Fin m) (Fin (Fintype.card (Fin M × Bool))) ℝ :=
  fun i q => T (complexCoordinateUnit ((Fintype.equivFin (Fin M × Bool)).symm q)) i

def physicalNoiseStandardCoordinates {K M : ℕ} (j : Fin K) (z : TinNoiseIndex K M → ℝ) :
    Fin (Fintype.card (Fin M × Bool)) → ℝ :=
  fun q => let u := (Fintype.equivFin (Fin M × Bool)).symm q
    Real.sqrt 2 * z (j,u.1,u.2)

/-- Standardized actual complex noise quadratures, in finite-coordinate order. -/
theorem physicalNoiseStandardCoordinates_law {K M : ℕ} (j : Fin K) :
    (tinNoiseLaw K M).map (physicalNoiseStandardCoordinates j) =
      Measure.pi (fun _ : Fin (Fintype.card (Fin M × Bool)) => gaussianReal 0 1) := by
  let e := Fintype.equivFin (Fin M × Bool)
  let f : (TinNoiseIndex K M → ℝ) → (Fin M × Bool → ℝ) :=
    fun z u => Real.sqrt 2 * z (j,u.1,u.2)
  have hf : Measurable f := by unfold f; fun_prop
  let g : (Fin M × Bool → ℝ) → (Fin (Fintype.card (Fin M × Bool)) → ℝ) :=
    fun x q => x (e.symm q)
  have hg : Measurable g := by unfold g; fun_prop
  change (tinNoiseLaw K M).map (g ∘ f) = _
  rw [← Measure.map_map hg hf, show (tinNoiseLaw K M).map f = _ from tinNoiseLaw_receiver_standard j]
  have h := Measure.pi_map_piCongrLeft e (fun _ : Fin (Fintype.card (Fin M × Bool)) => gaussianReal 0 1)
  convert h using 1
  congr 1
  funext x q
  simp [g,e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

/-- Matrix action on standardized quadratures is exactly the given linear map
of the physical complex noise vector. -/
theorem physicalNoiseMatrix_apply {K M m : ℕ} (j : Fin K)
    (T : (Fin M → ℂ) →ₗ[ℝ] (Fin m → ℝ)) (z : TinNoiseIndex K M → ℝ) (i : Fin m) :
    (∑ q, physicalNoiseStandardCoordinates j z q * physicalNoiseMatrix T i q) =
      Real.sqrt 2 * T (fun b => (z (j,b,false) : ℂ) + (z (j,b,true) : ℂ)*Complex.I) i := by
  rw [projected_realification_apply T (fun u => z (j,u.1,u.2)) i, Finset.mul_sum]
  let e := Fintype.equivFin (Fin M × Bool)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro u hu
  simp [physicalNoiseStandardCoordinates, physicalNoiseMatrix, e, mul_assoc, mul_comm, mul_left_comm]

/-- A physical complex input-noise draw can be combined with an independent
Gaussian residual to synthesize standard output noise. -/
theorem physical_noise_split {K M m : ℕ} (j : Fin K)
    (T : (Fin M → ℂ) →ₗ[ℝ] (Fin m → ℝ)) (δ : ℝ)
    (hpsd : (0 : Matrix (Fin m) (Fin m) ℝ) ≤
      1 - (δ • physicalNoiseMatrix T) * (δ • physicalNoiseMatrix T)ᵀ) :
    ∃ B : Matrix (Fin m) (Fin m) ℝ,
      ((tinNoiseLaw K M).prod (Measure.pi (fun _ : Fin m => gaussianReal 0 1))).map
        (fun z i => δ * Real.sqrt 2 * T
          (fun b => (z.1 (j,b,false) : ℂ) + (z.1 (j,b,true) : ℂ)*Complex.I) i +
          ∑ y, z.2 y * B i y) = Measure.pi (fun _ : Fin m => gaussianReal 0 1) := by
  obtain ⟨B,hB⟩ := gaussian_noise_split_of_psd (δ • physicalNoiseMatrix T) hpsd
  refine ⟨B,?_⟩
  let f := physicalNoiseStandardCoordinates (M := M) j
  have hf : Measurable f := by unfold f physicalNoiseStandardCoordinates; fun_prop
  have hp := Measure.map_prod_map (tinNoiseLaw K M) (Measure.pi (fun _ : Fin m => gaussianReal 0 1)) hf measurable_id
  rw [physicalNoiseStandardCoordinates_law, Measure.map_id] at hp
  rw [hp, Measure.map_map (by fun_prop) (hf.prodMap measurable_id)] at hB
  convert hB using 1
  congr 1
  funext z i
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, Matrix.smul_apply, smul_eq_mul]
  change δ * Real.sqrt 2 * T _ i + _ =
    (∑ q, physicalNoiseStandardCoordinates j z.1 q * (δ * physicalNoiseMatrix T i q)) + _
  rw [show δ * Real.sqrt 2 * T (fun b => (z.1 (j,b,false) : ℂ) +
      (z.1 (j,b,true) : ℂ)*Complex.I) i = δ * (Real.sqrt 2 * T
      (fun b => (z.1 (j,b,false) : ℂ) + (z.1 (j,b,true) : ℂ)*Complex.I) i) by ring,
    ← physicalNoiseMatrix_apply j T z.1 i]
  simp [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

open Lean in
run_cmd do
  for decl in #[``physicalNoiseStandardCoordinates_law, ``physicalNoiseMatrix_apply, ``physical_noise_split] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
