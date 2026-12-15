import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossPacked

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator

def mimoCrossNoiseQuadratures {K M : ℕ} (j : Fin K) (z : TinNoiseIndex K M → ℝ)
    (q : Fin (mimoCrossPackedCount K M j) × Bool) : ℝ :=
  let u := (Fintype.equivFin ({i : Fin K // i ≠ j} × Fin M)).symm q.1
  z (u.1,u.2,q.2)

theorem mimoCrossNoiseQuadratures_law {K M : ℕ} (j : Fin K) :
    (tinNoiseLaw K M).map (mimoCrossNoiseQuadratures j) =
      Measure.pi (fun _ : Fin (mimoCrossPackedCount K M j) × Bool => gaussianReal 0 (1/2)) := by
  let e := Fintype.equivFin ({i : Fin K // i ≠ j} × Fin M)
  let f : Fin (mimoCrossPackedCount K M j) × Bool → TinNoiseIndex K M :=
    fun q => let u := e.symm q.1; (u.1,u.2,q.2)
  have hinj : Function.Injective f := by
    intro ⟨q,r⟩ ⟨q',r'⟩ h
    have h1 : (e.symm q).1 = (e.symm q').1 := Subtype.ext (congrArg Prod.fst h)
    have h2 : (e.symm q).2 = (e.symm q').2 := congrArg (fun z => z.2.1) h
    have h3 : r = r' := congrArg (fun z => z.2.2) h
    exact Prod.ext (e.symm.injective (Prod.ext h1 h2)) h3
  change (tinNoiseLaw K M).map (fun z q => z (f q)) = _
  unfold tinNoiseLaw
  rw [← Measure.infinitePi_eq_pi, Measure.map_infinitePi_infinitePi_of_inj hinj,
    Measure.infinitePi_eq_pi]

def mimoCrossNoiseStandard {K M : ℕ} (j : Fin K) (z : TinNoiseIndex K M → ℝ) :
    Fin (Fintype.card (Fin (mimoCrossPackedCount K M j) × Bool)) → ℝ :=
  fun q => Real.sqrt 2 * mimoCrossNoiseQuadratures j z
    ((Fintype.equivFin (Fin (mimoCrossPackedCount K M j) × Bool)).symm q)

theorem mimoCrossNoiseStandard_law {K M : ℕ} (j : Fin K) :
    (tinNoiseLaw K M).map (mimoCrossNoiseStandard j) =
      Measure.pi (fun _ : Fin (Fintype.card (Fin (mimoCrossPackedCount K M j) × Bool)) => gaussianReal 0 1) := by
  let g : (Fin (mimoCrossPackedCount K M j) × Bool → ℝ) → _ := fun x q =>
    Real.sqrt 2 * x ((Fintype.equivFin (Fin (mimoCrossPackedCount K M j) × Bool)).symm q)
  have hg : Measurable g := by unfold g; fun_prop
  have hc : Measurable (mimoCrossNoiseQuadratures (M := M) j) := by unfold mimoCrossNoiseQuadratures; fun_prop
  have hr : Measurable (fun z : TinNoiseIndex K (mimoCrossPackedCount K M j) → ℝ =>
      fun u : Fin (mimoCrossPackedCount K M j) × Bool => z (j,u.1,u.2)) := by fun_prop
  change (tinNoiseLaw K M).map (g ∘ mimoCrossNoiseQuadratures j) = _
  rw [← Measure.map_map hg hc, mimoCrossNoiseQuadratures_law, ← tinNoiseLaw_receiver (N := mimoCrossPackedCount K M j) j,
    Measure.map_map hg hr]
  exact physicalNoiseStandardCoordinates_law j

theorem mimoCrossNoiseMatrix_apply {K M N : ℕ} (H : ConstantMimoChannel K M N)
    (j : Fin K) (z : TinNoiseIndex K M → ℝ) (i : Fin (mimoQuadratureCount N)) :
    (∑ q, mimoCrossNoiseStandard j z q * physicalNoiseMatrix (mimoCrossPackedMap H j) i q) =
      Real.sqrt 2 * mimoCrossPackedMap H j (fun b =>
        (mimoCrossNoiseQuadratures j z (b,false) : ℂ) +
          (mimoCrossNoiseQuadratures j z (b,true) : ℂ)*Complex.I) i := by
  rw [projected_realification_apply (mimoCrossPackedMap H j) (mimoCrossNoiseQuadratures j z) i, Finset.mul_sum]
  let e := Fintype.equivFin (Fin (mimoCrossPackedCount K M j) × Bool)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro u hu
  simp [mimoCrossNoiseStandard, physicalNoiseMatrix, e, mul_assoc, mul_comm, mul_left_comm]

/-- Packed, actual independent user noises admit a residual decomposition
with an explicit independent half-standard output Gaussian. -/
theorem mimoCrossNoise_reserved_half {K M N : ℕ} (H : ConstantMimoChannel K M N)
    (j : Fin K) (δ : ℝ)
    (hpsd : (0 : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ) ≤
      ((1/2 : ℝ) • 1) - (δ • physicalNoiseMatrix (mimoCrossPackedMap H j)) *
        (δ • physicalNoiseMatrix (mimoCrossPackedMap H j))ᵀ) :
    ∃ B : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ,
      ((tinNoiseLaw K M).prod (Measure.pi (fun _ : Fin (mimoQuadratureCount N) ⊕
        Fin (mimoQuadratureCount N) => gaussianReal 0 1))).map
      (fun z i => δ * Real.sqrt 2 * mimoCrossPackedMap H j (fun b =>
        (mimoCrossNoiseQuadratures j z.1 (b,false) : ℂ) +
          (mimoCrossNoiseQuadratures j z.1 (b,true) : ℂ)*Complex.I) i +
        ((Real.sqrt 2)⁻¹ * z.2 (.inl i) + ∑ y, z.2 (.inr y) * B i y)) =
      Measure.pi (fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 1) := by
  obtain ⟨B,hB⟩ := gaussian_half_noise_split (δ • physicalNoiseMatrix (mimoCrossPackedMap H j)) hpsd
  refine ⟨B,?_⟩
  let f := mimoCrossNoiseStandard (M := M) j
  have hf : Measurable f := by unfold f mimoCrossNoiseStandard mimoCrossNoiseQuadratures; fun_prop
  have hp := Measure.map_prod_map (tinNoiseLaw K M)
    (Measure.pi (fun _ : Fin (mimoQuadratureCount N) ⊕ Fin (mimoQuadratureCount N) => gaussianReal 0 1)) hf measurable_id
  rw [mimoCrossNoiseStandard_law, Measure.map_id] at hp
  rw [hp, Measure.map_map (by fun_prop) (hf.prodMap measurable_id)] at hB
  convert hB using 1
  congr 1
  funext z i
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, Matrix.smul_apply, smul_eq_mul]
  change δ * Real.sqrt 2 * mimoCrossPackedMap H j _ i + _ =
    (∑ q, mimoCrossNoiseStandard j z.1 q * (δ * physicalNoiseMatrix (mimoCrossPackedMap H j) i q)) + _
  rw [show δ * Real.sqrt 2 * mimoCrossPackedMap H j _ i = δ *
      (Real.sqrt 2 * mimoCrossPackedMap H j _ i) by ring, ← mimoCrossNoiseMatrix_apply]
  simp [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

/-- The reserved-noise split in physical variance-1/2 quadratures, uniformly
for all block lengths. -/
theorem mimoCrossNoise_reserved_half_blocks {K M N : ℕ} (H : ConstantMimoChannel K M N)
    (j : Fin K) (δ : ℝ)
    (hpsd : (0 : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ) ≤
      ((1/2 : ℝ) • 1) - (δ • physicalNoiseMatrix (mimoCrossPackedMap H j)) *
        (δ • physicalNoiseMatrix (mimoCrossPackedMap H j))ᵀ) :
    ∃ B : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ, ∀ n : ℕ,
      (Measure.pi (fun _ : Fin n => (tinNoiseLaw K M).prod
        (Measure.pi (fun _ : Fin (mimoQuadratureCount N) ⊕ Fin (mimoQuadratureCount N) => gaussianReal 0 1)))).map
      (fun z t i => δ * mimoCrossPackedMap H j (fun b =>
        (mimoCrossNoiseQuadratures j (z t).1 (b,false) : ℂ) +
          (mimoCrossNoiseQuadratures j (z t).1 (b,true) : ℂ)*Complex.I) i +
        ((1/2 : ℝ) * (z t).2 (.inl i) + (Real.sqrt 2)⁻¹ * ∑ y, (z t).2 (.inr y) * B i y)) =
      Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 (1/2))) := by
  obtain ⟨B,hB⟩ := mimoCrossNoise_reserved_half H j δ hpsd
  let c := (Real.sqrt 2)⁻¹
  let f : (TinNoiseIndex K M → ℝ) × (Fin (mimoQuadratureCount N) ⊕ Fin (mimoQuadratureCount N) → ℝ) → _ :=
    fun z i => δ * Real.sqrt 2 * mimoCrossPackedMap H j (fun b =>
        (mimoCrossNoiseQuadratures j z.1 (b,false) : ℂ) +
          (mimoCrossNoiseQuadratures j z.1 (b,true) : ℂ)*Complex.I) i +
        ((Real.sqrt 2)⁻¹ * z.2 (.inl i) + ∑ y, z.2 (.inr y) * B i y)
  let g : (Fin (mimoQuadratureCount N) → ℝ) → _ := fun x i => c*x i
  have hf : Measurable f := by unfold f mimoCrossNoiseQuadratures; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hfun : (fun (z : (TinNoiseIndex K M → ℝ) × (Fin (mimoQuadratureCount N) ⊕ Fin (mimoQuadratureCount N) → ℝ)) i =>
      δ * mimoCrossPackedMap H j (fun b => (mimoCrossNoiseQuadratures j z.1 (b,false) : ℂ) +
        (mimoCrossNoiseQuadratures j z.1 (b,true) : ℂ)*Complex.I) i +
      ((1/2 : ℝ) * z.2 (.inl i) + (Real.sqrt 2)⁻¹ * ∑ y, z.2 (.inr y) * B i y)) = g ∘ f := by
    funext z i
    dsimp [f,g,c]
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hroot : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hroot]
    simp only [mul_comm Complex.I]
    ring_nf
    rw [hs]
    simp only [mul_comm, add_comm]
  have hsingle : ((tinNoiseLaw K M).prod (Measure.pi (fun _ : Fin (mimoQuadratureCount N) ⊕
      Fin (mimoQuadratureCount N) => gaussianReal 0 1))).map (g ∘ f) =
      Measure.pi (fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 (1/2)) := by
    rw [← Measure.map_map hg hf, show ((tinNoiseLaw K M).prod _).map f = _ from hB,
      Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun x : ℝ => c*x)).aemeasurable)]
    congr 1
    funext i
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.eq
      simp only [NNReal.coe_mul, NNReal.coe_one, mul_one]
      have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      change c^2 = (1/2 : ℝ)
      dsimp [c]
      field_simp [show Real.sqrt 2 ≠ 0 by positivity]
      nlinarith
  refine ⟨B,?_⟩
  intro n
  have hbfun : (fun (z : Fin n → (TinNoiseIndex K M → ℝ) × (Fin (mimoQuadratureCount N) ⊕ Fin (mimoQuadratureCount N) → ℝ)) t i =>
      δ * mimoCrossPackedMap H j (fun b => (mimoCrossNoiseQuadratures j (z t).1 (b,false) : ℂ) +
        (mimoCrossNoiseQuadratures j (z t).1 (b,true) : ℂ)*Complex.I) i +
      ((1/2 : ℝ) * (z t).2 (.inl i) + (Real.sqrt 2)⁻¹ * ∑ y, (z t).2 (.inr y) * B i y)) =
      (fun z t => (g ∘ f) (z t)) := by
    funext z t
    exact congrFun hfun (z t)
  rw [hbfun, Measure.pi_map_pi (fun _ => (hg.comp hf).aemeasurable)]
  congr 1
  funext t
  exact hsingle

open Lean in
run_cmd do
  for decl in #[``mimoCrossNoiseQuadratures_law, ``mimoCrossNoiseStandard_law, ``mimoCrossNoiseMatrix_apply, ``mimoCrossNoise_reserved_half, ``mimoCrossNoise_reserved_half_blocks] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
