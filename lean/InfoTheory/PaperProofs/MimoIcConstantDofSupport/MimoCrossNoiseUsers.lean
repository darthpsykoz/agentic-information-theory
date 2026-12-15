import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossNoise

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Matrix
open scoped ENNReal NNReal BigOperators MatrixOrder Matrix.Norms.L2Operator

def mimoCrossUserNoiseQuadratures {K M : ℕ} (j : Fin K)
    (z : Fin K → TinNoiseIndex K M → ℝ) (q : Fin (mimoCrossPackedCount K M j) × Bool) : ℝ :=
  let u := (Fintype.equivFin ({i : Fin K // i ≠ j} × Fin M)).symm q.1
  z u.1 (u.1,u.2,q.2)

/-- Independently generated physical noises, one full draw per user, pack to
exactly the same iid quadratures as the shared-array realization. -/
theorem mimoCrossUserNoiseQuadratures_law {K M : ℕ} (j : Fin K) :
    (Measure.pi (fun _ : Fin K => tinNoiseLaw K M)).map (mimoCrossUserNoiseQuadratures j) =
      Measure.pi (fun _ : Fin (mimoCrossPackedCount K M j) × Bool => gaussianReal 0 (1/2)) := by
  let J := Σ _ : Fin K, Fin M × Bool
  let e := Fintype.equivFin ({i : Fin K // i ≠ j} × Fin M)
  let f : Fin (mimoCrossPackedCount K M j) × Bool → J := fun q =>
    ⟨(e.symm q.1).1, ((e.symm q.1).2,q.2)⟩
  have hinj : Function.Injective f := by
    intro ⟨q,r⟩ ⟨q',r'⟩ h
    have h1 : (e.symm q).1 = (e.symm q').1 := Subtype.ext (congrArg Sigma.fst h)
    have hpair : ((e.symm q).2,r) = ((e.symm q').2,r') := by
      have hh := congrArg Sigma.snd h
      exact hh
    have hq : q = q' := e.symm.injective (Prod.ext h1 (congrArg Prod.fst hpair))
    have hr : r = r' := congrArg Prod.snd hpair
    cases hq
    cases hr
    rfl
  have h1 : (Measure.pi (fun _ : Fin K => tinNoiseLaw K M)).map
      (fun z i (u : Fin M × Bool) => z i (i,u.1,u.2)) =
      Measure.pi (fun _ : Fin K => Measure.pi (fun _ : Fin M × Bool => gaussianReal 0 (1/2))) := by
    rw [Measure.pi_map_pi (fun i => (by fun_prop : Measurable (fun z : TinNoiseIndex K M → ℝ =>
      fun u : Fin M × Bool => z (i,u.1,u.2))).aemeasurable)]
    congr 1
    funext i
    exact tinNoiseLaw_receiver i
  have h2 : (Measure.pi (fun _ : Fin K => Measure.pi (fun _ : Fin M × Bool => gaussianReal 0 (1/2)))).map
      (fun z (p : J) => z p.1 p.2) = Measure.pi (fun _ : J => gaussianReal 0 (1/2)) := by
    have h := Measure.infinitePi_map_piCurry_symm (fun (_ : Fin K) (_ : Fin M × Bool) => gaussianReal 0 (1/2))
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  have h3 : (Measure.pi (fun _ : J => gaussianReal 0 (1/2))).map (fun z q => z (f q)) =
      Measure.pi (fun _ : Fin (mimoCrossPackedCount K M j) × Bool => gaussianReal 0 (1/2)) := by
    rw [← Measure.infinitePi_eq_pi, Measure.map_infinitePi_infinitePi_of_inj hinj, Measure.infinitePi_eq_pi]
  rw [← h3, ← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The reserved Gaussian split applies to independently generated physical
input noises, one draw per user, for every block length. -/
theorem mimoCrossUserNoise_reserved_half_blocks {K M N : ℕ} (H : ConstantMimoChannel K M N)
    (j : Fin K) (δ : ℝ)
    (hpsd : (0 : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ) ≤
      ((1/2 : ℝ) • 1) - (δ • physicalNoiseMatrix (mimoCrossPackedMap H j)) *
        (δ • physicalNoiseMatrix (mimoCrossPackedMap H j))ᵀ) :
    ∃ B : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ, ∀ n : ℕ,
      (Measure.pi (fun _ : Fin n => (Measure.pi (fun _ : Fin K => tinNoiseLaw K M)).prod
        (Measure.pi (fun _ : Fin (mimoQuadratureCount N) ⊕ Fin (mimoQuadratureCount N) => gaussianReal 0 1)))).map
      (fun z t i => δ * mimoCrossPackedMap H j (fun b =>
        (mimoCrossUserNoiseQuadratures j (z t).1 (b,false) : ℂ) +
          (mimoCrossUserNoiseQuadratures j (z t).1 (b,true) : ℂ)*Complex.I) i +
        ((1/2 : ℝ) * (z t).2 (.inl i) + (Real.sqrt 2)⁻¹ * ∑ y, (z t).2 (.inr y) * B i y)) =
      Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (mimoQuadratureCount N) => gaussianReal 0 (1/2))) := by
  obtain ⟨B,hB⟩ := mimoCrossNoise_reserved_half_blocks H j δ hpsd
  refine ⟨B,?_⟩
  intro n
  let U := Measure.pi (fun _ : Fin K => tinNoiseLaw K M)
  let V := Measure.pi (fun _ : Fin (mimoQuadratureCount N) ⊕ Fin (mimoQuadratureCount N) => gaussianReal 0 1)
  let f := mimoCrossUserNoiseQuadratures (M := M) j
  let g := mimoCrossNoiseQuadratures (M := M) j
  have hf : Measurable f := by unfold f mimoCrossUserNoiseQuadratures; fun_prop
  have hg : Measurable g := by unfold g mimoCrossNoiseQuadratures; fun_prop
  have hp : (U.prod V).map (Prod.map f id) = ((tinNoiseLaw K M).prod V).map (Prod.map g id) := by
    rw [← Measure.map_prod_map U V hf measurable_id,
      ← Measure.map_prod_map (tinNoiseLaw K M) V hg measurable_id, mimoCrossUserNoiseQuadratures_law,
      mimoCrossNoiseQuadratures_law]
  have hb : (Measure.pi (fun _ : Fin n => U.prod V)).map (fun z t => (f (z t).1,(z t).2)) =
      (Measure.pi (fun _ : Fin n => (tinNoiseLaw K M).prod V)).map (fun z t => (g (z t).1,(z t).2)) := by
    change (Measure.pi _).map (fun z t => Prod.map f id (z t)) =
      (Measure.pi _).map (fun z t => Prod.map g id (z t))
    rw [Measure.pi_map_pi (fun _ => (hf.prodMap measurable_id).aemeasurable),
      Measure.pi_map_pi (fun _ => (hg.prodMap measurable_id).aemeasurable)]
    congr 1
    funext t
    exact hp
  let k : (Fin n → (Fin (mimoCrossPackedCount K M j) × Bool → ℝ) ×
      (Fin (mimoQuadratureCount N) ⊕ Fin (mimoQuadratureCount N) → ℝ)) → _ := fun z t i =>
    δ * mimoCrossPackedMap H j (fun b => ((z t).1 (b,false) : ℂ) +
      ((z t).1 (b,true) : ℂ)*Complex.I) i +
      ((1/2 : ℝ) * (z t).2 (.inl i) + (Real.sqrt 2)⁻¹ * ∑ y, (z t).2 (.inr y) * B i y)
  have hk : Measurable k := by unfold k; fun_prop
  have h := congrArg (fun μ => μ.map k) hb
  rw [Measure.map_map hk (by fun_prop), Measure.map_map hk (by fun_prop)] at h
  exact h.trans (hB n)

open Lean in
run_cmd do
  for decl in #[``mimoCrossUserNoiseQuadratures_law, ``mimoCrossUserNoise_reserved_half_blocks] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
