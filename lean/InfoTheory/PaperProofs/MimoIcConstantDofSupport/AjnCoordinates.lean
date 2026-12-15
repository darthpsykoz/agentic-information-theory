import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnGeometry
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SubspaceFrames

/-! Orthonormal frame coordinates for the AJN edge layers. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Module
open scoped Classical BigOperators

private theorem real_complex_inverse {d : ℕ} (x : Fin (d*2) → ℝ) :
    projectionRealVector (projectionComplexVector x) = x := by
  funext j
  obtain ⟨⟨i,q⟩,rfl⟩ := (finProdFinEquiv (m := d) (n := 2)).surjective j
  fin_cases q <;> simp [projectionRealVector, projectionComplexVector] <;> rfl

/-- Analysis by an orthonormal frame inverts synthesis. -/
theorem realFrame_synthesize {d M : ℕ} (Ψ : Fin d → Fin M → ℂ)
    (hΨ : ∀ i k, ∑ b, star (Ψ i b) * Ψ k b = if i = k then (1 : ℂ) else 0)
    (x : Fin (d*2) → ℝ) : realFrame Ψ (synthesize Ψ x) = x := by
  change projectionRealVector (fun k => ∑ b, star (Ψ k b) * (∑ i, Ψ i b * projectionComplexVector x i)) = x
  have h (k : Fin d) : (∑ b, star (Ψ k b) * (∑ i, Ψ i b * projectionComplexVector x i)) =
      projectionComplexVector x k := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hΨ]
    simp
  simp_rw [h]
  exact real_complex_inverse x

/-- The frame analysis map is a real linear equivalence on its span. -/
def frameCoordinateEquiv {d M : ℕ} (V : Submodule ℂ (Fin M → ℂ))
    (Ψ : Fin d → Fin M → ℂ)
    (hΨ : ∀ i k, ∑ b, star (Ψ i b) * Ψ k b = if i = k then (1 : ℂ) else 0)
    (hm : ∀ i, Ψ i ∈ V) (hd : finrank ℂ V = d) :
    (Fin (d*2) → ℝ) ≃ₗ[ℝ] V := by
  let A : V →ₗ[ℝ] (Fin (d*2) → ℝ) := (realFrame Ψ).comp ((V.restrictScalars ℝ).subtype)
  have hsur : Function.Surjective A := by
    intro x
    exact ⟨⟨synthesize Ψ x,synthesize_mem V Ψ hm x⟩, realFrame_synthesize Ψ hΨ x⟩
  have hdim : finrank ℝ V = finrank ℝ (Fin (d*2) → ℝ) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, hd]
    simp [mul_comm]
  have hinj : Function.Injective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsur
  exact (LinearEquiv.ofBijective A ⟨hinj,hsur⟩).symm

/-- The inverse coordinates are the real/imaginary quadratures of the
frame inner products. -/
theorem frameCoordinateEquiv_symm {d M : ℕ} (V : Submodule ℂ (Fin M → ℂ))
    (Ψ : Fin d → Fin M → ℂ)
    (hΨ : ∀ i k, ∑ b, star (Ψ i b) * Ψ k b = if i = k then (1 : ℂ) else 0)
    (hm : ∀ i, Ψ i ∈ V) (hd : finrank ℂ V = d) (x : V) :
    (frameCoordinateEquiv V Ψ hΨ hm hd).symm x =
      projectionRealVector (fun i => ∑ b, star (Ψ i b) * x.val b) := rfl

/-- The forward frame coordinates are synthesis along the frame. -/
theorem frameCoordinateEquiv_apply {d M : ℕ} (V : Submodule ℂ (Fin M → ℂ))
    (Ψ : Fin d → Fin M → ℂ)
    (hΨ : ∀ i k, ∑ b, star (Ψ i b) * Ψ k b = if i = k then (1 : ℂ) else 0)
    (hm : ∀ i, Ψ i ∈ V) (hd : finrank ℂ V = d) (x : Fin (d*2) → ℝ) :
    ((frameCoordinateEquiv V Ψ hΨ hm hd) x : Fin M → ℂ) = synthesize Ψ x := by
  have he : frameCoordinateEquiv V Ψ hΨ hm hd x = ⟨synthesize Ψ x, synthesize_mem V Ψ hm x⟩ := by
    apply (frameCoordinateEquiv V Ψ hΨ hm hd).symm.injective
    rw [LinearEquiv.symm_apply_apply, frameCoordinateEquiv_symm]
    exact (realFrame_synthesize Ψ hΨ x).symm
  exact congrArg Subtype.val he

/-- A layer orthonormal frame is orthogonal to the lower subspace. -/
theorem layer_frame_lower_orthogonal {d M : ℕ} (V W : Submodule ℂ (Fin M → ℂ))
    (Ψ : Fin d → Fin M → ℂ) (hΨ : ∀ i, Ψ i ∈ Configuration.orthogonalLayer V W)
    (i : Fin d) {x : Fin M → ℂ} (hx : x ∈ V) :
    ∑ b, star (Ψ i b) * x b = 0 := by
  let e : (Fin M → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin M) := (WithLp.linearEquiv 2 ℂ _).symm
  have hy := hΨ i
  change Ψ i ∈ (((V.map e.toLinearMap)ᗮ ⊓ W.map e.toLinearMap).map e.symm.toLinearMap) at hy
  obtain ⟨z,hz,hzq⟩ := hy
  have hp := ((V.map e.toLinearMap).mem_orthogonal' z).mp hz.1 _ ⟨x,hx,rfl⟩
  have he : e (Ψ i) = z := by rw [← hzq]; simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  have hin : inner ℂ (e (Ψ i)) (e x) = ∑ b, star (Ψ i b) * x b := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [← hin, he]
  exact hp

/-- Frame analysis is unchanged by projecting a vector in the upper layer. -/
theorem realFrame_projectLayer {d M : ℕ} {V W : Submodule ℂ (Fin M → ℂ)} (hVW : V ≤ W)
    (Ψ : Fin d → Fin M → ℂ) (hΨ : ∀ i, Ψ i ∈ Configuration.orthogonalLayer V W)
    {x : Fin M → ℂ} (hx : x ∈ W) :
    realFrame Ψ (Configuration.projectLayer V W x : Fin M → ℂ) = realFrame Ψ x := by
  have h := Configuration.sub_projection_mem_lower hVW hx
  change projectionRealVector (fun i => ∑ b, star (Ψ i b) * (Configuration.projectLayer V W x : Fin M → ℂ) b) =
    projectionRealVector (fun i => ∑ b, star (Ψ i b) * x b)
  apply congrArg projectionRealVector
  funext i
  have hz := layer_frame_lower_orthogonal V W Ψ hΨ i h
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at hz
  exact sub_eq_zero.mp hz |>.symm

/-- The frame-coordinate cross-sum is the actual projected interference
from synthesized orthogonal-layer signals. -/
theorem frame_coordinate_cross_physical {K M N u v : ℕ} {H : CrossLink K M N}
    {C D : Configuration H} (hCD : C.Included D)
    (Ψ : Fin K → Fin u → Fin M → ℂ) (Φ : Fin K → Fin v → Fin N → ℂ)
    (hΨ : ∀ i a b, ∑ t, star (Ψ i a t) * Ψ i b t = if a = b then (1 : ℂ) else 0)
    (hΦ : ∀ j a b, ∑ t, star (Φ j a t) * Φ j b t = if a = b then (1 : ℂ) else 0)
    (hmΨ : ∀ i a, Ψ i a ∈ C.orthogonalTransmit D i)
    (hmΦ : ∀ j a, Φ j a ∈ C.orthogonalReceive D j)
    (hdΨ : ∀ i, finrank ℂ (C.orthogonalTransmit D i) = u)
    (hdΦ : ∀ j, finrank ℂ (C.orthogonalReceive D j) = v)
    (j : Fin K) (x : Fin K → Fin (u*2) → ℝ) :
    coordinateCrossSum
      (fun i => frameCoordinateEquiv (C.orthogonalTransmit D i) (Ψ i) (hΨ i) (hmΨ i) (hdΨ i))
      (fun j => frameCoordinateEquiv (C.orthogonalReceive D j) (Φ j) (hΦ j) (hmΦ j) (hdΦ j))
      (fun j i => (C.orthogonalCrossMap D j i).restrictScalars ℝ) j x =
    ∑ i : {i : Fin K // i ≠ j}, realFrame (Φ j) (H j i (synthesize (Ψ i) (x i))) := by
  classical
  simp only [coordinateCrossSum, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro i _
  rw [frameCoordinateEquiv_symm]
  change realFrame (Φ j) (Configuration.projectLayer (C.W j) (D.W j)
    (H j i ((frameCoordinateEquiv (C.orthogonalTransmit D i) (Ψ i) (hΨ i) (hmΨ i) (hdΨ i)) (x i)) : Fin N → ℂ)) = _
  rw [frameCoordinateEquiv_apply]
  have hx : H j i (synthesize (Ψ i) (x i)) ∈ D.W j :=
    D.feasible i j i.property (Submodule.mem_map_of_mem
      (Configuration.orthogonalLayer_le _ _ (synthesize_mem _ _ (hmΨ i) _)))
  exact realFrame_projectLayer (hCD.2 j) (Φ j) (hmΦ j) hx

/-- The concrete orthonormal-frame coordinates furnish the AJN edge datum. -/
theorem orthogonal_edge_frame_geometry {K M N : ℕ} {H : CrossLink K M N}
    {C D : Configuration H} {p q : DimensionPair M N}
    (hCD : C.Included D) (hp : C.Uniform p) (hq : D.Uniform q)
    (hC : C.Minimizes (Configuration.edgeSlope p q))
    (hD : ∀ j, D.W j = Configuration.interference H D.V j)
    (hk : 0 < K) (hx : p.1.val < q.1.val) (hy : p.2.val ≤ q.2.val)
    (Ψ : Fin K → Fin (q.1.val - p.1.val) → Fin M → ℂ)
    (Φ : Fin K → Fin (q.2.val - p.2.val) → Fin N → ℂ)
    (hΨ : ∀ i a b, ∑ t, star (Ψ i a t) * Ψ i b t = if a = b then (1 : ℂ) else 0)
    (hΦ : ∀ j a b, ∑ t, star (Φ j a t) * Φ j b t = if a = b then (1 : ℂ) else 0)
    (hmΨ : ∀ i a, Ψ i a ∈ C.orthogonalTransmit D i)
    (hmΦ : ∀ j a, Φ j a ∈ C.orthogonalReceive D j) :
    let hs := Configuration.orthogonal_edge_product_subspaces hCD hp hq hC hD
    AjnLayerGeometry
      (coordinateCrossSum
        (fun i => frameCoordinateEquiv (C.orthogonalTransmit D i) (Ψ i) (hΨ i) (hmΨ i) (hs.1 i))
        (fun j => frameCoordinateEquiv (C.orthogonalReceive D j) (Φ j) (hΦ j) (hmΦ j) (hs.2.1 j))
        (fun j i => (C.orthogonalCrossMap D j i).restrictScalars ℝ))
      (fun _ => Configuration.edgeSlope p q) (fun _ => 1) := by
  dsimp only
  have hs := Configuration.orthogonal_edge_product_subspaces hCD hp hq hC hD
  let e := fun i => frameCoordinateEquiv (C.orthogonalTransmit D i) (Ψ i) (hΨ i) (hmΨ i) (hs.1 i)
  let f := fun j => frameCoordinateEquiv (C.orthogonalReceive D j) (Φ j) (hΦ j) (hmΦ j) (hs.2.1 j)
  let B := fun j i => (C.orthogonalCrossMap D j i).restrictScalars ℝ
  have hspan (j : Fin K) : (⨆ i : {i : Fin K // i ≠ j},
      (⊤ : Submodule ℝ (C.orthogonalTransmit D i)).map (B j i)) = ⊤ := by
    have hh := congrArg (fun U : Submodule ℂ (C.orthogonalReceive D j) => U.restrictScalars ℝ) (hs.2.2.1 j)
    simpa only [Configuration.complexCrossImage, Configuration.realCrossImage,
      Submodule.restrictScalars_iSup, Submodule.restrictScalars_map, Submodule.restrictScalars_top, B] using hh
  have ha : 0 ≤ Configuration.edgeSlope p q := by
    unfold Configuration.edgeSlope
    apply div_nonneg
    · exact sub_nonneg.mpr (by exact_mod_cast hy)
    · exact sub_nonneg.mpr (by exact_mod_cast le_of_lt hx)
  have hscale : Configuration.edgeSlope p q * ((q.1.val - p.1.val) * 2 : ℕ) =
      ((q.2.val - p.2.val) * 2 : ℕ) := by
    have hxreal : (0 : ℝ) < (q.1.val : ℝ) - p.1.val := sub_pos.mpr (by exact_mod_cast hx)
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (Nat.le_of_lt hx), Nat.cast_sub hy]
    unfold Configuration.edgeSlope
    field_simp
    <;> ring
  exact ajn_geometry_of_coordinate_cross e f B (coordinateCrossSum e f B) _
    (coordinateCrossSum_single e f B) hk (by omega) ha hscale hspan hs.2.2.2.2

open Lean in
run_cmd do
  for decl in #[``realFrame_synthesize, ``frameCoordinateEquiv_symm, ``frameCoordinateEquiv_apply, ``layer_frame_lower_orthogonal, ``realFrame_projectLayer, ``frame_coordinate_cross_physical, ``orthogonal_edge_frame_geometry] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
