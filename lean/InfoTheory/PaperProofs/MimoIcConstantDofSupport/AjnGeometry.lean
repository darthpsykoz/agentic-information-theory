import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnLayer
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.OrthogonalLayers

/-! Coordinate transfer of the product-subspace geometry for AJN. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Module
open scoped Classical BigOperators

/-- The image of a product subspace is the span of its coordinate images. -/
theorem product_subspace_map_eq {k r s : ℕ}
    (U : Fin k → Submodule ℝ (Fin r → ℝ))
    (L : (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ)) :
    (Submodule.pi Set.univ U).map L =
      ⨆ i, (U i).map (L.comp (LinearMap.single ℝ (fun _ : Fin k => Fin r → ℝ) i)) := by
  rw [← Submodule.iSup_map_single, Submodule.map_iSup]
  simp only [← Submodule.map_comp]

/-- Transfer product-image dimensions through independent coordinate changes. -/
theorem coordinate_product_image {k r s : ℕ}
    {E F : Fin k → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ j, AddCommGroup (F j)] [∀ j, Module ℝ (F j)]
    (e : ∀ i, (Fin r → ℝ) ≃ₗ[ℝ] E i) (f : ∀ j, (Fin s → ℝ) ≃ₗ[ℝ] F j)
    (B : ∀ j i, E i →ₗ[ℝ] F j)
    (L : Fin k → (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (hL : ∀ j i x, f j (L j (Pi.single i x)) = if i = j then 0 else B j i (e i x))
    (U : Fin k → Submodule ℝ (Fin r → ℝ)) (j : Fin k) :
    ((Submodule.pi Set.univ U).map (L j)).map (f j).toLinearMap =
      ⨆ i : {i : Fin k // i ≠ j}, ((U i).map (e i).toLinearMap).map (B j i) := by
  classical
  rw [product_subspace_map_eq, Submodule.map_iSup]
  have hh (i : Fin k) : ((U i).map ((L j).comp (LinearMap.single ℝ (fun _ : Fin k => Fin r → ℝ) i))).map (f j).toLinearMap =
      if i = j then ⊥ else ((U i).map (e i).toLinearMap).map (B j i) := by
    by_cases hij : i = j
    · subst i
      simp only [if_pos rfl, ← Submodule.map_comp]
      have hz : (f j).toLinearMap.comp ((L j).comp (LinearMap.single ℝ (fun _ : Fin k => Fin r → ℝ) j)) = 0 := by
        apply LinearMap.ext
        intro x
        simpa using hL j j x
      simp [hz]
    · simp only [if_neg hij, ← Submodule.map_comp]
      congr 1
      apply LinearMap.ext
      intro x
      simpa [hij] using hL j i x
  simp_rw [hh]
  apply le_antisymm
  · refine iSup_le fun i => ?_
    by_cases hi : i = j
    · simp [hi]
    · simp only [if_neg hi]
      exact le_iSup_of_le ⟨i,hi⟩ le_rfl
  · refine iSup_le fun i => ?_
    exact le_iSup_of_le i.val (by simp [i.property])

/-- AJN geometry follows from the real product-subspace inequality and span,
transported through arbitrary real coordinate equivalences. -/
theorem ajn_geometry_of_coordinate_cross {k r s : ℕ}
    {E F : Fin k → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ j, AddCommGroup (F j)] [∀ j, Module ℝ (F j)]
    (e : ∀ i, (Fin r → ℝ) ≃ₗ[ℝ] E i) (f : ∀ j, (Fin s → ℝ) ≃ₗ[ℝ] F j)
    (B : ∀ j i, E i →ₗ[ℝ] F j)
    (L : Fin k → (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ)) (a : ℝ)
    (hL : ∀ j i x, f j (L j (Pi.single i x)) = if i = j then 0 else B j i (e i x))
    (hk : 0 < k) (hr : 0 < r) (ha : 0 ≤ a) (hscale : a * r = s)
    (hspan : ∀ j, (⨆ i : {i : Fin k // i ≠ j}, (⊤ : Submodule ℝ (E i)).map (B j i)) = ⊤)
    (hineq : ∀ T : ∀ i, Submodule ℝ (E i),
      a * (∑ i, (finrank ℝ (T i) : ℝ)) ≤
        ∑ j, (finrank ℝ ↥(⨆ i : {i : Fin k // i ≠ j}, (T i).map (B j i)) : ℝ)) :
    AjnLayerGeometry L (fun _ => a) (fun _ => 1) := by
  classical
  refine ⟨hk,hk,hr,fun _ => ha,fun _ => by norm_num, ?_, ?_, ?_⟩
  · intro j
    have he := coordinate_product_image e f B L hL (fun _ => ⊤) j
    simp only [Submodule.pi_top, Submodule.map_top, LinearEquiv.range] at he
    have hs : (⨆ i : {i : Fin k // i ≠ j}, (B j i).range) = ⊤ := by simpa only [Submodule.map_top] using hspan j
    rw [hs] at he
    apply LinearMap.range_eq_top.mp
    apply Submodule.map_injective_of_injective (f j).injective
    simpa using he
  · intro U
    let T : ∀ i, Submodule ℝ (E i) := fun i => (U i).map (e i).toLinearMap
    have hi := hineq T
    have hd (i : Fin k) : finrank ℝ (T i) = finrank ℝ (U i) := LinearEquiv.finrank_map_eq (e i) (U i)
    have ho (j : Fin k) : finrank ℝ ↥(⨆ i : {i : Fin k // i ≠ j}, (T i).map (B j i)) =
        finrank ℝ ((Submodule.pi Set.univ U).map (L j)) := by
      rw [← coordinate_product_image e f B L hL U j]
      exact LinearEquiv.finrank_map_eq (f j) _
    simp_rw [hd, ho] at hi
    simpa [Finset.mul_sum] using hi
  · simp [hscale]

/-- The actual orthogonal edge maps give AJN geometry in any chosen real
coordinates. The output dimension may be zero. -/
theorem orthogonal_edge_ajn_geometry {K M N : ℕ} {H : CrossLink K M N}
    {C D : Configuration H} {p q : DimensionPair M N}
    (hCD : C.Included D) (hp : C.Uniform p) (hq : D.Uniform q)
    (hC : C.Minimizes (Configuration.edgeSlope p q))
    (hD : ∀ j, D.W j = Configuration.interference H D.V j)
    (hk : 0 < K) (hx : p.1.val < q.1.val) (hy : p.2.val ≤ q.2.val)
    (e : ∀ i, (Fin (2 * (q.1.val - p.1.val)) → ℝ) ≃ₗ[ℝ] C.orthogonalTransmit D i)
    (f : ∀ j, (Fin (2 * (q.2.val - p.2.val)) → ℝ) ≃ₗ[ℝ] C.orthogonalReceive D j)
    (L : Fin K → (Fin K → Fin (2 * (q.1.val - p.1.val)) → ℝ) →ₗ[ℝ]
      (Fin (2 * (q.2.val - p.2.val)) → ℝ))
    (hL : ∀ j i x, f j (L j (Pi.single i x)) =
      if i = j then 0 else C.orthogonalCrossMap D j i (e i x)) :
    AjnLayerGeometry L (fun _ => Configuration.edgeSlope p q) (fun _ => 1) := by
  let B := fun j i => (C.orthogonalCrossMap D j i).restrictScalars ℝ
  have hs := Configuration.orthogonal_edge_product_subspaces hCD hp hq hC hD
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
  have hscale : Configuration.edgeSlope p q * (2 * (q.1.val - p.1.val) : ℕ) =
      (2 * (q.2.val - p.2.val) : ℕ) := by
    have hxreal : (0 : ℝ) < (q.1.val : ℝ) - p.1.val := sub_pos.mpr (by exact_mod_cast hx)
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (Nat.le_of_lt hx), Nat.cast_sub hy]
    unfold Configuration.edgeSlope
    field_simp
    <;> ring
  apply ajn_geometry_of_coordinate_cross e f B L _ hL hk (by omega) ha hscale hspan
  exact hs.2.2.2.2

/-- Coordinate representation of all off-diagonal cross maps. -/
def coordinateCrossSum {k r s : ℕ}
    {E F : Fin k → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ j, AddCommGroup (F j)] [∀ j, Module ℝ (F j)]
    (e : ∀ i, (Fin r → ℝ) ≃ₗ[ℝ] E i) (f : ∀ j, (Fin s → ℝ) ≃ₗ[ℝ] F j)
    (B : ∀ j i, E i →ₗ[ℝ] F j) (j : Fin k) :
    (Fin k → Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ) where
  toFun x := ∑ i : {i : Fin k // i ≠ j}, (f j).symm (B j i (e i (x i)))
  map_add' x y := by simp [map_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [map_smul, Finset.smul_sum]

/-- The cross-sum has exactly the stated coordinate restrictions. -/
theorem coordinateCrossSum_single {k r s : ℕ}
    {E F : Fin k → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ j, AddCommGroup (F j)] [∀ j, Module ℝ (F j)]
    (e : ∀ i, (Fin r → ℝ) ≃ₗ[ℝ] E i) (f : ∀ j, (Fin s → ℝ) ≃ₗ[ℝ] F j)
    (B : ∀ j i, E i →ₗ[ℝ] F j) (j i : Fin k) (x : Fin r → ℝ) :
    f j (coordinateCrossSum e f B j (Pi.single i x)) =
      if i = j then 0 else B j i (e i x) := by
  classical
  by_cases hij : i = j
  · subst i
    simp only [if_pos rfl, coordinateCrossSum, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    apply Finset.sum_eq_zero
    intro b _
    simp [Pi.single_apply, b.property]
  · rw [if_neg hij]
    simp only [coordinateCrossSum, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum, Finset.sum_eq_single ⟨i,hij⟩]
    · simp
    · intro b _ hb
      have hne : b.val ≠ i := by
        intro h; apply hb; exact Subtype.ext h
      simp [Pi.single_apply, hne]
    · simp

/-- The coordinate cross-sum of the actual orthogonal edge is an AJN datum. -/
theorem orthogonal_edge_crossSum_geometry {K M N : ℕ} {H : CrossLink K M N}
    {C D : Configuration H} {p q : DimensionPair M N}
    (hCD : C.Included D) (hp : C.Uniform p) (hq : D.Uniform q)
    (hC : C.Minimizes (Configuration.edgeSlope p q))
    (hD : ∀ j, D.W j = Configuration.interference H D.V j)
    (hk : 0 < K) (hx : p.1.val < q.1.val) (hy : p.2.val ≤ q.2.val)
    (e : ∀ i, (Fin (2 * (q.1.val - p.1.val)) → ℝ) ≃ₗ[ℝ] C.orthogonalTransmit D i)
    (f : ∀ j, (Fin (2 * (q.2.val - p.2.val)) → ℝ) ≃ₗ[ℝ] C.orthogonalReceive D j) :
    AjnLayerGeometry (coordinateCrossSum e f (fun j i => (C.orthogonalCrossMap D j i).restrictScalars ℝ))
      (fun _ => Configuration.edgeSlope p q) (fun _ => 1) := by
  apply orthogonal_edge_ajn_geometry hCD hp hq hC hD hk hx hy e f
  exact coordinateCrossSum_single e f (fun j i => (C.orthogonalCrossMap D j i).restrictScalars ℝ)

open Lean in
run_cmd do
  for decl in #[``product_subspace_map_eq, ``coordinate_product_image, ``ajn_geometry_of_coordinate_cross, ``orthogonal_edge_ajn_geometry, ``coordinateCrossSum_single, ``orthogonal_edge_crossSum_geometry] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
