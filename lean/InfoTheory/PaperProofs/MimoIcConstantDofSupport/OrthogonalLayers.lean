import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProductSubspaces
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Orthogonal projections on alignment layers in the standard Hermitian inner product. -/

open scoped BigOperators
open Module

namespace InfoTheory.PaperProofs.MimoIcConstantDof.Configuration

private def coordinates (n : ℕ) : (Fin n → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm

private def euclideanSubspace {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n)) := V.map (coordinates n).toLinearMap

private noncomputable def euclideanLayer {n : ℕ} (V W : Submodule ℂ (Fin n → ℂ)) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n)) := (euclideanSubspace V)ᗮ ⊓ euclideanSubspace W

/-- The orthogonal difference `W ⊖ V`, in the coordinate representation used by
`Configuration`. The inner product is the standard Hermitian inner product on
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def orthogonalLayer {n : ℕ} (V W : Submodule ℂ (Fin n → ℂ)) : Submodule ℂ (Fin n → ℂ) :=
  (euclideanLayer V W).map (coordinates n).symm.toLinearMap

private theorem mem_euclideanSubspace {n : ℕ} (V : Submodule ℂ (Fin n → ℂ))
    (x : Fin n → ℂ) : coordinates n x ∈ euclideanSubspace V ↔ x ∈ V := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact (coordinates n).injective he ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

private theorem mem_orthogonalLayer {n : ℕ} (V W : Submodule ℂ (Fin n → ℂ))
    (x : Fin n → ℂ) : x ∈ orthogonalLayer V W ↔ coordinates n x ∈ euclideanLayer V W := by
  constructor
  · rintro ⟨y, hy, he⟩
    rw [← he, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact hy
  · intro hx
    exact ⟨coordinates n x, hx, (coordinates n).symm_apply_apply x⟩

theorem orthogonalLayer_le {n : ℕ} (V W : Submodule ℂ (Fin n → ℂ)) : orthogonalLayer V W ≤ W :=
  fun x hx => (mem_euclideanSubspace W x).mp ((mem_orthogonalLayer V W x).mp hx).2

theorem orthogonalLayer_disjoint {n : ℕ} (V W : Submodule ℂ (Fin n → ℂ)) :
    Disjoint V (orthogonalLayer V W) := by
  rw [disjoint_iff_inf_le]
  intro x hx
  have h₁ := (mem_euclideanSubspace V x).mpr hx.1
  have h₂ := ((mem_orthogonalLayer V W x).mp hx.2).1
  have he : coordinates n x = 0 :=
    (Submodule.mem_bot ℂ).mp ((Submodule.orthogonal_disjoint (euclideanSubspace V)).le_bot ⟨h₁,h₂⟩)
  exact (Submodule.mem_bot ℂ).mpr ((coordinates n).injective (by simpa only [map_zero] using he))

theorem orthogonalLayer_sup {n : ℕ} {V W : Submodule ℂ (Fin n → ℂ)} (h : V ≤ W) :
    V ⊔ orthogonalLayer V W = W := by
  have he := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
    (show euclideanSubspace V ≤ euclideanSubspace W from Submodule.map_mono h)
  have hback (U : Submodule ℂ (Fin n → ℂ)) :
      (euclideanSubspace U).map (coordinates n).symm.toLinearMap = U := by
    rw [euclideanSubspace, ← Submodule.map_comp]
    have hcomp : (coordinates n).symm.toLinearMap.comp (coordinates n).toLinearMap =
        LinearMap.id := by ext x; simp
    rw [hcomp, Submodule.map_id]
  have hmap := congrArg (fun R : Submodule ℂ (EuclideanSpace ℂ (Fin n)) =>
    R.map (coordinates n).symm.toLinearMap) he
  rw [Submodule.map_sup, hback, hback] at hmap
  exact hmap

theorem orthogonalLayer_finrank {n : ℕ} {V W : Submodule ℂ (Fin n → ℂ)} (h : V ≤ W) :
    finrank ℂ (orthogonalLayer V W) = finrank ℂ W - finrank ℂ V := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq V (orthogonalLayer V W)
  rw [orthogonalLayer_sup h, (orthogonalLayer_disjoint V W).eq_bot, finrank_bot, add_zero] at hdim
  omega

/-- Project orthogonally onto the edge layer and return to the original basis. -/
noncomputable def projectLayer {n : ℕ} (V W : Submodule ℂ (Fin n → ℂ)) :
    (Fin n → ℂ) →ₗ[ℂ] orthogonalLayer V W :=
  (((coordinates n).symm.submoduleMap (euclideanLayer V W)).toLinearMap.comp
    (euclideanLayer V W).orthogonalProjectionOnto.toLinearMap).comp (coordinates n).toLinearMap

private theorem projectLayer_coordinate {n : ℕ} (V W : Submodule ℂ (Fin n → ℂ)) (x : Fin n → ℂ) :
    coordinates n (projectLayer V W x : Fin n → ℂ) =
      (euclideanLayer V W).starProjection (coordinates n x) := by
  change coordinates n ((coordinates n).symm
    ((euclideanLayer V W).orthogonalProjectionOnto (coordinates n x) : EuclideanSpace ℂ (Fin n))) = _
  rw [LinearEquiv.apply_symm_apply, Submodule.coe_orthogonalProjectionOnto_apply]

/-- Inside the upper subspace, orthogonal projection onto the edge layer changes
a vector only by a vector in the lower subspace. -/
theorem sub_projection_mem_lower {n : ℕ} {V W : Submodule ℂ (Fin n → ℂ)} (h : V ≤ W)
    {x : Fin n → ℂ} (hx : x ∈ W) : x - (projectLayer V W x : Fin n → ℂ) ∈ V := by
  let A := euclideanSubspace V
  let B := euclideanSubspace W
  let L := euclideanLayer V W
  let z := coordinates n x
  let r := z - A.starProjection z
  have hA : A.starProjection z ∈ A := A.starProjection_apply_mem z
  have hr : r ∈ L := ⟨A.sub_starProjection_mem_orthogonal z,
    B.sub_mem ((mem_euclideanSubspace W x).mpr hx) (Submodule.map_mono h hA)⟩
  have ho : z - r ∈ Lᗮ := by
    change z - (z-A.starProjection z) ∈ Lᗮ
    rw [sub_sub_cancel]
    exact (Submodule.orthogonal_le (inf_le_left : L ≤ Aᗮ)) (A.le_orthogonal_orthogonal hA)
  have hproj := L.eq_starProjection_of_mem_orthogonal hr ho
  apply (mem_euclideanSubspace V _).mp
  rw [map_sub, projectLayer_coordinate, hproj]
  change z - (z - A.starProjection z) ∈ A
  simpa only [sub_sub_cancel] using hA

variable {K M N : ℕ} {H : CrossLink K M N}

/-- The orthogonal transmit complement along an edge of the flag. -/
noncomputable def orthogonalTransmit (C D : Configuration H) (i : Fin K) : Submodule ℂ (Fin M → ℂ) :=
  orthogonalLayer (C.V i) (D.V i)

/-- The orthogonal receive complement along an edge of the flag. -/
noncomputable def orthogonalReceive (C D : Configuration H) (j : Fin K) : Submodule ℂ (Fin N → ℂ) :=
  orthogonalLayer (C.W j) (D.W j)

/-- The manuscript's cross map `Π_{Wⱼ} Hⱼᵢ | Vᵢ` for the orthogonal layers. -/
noncomputable def orthogonalCrossMap (C D : Configuration H) (j i : Fin K) :
    C.orthogonalTransmit D i →ₗ[ℂ] C.orthogonalReceive D j :=
  ((projectLayer (C.W j) (D.W j)).comp (H j i)).comp (C.orthogonalTransmit D i).subtype

/-- Each projected cross-link map becomes the corresponding algebraic quotient
map under the canonical inclusion of the receive layer into the quotient. -/
theorem orthogonalCrossMap_eq_quotient {C D : Configuration H} (hCD : C.Included D)
    (j i : Fin K) (hij : i ≠ j) :
    ((C.W j).mkQ.domRestrict (C.orthogonalReceive D j)).comp (C.orthogonalCrossMap D j i) =
      C.layerCrossMap (C.orthogonalTransmit D) j i := by
  ext x
  change (C.W j).mkQ (projectLayer (C.W j) (D.W j) (H j i x) : Fin N → ℂ) =
    (C.W j).mkQ (H j i x)
  have hmem : H j i x ∈ D.W j :=
    D.feasible i j hij (Submodule.mem_map_of_mem (orthogonalLayer_le _ _ x.prop))
  symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply LinearMap.mem_ker.mp
  rw [Submodule.ker_mkQ]
  exact sub_projection_mem_lower (hCD.2 j) hmem

private theorem receiveQuotient_injective (C D : Configuration H) (j : Fin K) :
    Function.Injective ((C.W j).mkQ.domRestrict (C.orthogonalReceive D j)) :=
  LinearMap.injective_domRestrict_iff.mpr (by
    rw [Submodule.ker_mkQ]
    exact (orthogonalLayer_disjoint _ _).symm)

private theorem crossImage_quotient {C D : Configuration H} (hCD : C.Included D)
    (U : ∀ i, Submodule ℂ (C.orthogonalTransmit D i)) (j : Fin K) :
    (complexCrossImage (C.orthogonalCrossMap D) U j).map
        ((C.W j).mkQ.domRestrict (C.orthogonalReceive D j)) =
      C.quotientInterference (fun i => (U i).map (C.orthogonalTransmit D i).subtype) j := by
  simp only [complexCrossImage, quotientInterference, Submodule.map_iSup, ← Submodule.map_comp]
  congr 1
  funext i
  simpa only [layerCrossMap] using congrArg (fun f => (U i).map f)
    (orthogonalCrossMap_eq_quotient hCD j i i.prop)

/-- Lemma 3(1) for the actual orthogonal-projection maps. -/
theorem orthogonal_layer_span {C D : Configuration H} (hCD : C.Included D)
    (hD : ∀ j, D.W j = interference H D.V j) (j : Fin K) :
    complexCrossImage (C.orthogonalCrossMap D) (fun _ => ⊤) j = ⊤ := by
  apply Submodule.map_injective_of_injective (receiveQuotient_injective C D j)
  rw [crossImage_quotient hCD]
  simp only [Submodule.map_top, Submodule.range_subtype]
  rw [quotient_layer_span (C := C) (D := D) (C.orthogonalTransmit D)
    (fun i => (orthogonalLayer_sup (hCD.1 i)).symm) hD j, LinearMap.range_domRestrict]
  rw [← orthogonalLayer_sup (hCD.2 j), Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
  rfl

/-- Lemma 3(2) for all complex product subspaces of the actual orthogonal layers. -/
theorem orthogonal_complex_product_inequality {C D : Configuration H} (hCD : C.Included D) {s : ℝ}
    (hC : C.Minimizes s) (U : ∀ i, Submodule ℂ (C.orthogonalTransmit D i)) :
    s * (∑ i, (finrank ℂ (U i) : ℝ)) ≤
      ∑ j, (finrank ℂ (complexCrossImage (C.orthogonalCrossMap D) U j) : ℝ) := by
  let A i := (U i).map (C.orthogonalTransmit D i).subtype
  have hA (i : Fin K) : Disjoint (C.V i) (A i) :=
    (orthogonalLayer_disjoint _ _).mono_right (Submodule.map_subtype_le _ _)
  have h₂ := quotient_complex_product_inequality hC A hA
  have hleft (i : Fin K) : finrank ℂ (A i) = finrank ℂ (U i) :=
    Submodule.finrank_map_subtype_eq _ _
  have hright (j : Fin K) : finrank ℂ (C.quotientInterference A j) =
      finrank ℂ (complexCrossImage (C.orthogonalCrossMap D) U j) := by
    rw [← crossImage_quotient hCD U j]
    exact (Submodule.equivMapOfInjective _ (receiveQuotient_injective C D j) _).finrank_eq.symm
  simp_rw [hleft, hright] at h₂
  exact h₂

/-- Lemma 3(3) for real product subspaces, obtained by realifying the actual
complex-linear orthogonal-projection maps. -/
theorem orthogonal_real_product_inequality {C D : Configuration H} (hCD : C.Included D) {s : ℝ}
    (hC : C.Minimizes s) (U : ∀ i, Submodule ℝ (C.orthogonalTransmit D i)) :
    s * (∑ i, (finrank ℝ (U i) : ℝ)) ≤
      ∑ j, (finrank ℝ (realCrossImage (C.orthogonalCrossMap D) U j) : ℝ) :=
  real_product_of_complex (C.orthogonalCrossMap D) (orthogonal_complex_product_inequality hCD hC) U

/-- Lemma 3 for an edge of the hull flag. The transmit and receive dimensions
are the endpoint differences, and all three conclusions use the orthogonal
projection onto the receive layer. -/
theorem orthogonal_edge_product_subspaces {C D : Configuration H} {p q : DimensionPair M N}
    (hCD : C.Included D) (hp : C.Uniform p) (hq : D.Uniform q)
    (hC : C.Minimizes (edgeSlope p q)) (hD : ∀ j, D.W j = interference H D.V j) :
    (∀ i, finrank ℂ (C.orthogonalTransmit D i) = q.1.val - p.1.val) ∧
    (∀ j, finrank ℂ (C.orthogonalReceive D j) = q.2.val - p.2.val) ∧
    (∀ j, complexCrossImage (C.orthogonalCrossMap D) (fun _ => ⊤) j = ⊤) ∧
    (∀ U : ∀ i, Submodule ℂ (C.orthogonalTransmit D i),
      edgeSlope p q * (∑ i, (finrank ℂ (U i) : ℝ)) ≤
        ∑ j, (finrank ℂ (complexCrossImage (C.orthogonalCrossMap D) U j) : ℝ)) ∧
    (∀ U : ∀ i, Submodule ℝ (C.orthogonalTransmit D i),
      edgeSlope p q * (∑ i, (finrank ℝ (U i) : ℝ)) ≤
        ∑ j, (finrank ℝ (realCrossImage (C.orthogonalCrossMap D) U j) : ℝ)) := by
  refine ⟨?_, ?_, orthogonal_layer_span hCD hD,
    orthogonal_complex_product_inequality hCD hC, orthogonal_real_product_inequality hCD hC⟩
  · intro i
    rw [orthogonalTransmit, orthogonalLayer_finrank (hCD.1 i), hp.1, hq.1]
  · intro j
    rw [orthogonalReceive, orthogonalLayer_finrank (hCD.2 j), hp.2, hq.2]

end InfoTheory.PaperProofs.MimoIcConstantDof.Configuration
