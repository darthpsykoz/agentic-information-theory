import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! Finite binary outer CSS ensembles and their logical hit sets. -/

open scoped BigOperators
open Set

namespace InfoTheory.PaperProofs.CssStabilizerGvBarriers

abbrev BitVector (m : ℕ) := Fin m → ZMod 2
abbrev BitSubspace (m : ℕ) := Submodule (ZMod 2) (BitVector m)

private def dotForm (m : ℕ) : LinearMap.BilinForm (ZMod 2) (BitVector m) :=
  dotProductBilin (ZMod 2) (ZMod 2)

private theorem dotForm_nondegenerate (m : ℕ) : (dotForm m).Nondegenerate := by
  constructor
  · intro x hx
    ext i
    have h := hx (Pi.single i 1)
    change x ⬝ᵥ Pi.single i 1 = 0 at h
    simpa using h
  · intro x hx
    ext i
    have h := hx (Pi.single i 1)
    change Pi.single i 1 ⬝ᵥ x = 0 at h
    simpa using h

private theorem dotForm_refl (m : ℕ) : (dotForm m).IsRefl := by
  intro x y h
  change x ⬝ᵥ y = 0 at h
  change y ⬝ᵥ x = 0
  rwa [dotProduct_comm]

/-- Orthogonality is with respect to the standard dot product over `𝔽₂`. -/
def bitDual {m : ℕ} (U : BitSubspace m) : BitSubspace m :=
  (dotForm m).orthogonal U

private theorem bitDual_dim {m : ℕ} (U : BitSubspace m) :
    Module.finrank (ZMod 2) (bitDual U) = m - Module.finrank (ZMod 2) U := by
  rw [bitDual, LinearMap.BilinForm.finrank_orthogonal (dotForm_nondegenerate m)]
  simp

private theorem bitDual_bitDual {m : ℕ} (U : BitSubspace m) : bitDual (bitDual U) = U :=
  LinearMap.BilinForm.orthogonal_orthogonal (dotForm_nondegenerate m) (dotForm_refl m) U

/-- The ensemble in Lemma 2 consists of all orthogonal pairs with the
specified dimensions. -/
def OuterCSS (m mX mZ : ℕ) :=
  {P : BitSubspace m × BitSubspace m //
    Module.finrank (ZMod 2) P.1 = mX ∧ Module.finrank (ZMod 2) P.2 = mZ ∧ P.1 ≤ bitDual P.2}

/-- The nontrivial (X)-logical inputs for an outer CSS code. -/
def xHitSet {m mX mZ : ℕ} (P : OuterCSS m mX mZ) : Set (BitVector m) :=
  (bitDual P.val.2 : Set (BitVector m)) \ (P.val.1 : Set (BitVector m))

/-- The nontrivial (Z)-logical inputs for an outer CSS code. -/
def zHitSet {m mX mZ : ℕ} (P : OuterCSS m mX mZ) : Set (BitVector m) :=
  (bitDual P.val.1 : Set (BitVector m)) \ (P.val.2 : Set (BitVector m))

private theorem subspace_card {m : ℕ} (U : BitSubspace m) :
    (U : Set (BitVector m)).ncard = 2 ^ Module.finrank (ZMod 2) U := by
  change Nat.card U = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

/-- The exact fixed cardinalities of the two hit sets in Lemma 2. -/
theorem outerCSS_hit_card {m mX mZ : ℕ} (P : OuterCSS m mX mZ) :
    (xHitSet P).ncard = 2 ^ (m - mZ) - 2 ^ mX ∧
    (zHitSet P).ncard = 2 ^ (m - mX) - 2 ^ mZ := by
  have hx : P.val.2 ≤ bitDual P.val.1 := by
    have h := (dotForm m).orthogonal_le P.property.2.2
    change bitDual (bitDual P.val.2) ≤ bitDual P.val.1 at h
    rw [bitDual_bitDual] at h
    exact h
  constructor
  · rw [xHitSet, Set.ncard_sdiff P.property.2.2, subspace_card, subspace_card,
      bitDual_dim, P.property.1, P.property.2.1]
  · rw [zHitSet, Set.ncard_sdiff hx, subspace_card, subspace_card,
      bitDual_dim, P.property.1, P.property.2.1]

/-- Either CSS logical hit set is a subset of the nonzero vectors. -/
theorem outerCSS_hit_nonzero {m mX mZ : ℕ} (P : OuterCSS m mX mZ) :
    xHitSet P ⊆ {0}ᶜ ∧ zHitSet P ⊆ {0}ᶜ := by
  constructor
  · intro x hx
    simpa using fun h : x = 0 => hx.2 (h.symm ▸ P.val.1.zero_mem)
  · intro x hx
    simpa using fun h : x = 0 => hx.2 (h.symm ▸ P.val.2.zero_mem)

private theorem hit_card_lt_universe {m mX mZ K : ℕ} (hsplit : mX + mZ = m - K)
    (hK : K < m) : 2 ^ (m - mZ) - 2 ^ mX < 2 ^ m - 1 := by
  have hpos (n : ℕ) : 0 < (2 : ℕ) ^ n := by positivity
  by_cases hz : mZ = 0
  · have hx : 0 < mX := by omega
    have h := Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hx
    have hle : 2 ^ mX ≤ (2 : ℕ) ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hz, Nat.sub_zero]
    simp only [pow_zero] at h
    omega
  · have hzm : mZ ≤ m := by omega
    have h := Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (show m - mZ < m by omega)
    have hxpos := hpos mX
    have hzpos := hpos (m - mZ)
    omega

/-- The corrected strictness condition in Lemma 2. Each actual CSS hit
set is a proper subset of the nonzero vectors if the code has a stabilizer. -/
theorem outerCSS_hit_card_strict {m mX mZ K : ℕ} (P : OuterCSS m mX mZ)
    (hsplit : mX + mZ = m - K) (hK : K < m) :
    (xHitSet P).ncard < 2 ^ m - 1 ∧ (zHitSet P).ncard < 2 ^ m - 1 := by
  obtain ⟨hx, hz⟩ := outerCSS_hit_card P
  rw [hx, hz]
  exact ⟨hit_card_lt_universe hsplit hK, hit_card_lt_universe (by omega) hK⟩

/-- At (K=m), both stabilizer subspaces vanish and every nonzero vector is hit. -/
theorem outerCSS_full_hit_sets {m : ℕ} (P : OuterCSS m 0 0) :
    xHitSet P = {0}ᶜ ∧ zHitSet P = {0}ᶜ := by
  have hx : P.val.1 = ⊥ := Submodule.finrank_eq_zero.mp P.property.1
  have hz : P.val.2 = ⊥ := Submodule.finrank_eq_zero.mp P.property.2.1
  constructor <;> ext v <;> simp [xHitSet, zHitSet, hx, hz, bitDual]

private def mapOuterCSS {m mX mZ : ℕ} (g : BitVector m ≃ₗ[ZMod 2] BitVector m)
    (P : OuterCSS m mX mZ) : OuterCSS m mX mZ := by
  let D := (bitDual P.val.2).map g.toLinearMap
  refine ⟨⟨P.val.1.map g.toLinearMap, bitDual D⟩, ?_, ?_, ?_⟩
  · rw [g.finrank_map_eq, P.property.1]
  · have hdim : Module.finrank (ZMod 2) P.val.2 ≤ m := by
      simpa using Submodule.finrank_le P.val.2
    rw [bitDual_dim, show Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) (bitDual P.val.2)
      from g.finrank_map_eq _, bitDual_dim, Nat.sub_sub_self hdim, P.property.2.1]
  · rw [bitDual_bitDual]
    exact Submodule.map_mono P.property.2.2

private theorem mapOuterCSS_inverse {m mX mZ : ℕ} (g : BitVector m ≃ₗ[ZMod 2] BitVector m)
    (P : OuterCSS m mX mZ) : mapOuterCSS g.symm (mapOuterCSS g P) = P := by
  apply Subtype.ext
  have h (U : BitSubspace m) : (U.map g.toLinearMap).map g.symm.toLinearMap = U := by
    rw [← Submodule.map_comp]
    have hr : g.symm.toLinearMap.comp g.toLinearMap = LinearMap.id := by ext x; simp
    rw [hr, Submodule.map_id]
  apply Prod.ext
  · exact h _
  · change bitDual ((bitDual (bitDual ((bitDual P.val.2).map g.toLinearMap))).map
        g.symm.toLinearMap) = P.val.2
    rw [bitDual_bitDual, h, bitDual_bitDual]

/-- The action on the actual outer CSS ensemble, represented by mapping
the nested spaces `T_X ≤ T_Z^⊥` and then dualizing the larger one. -/
def outerCSSPermutation {m mX mZ : ℕ} (g : BitVector m ≃ₗ[ZMod 2] BitVector m) :
    OuterCSS m mX mZ ≃ OuterCSS m mX mZ where
  toFun := mapOuterCSS g
  invFun := mapOuterCSS g.symm
  left_inv := mapOuterCSS_inverse g
  right_inv := mapOuterCSS_inverse g.symm

/-- The actual (X)-logical hit set is transported by the ambient
linear equivalence, including at the (K=m) boundary. -/
theorem outerCSSPermutation_xHit_iff {m mX mZ : ℕ}
    (g : BitVector m ≃ₗ[ZMod 2] BitVector m) (P : OuterCSS m mX mZ) (x : BitVector m) :
    g x ∈ xHitSet (outerCSSPermutation g P) ↔ x ∈ xHitSet P := by
  have h (U : BitSubspace m) : g x ∈ U.map g.toLinearMap ↔ x ∈ U := by
    rw [Submodule.mem_map]
    exact ⟨fun ⟨y, hy, hxy⟩ => g.injective hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  change (g x ∈ bitDual (bitDual ((bitDual P.val.2).map g.toLinearMap)) ∧
    g x ∉ P.val.1.map g.toLinearMap) ↔ x ∈ bitDual P.val.2 ∧ x ∉ P.val.1
  rw [bitDual_bitDual, h, h]

private theorem sumExtend_left {m : ℕ} {ι : Type*} {v : ι → BitVector m}
    (hv : LinearIndependent (ZMod 2) v) (i : ι) :
    Module.Basis.sumExtend hv (Sum.inl i) = v i := by
  unfold Module.Basis.sumExtend
  rw [Module.Basis.reindex_apply]
  simp only [Module.Basis.coe_extend]
  rfl

private theorem extend_independent_transport {m : ℕ} {ι : Type*} [Fintype ι]
    {v w : ι → BitVector m} (hv : LinearIndependent (ZMod 2) v)
    (hw : LinearIndependent (ZMod 2) w) :
    ∃ g : BitVector m ≃ₗ[ZMod 2] BitVector m, ∀ i, g (v i) = w i := by
  classical
  let b := Module.Basis.sumExtend hv
  let c := Module.Basis.sumExtend hw
  let _ := Fintype.ofFinite (Module.Basis.sumExtendIndex hv)
  let _ := Fintype.ofFinite (Module.Basis.sumExtendIndex hw)
  have hb := Module.finrank_eq_card_basis b
  have hc := Module.finrank_eq_card_basis c
  simp only [Fintype.card_sum] at hb hc
  have he : Fintype.card (Module.Basis.sumExtendIndex hv) =
      Fintype.card (Module.Basis.sumExtendIndex hw) := by omega
  let e := Equiv.sumCongr (Equiv.refl ι) (Fintype.equivOfCardEq he)
  refine ⟨b.equiv c e, fun i => ?_⟩
  change b.equiv c e (v i) = w i
  rw [← sumExtend_left hv i, ← sumExtend_left hw i]
  rw [Module.Basis.equiv_apply]
  rfl

private theorem binary_pair_independent {m : ℕ} {x y : BitVector m}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    LinearIndependent (ZMod 2) (Fin.cons x (fun _ : Fin 1 => y)) := by
  rw [linearIndependent_fin2]
  refine ⟨hy, fun a => ?_⟩
  change a • y ≠ x
  have ha : a = 0 ∨ a = 1 := by
    have hlt := ZMod.val_lt a
    have hv : a.val = 0 ∨ a.val = 1 := by omega
    exact hv.imp (fun h => ZMod.val_injective 2 (by simpa using h))
      (fun h => ZMod.val_injective 2 (by simpa [ZMod.val_one_eq_one_mod] using h))
  rcases ha with rfl | rfl
  · simpa only [zero_smul] using hx.symm
  · simpa only [one_smul] using hxy.symm

/-- The number of outer codes hitting the two given vectors. Dividing by
the total ensemble cardinality gives the uniform two-hit probability. -/
noncomputable def xPairHitCount (m mX mZ : ℕ) (x y : BitVector m) : ℕ :=
  Nat.card {P : OuterCSS m mX mZ // x ∈ xHitSet P ∧ y ∈ xHitSet P}

/-- The two-hit incidence count is constant on the distinct nonzero pairs
in the actual uniform outer CSS ensemble. -/
theorem outerCSS_pair_hit_invariant {m : ℕ} (mX mZ : ℕ) {x y x' y' : BitVector m}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (hx' : x' ≠ 0) (hy' : y' ≠ 0) (hxy' : x' ≠ y') :
    xPairHitCount m mX mZ x y = xPairHitCount m mX mZ x' y' := by
  obtain ⟨g, hg⟩ := extend_independent_transport (binary_pair_independent hx hy hxy)
    (binary_pair_independent hx' hy' hxy')
  have hgx : g x = x' := hg 0
  have hgy : g y = y' := hg 1
  apply Nat.card_congr ((outerCSSPermutation g).subtypeEquiv fun P => ?_)
  rw [← hgx, ← hgy, outerCSSPermutation_xHit_iff, outerCSSPermutation_xHit_iff]

run_cmd do
  for result in #[``bitDual, ``OuterCSS, ``xHitSet, ``zHitSet,
      ``outerCSS_hit_card, ``outerCSS_hit_nonzero, ``outerCSS_hit_card_strict, ``outerCSS_full_hit_sets,
      ``outerCSSPermutation, ``outerCSSPermutation_xHit_iff,
      ``xPairHitCount, ``outerCSS_pair_hit_invariant] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CssStabilizerGvBarriers
