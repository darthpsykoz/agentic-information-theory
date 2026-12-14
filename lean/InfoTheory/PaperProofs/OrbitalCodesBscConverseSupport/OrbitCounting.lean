import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.MaximumLikelihood
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index

/-! Orbit size and uniform averaging for coordinate permutation codes. -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open InfoTheory
open InfoTheory.Problems.OrbitalCodesCapacity
open InfoTheory.Known.Certificates.OrbitalCodesCapacity
open scoped BigOperators

variable {n : ℕ}

noncomputable local instance subgroupFintype {A : Type*} [Group A] [Finite A] (H : Subgroup A) :
    Fintype H :=
  Fintype.ofFinite H

local instance coordinateAction : MulAction (Equiv.Perm (Fin n)) (Fin n → Bool) where
  smul g v := v ∘ g.symm
  one_smul _ := rfl
  mul_smul g h v := by
    funext i
    change v (((g*h)⁻¹) i) = v (h⁻¹ (g⁻¹ i))
    rw [mul_inv_rev, Equiv.Perm.mul_apply]

private theorem orbit_eq_orbitCode (v : Fin n → Bool) (G : Subgroup (Equiv.Perm (Fin n))) :
    MulAction.orbit G v = (orbitCode v G : Set (Fin n → Bool)) := by
  ext w
  constructor
  · rintro ⟨g, rfl⟩
    exact mem_orbitCode.mpr ⟨↑(g⁻¹), (g⁻¹).property, rfl⟩
  · rintro hw
    obtain ⟨g,hg,rfl⟩ := mem_orbitCode.mp hw
    refine ⟨(⟨g,hg⟩ : G)⁻¹, ?_⟩
    change v ∘ g⁻¹.symm = _
    rw [Equiv.Perm.inv_def, Equiv.symm_symm]

/-- The codebook size is the index of the word stabilizer inside the
permutation subgroup. -/
theorem orbitCode_card_eq_relIndex (v : Fin n → Bool) (G : Subgroup (Equiv.Perm (Fin n))) :
    (orbitCode v G).card = (MulAction.stabilizer (Equiv.Perm (Fin n)) v).relIndex G := by
  classical
  rw [Subgroup.relIndex, MulAction.stabilizer_subgroupOf, MulAction.index_stabilizer]
  simp [orbit_eq_orbitCode]

/-- Passing to a subgroup can shrink the orbit by at most its relative index. -/
theorem orbitCode_card_le_relIndex_mul (v : Fin n → Bool)
    {J G : Subgroup (Equiv.Perm (Fin n))} (hJG : J ≤ G) :
    (orbitCode v G).card ≤ J.relIndex G * (orbitCode v J).card := by
  let S := MulAction.stabilizer (Equiv.Perm (Fin n)) v
  rw [orbitCode_card_eq_relIndex, orbitCode_card_eq_relIndex]
  change S.relIndex G ≤ J.relIndex G * S.relIndex J
  rw [mul_comm, show S.relIndex J = S.relIndex (J ⊓ G) by rw [inf_of_le_left hJG],
    Subgroup.relIndex_inf_mul_relIndex]
  have hn : (S ⊓ J).relIndex G ≠ 0 := by
    intro hz
    have hcard := Subgroup.relIndex_mul_card (S ⊓ J) G
    rw [hz, zero_mul] at hcard
    exact (Nat.card_pos (α := G)).ne' hcard.symm
  exact Subgroup.relIndex_le_of_le_left inf_le_left hn

/-- The exact ratio for a normal subgroup, using the normal subgroup joined
with the stabilizer inside the parent group. -/
theorem orbitCode_card_normal_mul (v : Fin n → Bool)
    {K G : Subgroup (Equiv.Perm (Fin n))} (hKG : K ≤ G) [(K.subgroupOf G).Normal] :
    (orbitCode v G).card =
      ((K.subgroupOf G) ⊔ MulAction.stabilizer G v).index * (orbitCode v K).card := by
  classical
  let T := K.subgroupOf G
  let H := T ⊔ MulAction.stabilizer G v
  let S := MulAction.stabilizer G v
  have horbit : MulAction.orbit H v = MulAction.orbit K v := by
    ext w
    constructor
    · rintro ⟨g, rfl⟩
      have hg : (g : G) ∈ T ⊔ S := g.property
      obtain ⟨a,ha,b,hb,hab⟩ := Subgroup.mem_sup_of_normal_left.mp hg
      have hb' : b • v = v := hb
      have ha' : ((a : G) : Equiv.Perm (Fin n)) ∈ K := ha
      let k : K := ⟨a,ha'⟩
      refine ⟨k, ?_⟩
      change a • v = (g : G) • v
      rw [← hab, mul_smul, hb']
    · rintro ⟨k, rfl⟩
      let g : G := ⟨k,hKG k.property⟩
      have hg : g ∈ T := k.property
      exact ⟨⟨g,(show T ≤ H from le_sup_left) hg⟩,rfl⟩
  have hHK : S ≤ H := le_sup_right
  have hS : S.relIndex H = (orbitCode v K).card := by
    rw [Subgroup.relIndex, MulAction.stabilizer_subgroupOf, MulAction.index_stabilizer, horbit]
    simp [orbit_eq_orbitCode]
  rw [orbitCode_card_eq_relIndex, Subgroup.relIndex, MulAction.stabilizer_subgroupOf]
  change S.index = H.index * (orbitCode v K).card
  rw [← hS, mul_comm, Subgroup.relIndex_mul_index hHK]

private theorem codeOrbit_fiber_card (v : Fin n → Bool) (G : Subgroup (Equiv.Perm (Fin n)))
    {x : Fin n → Bool} (hx : x ∈ orbitCode v G) :
    ((Finset.univ : Finset G).filter fun g => g • v = x).card =
      Fintype.card (MulAction.stabilizer G v) := by
  classical
  have hx' : x ∈ MulAction.orbit G v := by rw [orbit_eq_orbitCode]; exact hx
  obtain ⟨g,hg⟩ := hx'
  let fiber := (Finset.univ : Finset G).filter fun h => h • v = x
  have he : fiber ≃ MulAction.stabilizer G v := by
    refine ⟨fun h => ⟨g⁻¹ * h, ?_⟩, fun h => ⟨g * h, ?_⟩, ?_, ?_⟩
    · have hh := (Finset.mem_filter.mp h.property).2
      change (g⁻¹*(h : G)) • v = v
      rw [mul_smul, hh, ← hg, inv_smul_smul]
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hh : (h : G) • v = v := h.property
      rw [mul_smul, hh]
      exact hg
    · intro h
      apply Subtype.ext
      change g * (g⁻¹ * (h : G)) = _
      simp
    · intro h
      apply Subtype.ext
      change g⁻¹ * (g * (h : G)) = _
      simp
  change fiber.card = _
  rw [← Fintype.card_coe fiber]
  exact Fintype.card_congr he

/-- A uniform random coordinate permutation induces the uniform law on
the distinct codewords of its orbit. -/
theorem sum_over_group_eq_stabilizer_mul_orbit (v : Fin n → Bool)
    (G : Subgroup (Equiv.Perm (Fin n))) (f : (Fin n → Bool) → ℝ) :
    (∑ g : G, f (g • v)) =
      (Fintype.card (MulAction.stabilizer G v) : ℝ) * ∑ x ∈ orbitCode v G, f x := by
  classical
  have hmem (g : G) : g • v ∈ orbitCode v G := by
    change g • v ∈ (orbitCode v G : Set (Fin n → Bool))
    rw [← orbit_eq_orbitCode]
    exact ⟨g,rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to (fun g _ => hmem g), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have he :
      (∑ g ∈ (Finset.univ : Finset G).filter (fun g => g • v = x), f (g • v)) =
      ∑ _ ∈ (Finset.univ : Finset G).filter (fun g => g • v = x), f x :=
    Finset.sum_congr rfl (fun g hg => congrArg f (Finset.mem_filter.mp hg).2)
  rw [he, Finset.sum_const, codeOrbit_fiber_card v G hx, nsmul_eq_mul]

private def translatedDecoder (g : Equiv.Perm (Fin n)) (D : (Fin n → Bool) → (Fin n → Bool)) :
    (Fin n → Bool) → (Fin n → Bool) := fun y => g⁻¹ • D (g • y)

private theorem errAt_translated (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : Equiv.Perm (Fin n)) (D : (Fin n → Bool) → (Fin n → Bool)) (x : Fin n → Bool) :
    errAt p hp0 hp1 (translatedDecoder g D) x = errAt p hp0 hp1 D (g • x) := by
  classical
  let W := (bsc p hp0 hp1).power n
  let e := compPerm g.symm
  unfold errAt
  rw [← Equiv.sum_comp e (fun y => if D y ≠ g • x then W.trans (g • x) y else 0)]
  apply Finset.sum_congr rfl
  intro y _
  change (if g⁻¹ • D (g • y) ≠ x then W.trans x y else 0) =
    if D (g • y) ≠ g • x then W.trans (g • x) (g • y) else 0
  have ht : W.trans (g • x) (g • y) = W.trans x y :=
    power_trans_comp_perm p hp0 hp1 x y g.symm
  rw [ht]
  have he : g⁻¹ • D (g • y) = x ↔ D (g • y) = g • x := by
    constructor
    · intro he
      simpa only [smul_inv_smul] using congrArg (g • ·) he
    · intro he
      simpa only [inv_smul_smul] using congrArg (g⁻¹ • ·) he
  exact if_congr (not_congr he) rfl rfl

/-- Success on an orbit cannot increase upon enlarging the permutation
subgroup. This compares uniform distributions on distinct codewords. -/
theorem codeSuccess_subgroup_mono (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : Fin n → Bool) {J G : Subgroup (Equiv.Perm (Fin n))} (hJG : J ≤ G) :
    1 - codeMinError p hp0 hp1 (orbitCode v G) ≤ 1 - codeMinError p hp0 hp1 (orbitCode v J) := by
  classical
  apply sub_le_sub_left
  obtain ⟨D,hD⟩ := exists_decoder_eq_codeMinError p hp0 hp1 (orbitCode v G)
  let C := orbitCode v J
  let E := orbitCode v G
  let err := errAt p hp0 hp1 D
  let c : ℝ := C.card
  let e : ℝ := E.card
  let m : ℝ := Fintype.card G
  let k : ℝ := Fintype.card (MulAction.stabilizer G v)
  have hc : 0 < c := Nat.cast_pos.mpr (orbitCode_nonempty v J).card_pos
  have he : 0 < e := Nat.cast_pos.mpr (orbitCode_nonempty v G).card_pos
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hk : m = k * e := by
    have h := sum_over_group_eq_stabilizer_mul_orbit v G (fun _ => 1)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using h
  have hsum (x : Fin n → Bool) (hx : x ∈ C) :
      (∑ g : G, err (g • x)) = k * ∑ z ∈ E, err z := by
    have hx' : x ∈ MulAction.orbit G v := by
      rw [orbit_eq_orbitCode]
      obtain ⟨a,ha,rfl⟩ := mem_orbitCode.mp hx
      exact mem_orbitCode.mpr ⟨a,hJG ha,rfl⟩
    obtain ⟨g₀,rfl⟩ := hx'
    simp_rw [← mul_smul]
    exact (Equiv.sum_comp (Equiv.mulRight g₀) (fun g : G => err (g • v))).trans
      (sum_over_group_eq_stabilizer_mul_orbit v G err)
  have hside : m * codeMinError p hp0 hp1 C ≤
      ∑ g : G, codeAvgError p hp0 hp1 C (translatedDecoder g D) := by
    have h := Finset.sum_le_sum fun (g : G) (_ : g ∈ Finset.univ) =>
      codeMinError_le p hp0 hp1 C (translatedDecoder g D)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
  have heval : (∑ g : G, codeAvgError p hp0 hp1 C (translatedDecoder g D)) =
      m * codeAvgError p hp0 hp1 E D := by
    simp_rw [codeAvgError_eq, errAt_translated]
    change (∑ g : G, (1 / c) * ∑ x ∈ C, err (g • x)) = m*((1 / e) * ∑ x ∈ E, err x)
    rw [← Finset.mul_sum, Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun x hx => hsum x hx)]
    rw [Finset.sum_const, nsmul_eq_mul, hk]
    field_simp [hc.ne', he.ne']
    rfl
  rw [heval, hD] at hside
  exact (mul_le_mul_iff_right₀ hm).mp hside

/-- A subgroup code lower-bounds the parent success after division by the
relative index. -/
theorem codeSuccess_group_enlargement (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : Fin n → Bool) {J G : Subgroup (Equiv.Perm (Fin n))} (hJG : J ≤ G) :
    (1 - codeMinError p hp0 hp1 (orbitCode v J)) / (J.relIndex G : ℝ) ≤
      1 - codeMinError p hp0 hp1 (orbitCode v G) := by
  have hsub : orbitCode v J ⊆ orbitCode v G := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := mem_orbitCode.mp hx
    exact mem_orbitCode.mpr ⟨g,hJG hg,rfl⟩
  have hcount := orbitCode_card_le_relIndex_mul v hJG
  have hsizeJ : 0 < ((orbitCode v J).card : ℝ) :=
    Nat.cast_pos.mpr (orbitCode_nonempty v J).card_pos
  have hindex : 0 < (J.relIndex G : ℝ) := by
    apply Nat.cast_pos.mpr
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, zero_mul] at hcount
    exact (orbitCode_nonempty v G).card_pos.not_ge hcount
  have h1 := codeSuccess_enlargement p hp0 hp1 (orbitCode_nonempty v J)
    (orbitCode_nonempty v G) hsub
  have h2 : (orbitCode v G).card * (1 - codeMinError p hp0 hp1 (orbitCode v G)) ≤
      ((J.relIndex G : ℝ) * (orbitCode v J).card) * (1 - codeMinError p hp0 hp1 (orbitCode v G)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcount)
      (sub_nonneg.mpr (codeMinError_le_one p hp0 hp1 _))
  apply (div_le_iff₀ hindex).mpr
  apply (mul_le_mul_iff_right₀ hsizeJ).mp
  convert h1.trans h2 using 1 <;> ring

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
