import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.RestrictionPullback
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.SmallEventHyperplane

/-! Hyperplane intersections and pairwise projection estimates on the actual joint law. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory Finset
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2
private abbrev Subspace (m : ℕ) := Submodule (ZMod 2) (Point m)

private noncomputable local instance boostJointSupportFintype (m r k : ℕ) (W : DMC Bool (Fin k)) :
    Fintype (JointSupport (m := m) (r := r) W) := Fintype.ofFinite _

/-- Every hyperplane in dimension `n + 1` admits binary coordinates of dimension `n`. -/
noncomputable def hyperplaneCoordinates {n : ℕ} (H : Hyperplane (n + 1)) : Point n ≃ₗ[ZMod 2] H.val := by
  apply LinearEquiv.ofFinrankEq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hd := H.property
  omega

/-- Three distinct hyperplanes are available in ambient dimension at least two. -/
theorem three_hyperplanes {n : ℕ} (hn : 1 ≤ n) : Nonempty (Fin 3 ↪ Hyperplane (n + 1)) := by
  classical
  letI : Fintype (Hyperplane (n + 1)) := Fintype.ofFinite _
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, card_hyperplane]
  have hp : (2 : ℕ)^2 ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  omega

private theorem hyperplane_inf_finrank {n : ℕ} {H K : Hyperplane (n + 1)} (h : H ≠ K) :
    Module.finrank (ZMod 2) (H.val ⊓ K.val : Subspace (n + 1)) + 1 = n := by
  have hH : Module.finrank (ZMod 2) H.val = n := by have hp := H.property; omega
  have hK : Module.finrank (ZMod 2) K.val = n := by have hp := K.property; omega
  have hSup : H.val < H.val ⊔ K.val := by
    apply lt_of_le_of_ne le_sup_left
    intro hEq
    have hle : K.val ≤ H.val := hEq ▸ le_sup_right
    exact h (Subtype.ext (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm)
  let J : Subspace (n + 1) := H.val ⊓ K.val
  have hDim : Module.finrank (ZMod 2) (H.val ⊔ K.val : Subspace (n + 1)) + Module.finrank (ZMod 2) J =
      Module.finrank (ZMod 2) H.val + Module.finrank (ZMod 2) K.val :=
    Submodule.finrank_sup_add_finrank_inf_eq H.val K.val
  have hBound : Module.finrank (ZMod 2) (H.val ⊔ K.val : Subspace (n + 1)) ≤ n + 1 := by
    have h := Submodule.finrank_le (H.val ⊔ K.val)
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h
  have hStrict : n < Module.finrank (ZMod 2) (H.val ⊔ K.val : Subspace (n + 1)) := by
    simpa only [hH] using Submodule.finrank_lt_finrank_of_lt hSup
  have hSupDim := le_antisymm hBound (Nat.succ_le_of_lt hStrict)
  rw [hSupDim, hH, hK] at hDim
  change Module.finrank (ZMod 2) J + 1 = n
  omega

private theorem restriction_map_comap {m d : ℕ} {U : Subspace m} (e : Point d ≃ₗ[ZMod 2] U)
    (J : Subspace m) (hJ : J ≤ U) :
    (J.comap (U.subtype.comp e.toLinearMap)).map (U.subtype.comp e.toLinearMap) = J := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    have h₁ : (e (e.symm ⟨x, hJ hx⟩) : Point m) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hJ hx⟩)
    exact ⟨e.symm ⟨x, hJ hx⟩, by change (e (e.symm ⟨x, hJ hx⟩) : Point m) ∈ J; rwa [h₁], h₁⟩

private theorem restriction_map_top {m d : ℕ} {U : Subspace m} (e : Point d ≃ₗ[ZMod 2] U) :
    (⊤ : Subspace d).map (U.subtype.comp e.toLinearMap) = U := by
  ext x
  constructor
  · rintro ⟨y, _, rfl⟩
    exact (e y).property
  · intro hx
    exact ⟨e.symm ⟨x, hx⟩, Submodule.mem_top, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩

private theorem restriction_map_finrank {m d : ℕ} {U : Subspace m} (e : Point d ≃ₗ[ZMod 2] U)
    (V : Subspace d) : Module.finrank (ZMod 2) (V.map (U.subtype.comp e.toLinearMap) : Subspace m) =
      Module.finrank (ZMod 2) V := by
  rw [Submodule.map_comp, Submodule.finrank_map_subtype_eq, e.finrank_map_eq]

/-- Distinct hyperplanes meet in a hyperplane within either one's coordinates. -/
noncomputable def intersectionHyperplane {n : ℕ} {H K : Hyperplane (n + 1)} (h : H ≠ K) : Hyperplane n := by
  let e := hyperplaneCoordinates H
  let J : Subspace (n + 1) := H.val ⊓ K.val
  let V := J.comap (H.val.subtype.comp e.toLinearMap)
  refine ⟨V, ?_⟩
  have hm := restriction_map_comap e J inf_le_left
  rw [← restriction_map_finrank e V, hm]
  exact hyperplane_inf_finrank h

/-- The intersection hyperplane maps back to the literal ambient intersection. -/
theorem map_intersectionHyperplane {n : ℕ} {H K : Hyperplane (n + 1)} (h : H ≠ K) :
    (intersectionHyperplane h).val.map (H.val.subtype.comp (hyperplaneCoordinates H).toLinearMap) = H.val ⊓ K.val :=
  restriction_map_comap (hyperplaneCoordinates H) (H.val ⊓ K.val) inf_le_left

/-- The pulled-back observable is measurable on the ambient subspace. -/
theorem supportProjection_restriction_fixed {m d r k : ℕ} (W : DMC Bool (Fin k)) {U : Subspace m}
    (e : Point d ≃ₗ[ZMod 2] U) (f : JointSupport (m := d) (r := r) W → ℝ) :
    supportProjection W (↑U : Set (Point m)) (fun a => f (restrictJointSupport W e a)) =
      fun a => f (restrictJointSupport W e a) := by
  have h := supportProjection_restrict_support W e (⊤ : Subspace d) f
  rwa [restriction_map_top, Submodule.top_coe, supportProjection_univ W f] at h

private theorem supportInner_restrict {m d r k : ℕ} (W : DMC Bool (Fin k)) {U : Subspace m}
    (e : Point d ≃ₗ[ZMod 2] U) (f g : JointSupport (m := d) (r := r) W → ℝ) :
    supportInner W (fun a => f (restrictJointSupport W e a)) (fun a => g (restrictJointSupport W e a)) =
      supportInner W f g := by
  rw [supportInner_eq_sum W (fun a => f (restrictJointSupport W e a)), supportInner_eq_sum W f g]
  exact jointExpectation_restrict_support W e (fun a => f a * g a)

/-- The energy of the ambient intersection projection is the exact energy
of the corresponding lower-dimensional hyperplane projection. -/
theorem supportInner_projection_intersection {n r k : ℕ} (W : DMC Bool (Fin k))
    {H K : Hyperplane (n + 1)} (h : H ≠ K) (f : JointSupport (m := n) (r := r) W → ℝ) :
    supportInner W
      (supportProjection W (↑(H.val ⊓ K.val : Subspace (n + 1)) : Set (Point (n + 1)))
        (fun a => f (restrictJointSupport W (hyperplaneCoordinates H) a)))
      (supportProjection W (↑(H.val ⊓ K.val : Subspace (n + 1)) : Set (Point (n + 1)))
        (fun a => f (restrictJointSupport W (hyperplaneCoordinates H) a))) =
      supportInner W (supportProjection W (↑(intersectionHyperplane h).val : Set (Point n)) f)
        (supportProjection W (↑(intersectionHyperplane h).val : Set (Point n)) f) := by
  rw [← map_intersectionHyperplane h, supportProjection_restrict_support]
  exact supportInner_restrict W (hyperplaneCoordinates H) _ _

/-- Pairwise inner products of observables measurable on two subspaces reduce
to the inner product of their projections onto their intersection. -/
theorem supportInner_eq_intersection {m r k : ℕ} (W : DMC Bool (Fin k)) (H K : Subspace m)
    (f g : JointSupport (m := m) (r := r) W → ℝ)
    (hf : supportProjection W (↑H : Set (Point m)) f = f)
    (hg : supportProjection W (↑K : Set (Point m)) g = g) :
    supportInner W f g = supportInner W (supportProjection W (↑(H ⊓ K : Subspace m) : Set (Point m)) f)
      (supportProjection W (↑(H ⊓ K : Subspace m) : Set (Point m)) g) := by
  let P (U : Subspace m) := supportProjection W (↑U : Set (Point m)) (r := r)
  have hComp (U V : Subspace m) (a : JointSupport (m := m) (r := r) W → ℝ) :
      P U (P V a) = P (U ⊓ V) a := by
    dsimp [P]
    rw [supportProjection_comp]
  change supportInner W f g = supportInner W (P (H ⊓ K) f) (P (H ⊓ K) g)
  calc
    _ = supportInner W (P H f) (P K g) := by rw [hf, hg]
    _ = supportInner W f (P H (P K g)) := supportInner_projection W _ _ _
    _ = supportInner W f (P (H ⊓ K) g) := by rw [hComp]
    _ = _ := by
      rw [supportInner_projection W, hComp, inf_idem]

/-- Weighted Cauchy–Schwarz for the actual positive joint support. -/
theorem supportInner_le_sqrt_mul_sqrt {m r k : ℕ} (W : DMC Bool (Fin k))
    (f g : JointSupport (m := m) (r := r) W → ℝ) :
    supportInner W f g ≤ Real.sqrt (supportInner W f f) * Real.sqrt (supportInner W g g) := by
  classical
  let w (a : JointSupport (m := m) (r := r) W) := Real.sqrt (jointAtom W a.val)
  have hw (a : JointSupport (m := m) (r := r) W) : w a * w a = jointAtom W a.val :=
    (pow_two (w a)).symm.trans (Real.sq_sqrt (jointAtom_nonneg W a.val))
  have hMul (f g : JointSupport (m := m) (r := r) W → ℝ) (a : JointSupport (m := m) (r := r) W) :
      (w a * f a) * (w a * g a) = jointAtom W a.val * (f a * g a) := by
    rw [mul_mul_mul_comm, hw]
  have h := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (JointSupport (m := m) (r := r) W))
    (fun a => w a * f a) (fun a => w a * g a)
  simp only [pow_two, hMul] at h
  rw [supportInner_eq_sum W f g, supportInner_eq_sum W f f, supportInner_eq_sum W g g]
  exact h

run_cmd do
  for result in #[``three_hyperplanes, ``map_intersectionHyperplane, ``supportProjection_restriction_fixed,
      ``supportInner_projection_intersection, ``supportInner_eq_intersection, ``supportInner_le_sqrt_mul_sqrt] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
