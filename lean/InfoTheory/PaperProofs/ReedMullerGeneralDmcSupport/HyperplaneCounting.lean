import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.RestrictionDimension

/-! Counting binary hyperplanes and those that contain a prescribed subspace. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open scoped BigOperators
open Module

private abbrev Point (m : ℕ) := Fin m → ZMod 2

/-- A linear subspace of codimension one. -/
abbrev Hyperplane (m : ℕ) := {H : Submodule (ZMod 2) (Point m) // finrank (ZMod 2) H + 1 = m}

private abbrev Dual (m : ℕ) := Point m →ₗ[ZMod 2] ZMod 2

private theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert

private theorem surjective_dual_of_ne_zero {m : ℕ} {f : Dual m} (hf : f ≠ 0) :
    Function.Surjective f := by
  have heb : ∃ x, f x ≠ 0 := by
    by_contra! h
    apply hf
    apply LinearMap.ext
    intro x
    exact h x
  obtain ⟨x, hx⟩ := heb
  intro b
  rcases bit_cases b with rfl | rfl
  · exact ⟨0, map_zero f⟩
  · exact ⟨x, (bit_cases (f x)).resolve_left hx⟩

private noncomputable def kernelHyperplane {m : ℕ} (f : {f : Dual m // f ≠ 0}) :
    Hyperplane m := by
  refine ⟨f.val.ker, ?_⟩
  have h := f.val.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (surjective_dual_of_ne_zero f.property), finrank_top,
    finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, add_comm] at h
  exact h

private theorem kernelHyperplane_injective (m : ℕ) : Function.Injective (kernelHyperplane (m := m)) := by
  intro f g h
  have hk : f.val.ker = g.val.ker := congrArg Subtype.val h
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rcases bit_cases (f.val x) with h0 | h1
  · rw [h0]
    have hx : x ∈ g.val.ker := hk ▸ LinearMap.mem_ker.mpr h0
    exact (LinearMap.mem_ker.mp hx).symm
  · rw [h1]
    refine ((bit_cases (g.val x)).resolve_left ?_).symm
    intro h0
    have hx : x ∈ f.val.ker := hk.symm ▸ LinearMap.mem_ker.mpr h0
    exact one_ne_zero (h1.symm.trans (LinearMap.mem_ker.mp hx))

private theorem kernelHyperplane_surjective (m : ℕ) : Function.Surjective (kernelHyperplane (m := m)) := by
  intro H
  let U := H.val
  have hdim := U.finrank_quotient_add_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  have hq : finrank (ZMod 2) ((Point m) ⧸ U) = finrank (ZMod 2) (ZMod 2) := by
    rw [finrank_self]
    have hH := H.property
    change finrank (ZMod 2) U + 1 = m at hH
    omega
  let e := LinearEquiv.ofFinrankEq ((Point m) ⧸ U) (ZMod 2) hq
  let f := e.toLinearMap.comp U.mkQ
  have hs : Function.Surjective f := e.surjective.comp U.mkQ_surjective
  have hf : f ≠ 0 := by
    intro hf
    obtain ⟨x, hx⟩ := hs 1
    exact one_ne_zero (hx.symm.trans (by simp [hf]))
  refine ⟨⟨f, hf⟩, Subtype.ext ?_⟩
  change f.ker = U
  rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]

private noncomputable def hyperplaneEquivDual (m : ℕ) : {f : Dual m // f ≠ 0} ≃ Hyperplane m :=
  Equiv.ofBijective kernelHyperplane ⟨kernelHyperplane_injective m, kernelHyperplane_surjective m⟩

private theorem card_linearForms {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] :
    Nat.card (V →ₗ[ZMod 2] ZMod 2) = 2 ^ finrank (ZMod 2) V := by
  let e := (Module.finBasis (ZMod 2) V).constr (ZMod 2) (M' := ZMod 2)
  rw [← Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]

private theorem card_nonzero_linearForms {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] :
    Nat.card {f : V →ₗ[ZMod 2] ZMod 2 // f ≠ 0} = 2 ^ finrank (ZMod 2) V - 1 := by
  classical
  let e := (Module.finBasis (ZMod 2) V).constr (ZMod 2) (M' := ZMod 2)
  let _ : Fintype (V →ₗ[ZMod 2] ZMod 2) := Fintype.ofEquiv _ e.toEquiv
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = 0),
    ← Nat.card_eq_fintype_card (α := V →ₗ[ZMod 2] ZMod 2), card_linearForms]
  have h : Fintype.card {x : V →ₗ[ZMod 2] ZMod 2 // x = 0} = 1 := by
    have hUnique : Unique {x : V →ₗ[ZMod 2] ZMod 2 // x = 0} :=
      ⟨⟨⟨0, rfl⟩⟩, fun x => Subtype.ext x.property⟩
    exact Fintype.card_unique
  rw [h]

/-- There are exactly `2^m - 1` binary linear hyperplanes. -/
theorem card_hyperplane (m : ℕ) : Nat.card (Hyperplane m) = 2^m - 1 := by
  rw [← Nat.card_congr (hyperplaneEquivDual m), card_nonzero_linearForms,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private noncomputable def throughEquivQuotientDual {m : ℕ} (L : Submodule (ZMod 2) (Point m)) :
    {g : ((Point m) ⧸ L) →ₗ[ZMod 2] ZMod 2 // g ≠ 0} ≃ {H : Hyperplane m // L ≤ H.val} := by
  let toDual (g : {g : ((Point m) ⧸ L) →ₗ[ZMod 2] ZMod 2 // g ≠ 0}) : {f : Dual m // f ≠ 0} :=
    ⟨g.val.comp L.mkQ, fun h => g.property (LinearMap.ext fun x => by
      obtain ⟨a, rfl⟩ := L.mkQ_surjective x
      exact LinearMap.congr_fun h a)⟩
  let fromDual (g : {f : Dual m // f ≠ 0}) (hg : L ≤ g.val.ker) :
      {g : ((Point m) ⧸ L) →ₗ[ZMod 2] ZMod 2 // g ≠ 0} :=
    ⟨L.liftQ g.val hg, fun h => g.property (LinearMap.ext fun a => by
      have h' := LinearMap.congr_fun h (L.mkQ a)
      simpa using h')⟩
  let e := hyperplaneEquivDual m
  refine ⟨fun g => ⟨e (toDual g), ?_⟩, fun H => fromDual (e.symm H.val) ?_, ?_, ?_⟩
  · change L ≤ (toDual g).val.ker
    intro x hx
    change g.val (L.mkQ x) = 0
    have hx' : x ∈ L.mkQ.ker := by rwa [Submodule.ker_mkQ]
    rw [LinearMap.mem_ker.mp hx', map_zero]
  · have h := congrArg Subtype.val (e.apply_symm_apply H.val)
    change (e.symm H.val).val.ker = H.val.val at h
    exact h ▸ H.property
  · intro g
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := L.mkQ_surjective x
    change (L.liftQ (e.symm (e (toDual g))).val _) (L.mkQ a) = g.val (L.mkQ a)
    calc
      _ = (e.symm (e (toDual g))).val a := Submodule.liftQ_apply _ _ _
      _ = (toDual g).val a := congrArg (fun t : {f : Dual m // f ≠ 0} => t.val a) (e.symm_apply_apply _)
      _ = _ := rfl
  · intro H
    apply Subtype.ext
    change e (toDual (fromDual (e.symm H.val) _)) = H.val
    refine (congrArg e ?_).trans (e.apply_symm_apply H.val)
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    have h : L ≤ (e.symm H.val).val.ker := by
      have hEq := congrArg Subtype.val (e.apply_symm_apply H.val)
      change (e.symm H.val).val.ker = H.val.val at hEq
      exact hEq ▸ H.property
    exact Submodule.liftQ_apply L (e.symm H.val).val (h := h) a

/-- A subspace of dimension `d` lies in exactly `2^(m-d)-1` hyperplanes. -/
theorem card_hyperplane_contains {m : ℕ} (L : Submodule (ZMod 2) (Point m)) :
    Nat.card {H : Hyperplane m // L ≤ H.val} = 2 ^ (m - finrank (ZMod 2) L) - 1 := by
  rw [← Nat.card_congr (throughEquivQuotientDual L), card_nonzero_linearForms]
  have h := L.finrank_quotient_add_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  rw [show finrank (ZMod 2) ((Point m) ⧸ L) = m - finrank (ZMod 2) L by omega]

/-- Any two binary hyperplanes are equivalent by a linear automorphism of the
evaluation space. -/
theorem hyperplane_linear_transitive {m : ℕ} (H K : Hyperplane m) :
    ∃ A : Point m ≃ₗ[ZMod 2] Point m, H.val.map A.toLinearMap = K.val := by
  have he : finrank (ZMod 2) H.val = finrank (ZMod 2) K.val := by
    have hH := H.property
    have hK := K.property
    omega
  let e := LinearEquiv.ofFinrankEq H.val K.val he
  obtain ⟨A, hA⟩ := Submodule.exists_linearEquiv_restrict_eq e
  refine ⟨A, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change A y ∈ K.val
    have hz : (e ⟨y, hy⟩ : Point m) = A y := hA ⟨y, hy⟩
    rw [← hz]
    exact (e ⟨y, hy⟩).property
  · intro hx
    obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
    exact ⟨y.val, y.property, (hA y).symm.trans (congrArg Subtype.val hy)⟩

run_cmd do
  for result in #[``card_hyperplane, ``card_hyperplane_contains, ``hyperplane_linear_transitive] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
